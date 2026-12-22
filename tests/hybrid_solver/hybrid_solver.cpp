#include <black/logic/parser.hpp>
#include <black/logic/logic.hpp>
#include <black/solver/solver.hpp>
#include <black/logic/prettyprint.hpp>
#include <black/support/tribool.hpp>
#include <black/internal/debug/random_formula.hpp>

#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <new> 
#include <chrono>
#include <fstream>
#include <iostream>
#include <optional>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <filesystem>
#include <iomanip>
#include <sys/types.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/wait.h>

#include <nlohmann/json.hpp>
using namespace black;
using json = nlohmann::json;
namespace fs = std::filesystem;

const std::string MATRIX_PATH = "./build/tests/embedding.json";
const std::string TRACES_PATH = "./build/tests/json_traces/";
const std::string RESULT_PATH = "./benchmarks/embedding_matrix/";

// CSV header for formulas results
const std::string RES_HEADER = 
  "dim,index,witness,scanned,verdict,cause,emb_ns,blk_ns,hyb_ns";

// Number of traces loaded from the matrix
const size_t NUM_TRC = 32;
// Numbers of formulas generated for each dimension
const int NUM_FRM = 100;                 

// Min to Max height, along with a fixed max number of modal operator
const int MIN_DIM = 10;
const int MAX_DIM = 100;
const int MAX_MD = 33;

const unsigned int DEFAULT_RNG = 17;
const std::vector<std::string> AP = {"p", "q", "r", "s", "t"};

// Max RAM used by the black solver
const rlim_t MEM_MB = 3072;
using state_t = std::unordered_map<std::string, black::tribool>;

struct trace_t {
  size_t size;
  std::vector<state_t> states;
};

[[ noreturn ]] void help();
std::vector<std::string> parse_ap(std::string);

void help() {
  std::cerr
    << "\nHybrid solver which uses the embedding matrix along with black.\n"
    << "\nUsage hybrid_solver [options]\n"
    << "\nOptions:\n"
    << "\t--ntraces <x> : Number of traces choosen, must be x > 0."
    << "\n\t\t          : Default is " << NUM_TRC << "\n"
    << "\t--nf <x>      : Number of formulas to generate for each dimension,"
    << "\n\t\t          : must be x > 0"
    << "\n\t\t          : Default is " << NUM_FRM << "\n"
    << "\t--mindim <x>  : Minimum formulas dimension, must be x > 0."
    << "\n\t\t          : Default is " << MIN_DIM << "\n"
    << "\t--maxdim <x>  : Maximum formulas dimension, must be x > 0."
    << "\n\t\t          : Default is " << MAX_DIM << "\n"
    << "\t--maxmd <x>   : Minimum number of modal operators, must be x > 0."
    << "\n\t\t          : Default is " << MAX_MD << "\n"
    << "\t--seed <x>    : Integer used to init the random generator"
    << "\n\t\t          : Default is " << DEFAULT_RNG << "\n";
  exit(1);
}


// Class that permits implementation of a trace checker. Implementation of many
// static function that already exists in frontend/tracecheck.cpp
class trace_checker {
public:
  explicit trace_checker(const trace_t &t) : trace(t) { }
 
  // Truth of `f` in the first state of the trace
  bool check(black::formula f) { return check(f, 0); }
 
private:
  const trace_t &trace;
  std::unordered_map<black::formula, std::unordered_map<size_t, bool>> memo;
 
  size_t length() const { return trace.states.size(); }
 
  // Don't cares (missing proposition) and 'undef' values count as true, like
  // in 'black check'.
  bool check_proposition(proposition a, size_t t) const {
    std::optional<std::string> name = a.name().to<std::string>();
    if (!name.has_value())
      throw std::logic_error("proposition with a non-string name");
 
    if (t >= length())
      return true;
 
    const state_t &state = trace.states[t];
    auto it = state.find(*name);
    if (it == state.end())
      return true;
 
    black::tribool value = it->second;
    return value == true || value == black::tribool::undef;
  }
 
  bool state_exists(size_t t) const { return t < length(); }
 
  std::optional<size_t>
  find_one(black::formula f, size_t begin, size_t end) {
    for (size_t i = begin; i < end; ++i)
      if (check(f, i))
        return i;
    return {};
  }
 
  std::optional<size_t>
  find_one_reverse(black::formula f, size_t begin) {
    for (size_t i = begin + 1; i-- > 0; )
      if (check(f, i))
        return i;
    return {};
  }
 
  bool check_for_all(black::formula f, size_t begin, size_t end) {
    for (size_t i = begin; i < end; ++i)
      if (!check(f, i))
        return false;
    return true;
  }
 
  bool check_until(until u, size_t t) {
    black::formula l = u.left();
    black::formula r = u.right();
 
    std::optional<size_t> rindex = find_one(r, t, std::max(t, length()));
    if (!rindex.has_value())
      return false;
 
    return check_for_all(l, t, *rindex);
  }
 
  bool check_since(since s, size_t t) {
    black::formula l = s.left();
    black::formula r = s.right();
 
    std::optional<size_t> rindex = find_one_reverse(r, t);
    if (!rindex.has_value())
      return false;
 
    return check_for_all(l, *rindex + 1, t + 1);
  }
 
  bool check(black::formula f, size_t t) {
    {
      auto outer = memo.find(f);
      if (outer != memo.end()) {
        auto inner = outer->second.find(t);
        if (inner != outer->second.end())
          return inner->second;
      }
    }
 
    bool result = f.match(
      [](boolean b) {
        return b.value();
      },
      [&](proposition a) {
        return check_proposition(a, t);
      },
      [&](atom) -> bool { throw std::logic_error("first-order atom"); },
      [&](quantifier) -> bool { throw std::logic_error("quantifier"); },
      [&](equality) -> bool { throw std::logic_error("equality"); },
      [&](comparison) -> bool { throw std::logic_error("comparison"); },
      [&](tomorrow, formula op) {
        return state_exists(t + 1) && check(op, t + 1);
      },
      [&](w_tomorrow, formula op) {
        return !state_exists(t + 1) || check(op, t + 1);
      },
      [&](yesterday, formula op) {
        return t > 0 && check(op, t - 1);
      },
      [&](w_yesterday, formula op) {
        return t == 0 || check(op, t - 1);
      },
      [&](until u) {
        return check_until(u, t);
      },
      [&](since s) {
        return check_since(s, t);
      },
      [&](negation, formula op) {
        return !check(op, t);
      },
      [&](conjunction, formula l, formula r) {
        return check(l, t) && check(r, t);
      },
      [&](disjunction, formula l, formula r) {
        return check(l, t) || check(r, t);
      },
      [&](implication, formula l, formula r) {
        return !check(l, t) || check(r, t);
      },
      [&](iff, formula l, formula r) {
        return check(l, t) == check(r, t);
      },
      [&](eventually, formula op) {
        return check(U(op.sigma()->top(), op), t);
      },
      [&](always, formula op) {
        return check(!F(!op), t);
      },
      [&](w_until, formula l, formula r) {
        return check(G(l) || U(l, r), t);
      },
      [&](release, formula l, formula r) {
        return check(!U(!l, !r), t);
      },
      [&](s_release, formula l, formula r) {
        return check(!W(!l, !r), t);
      },
      [&](once, formula op) {
        return check(S(op.sigma()->top(), op), t);
      },
      [&](historically, formula op) {
        return check(!O(!op), t);
      },
      [&](triggered, formula l, formula r) {
        return check(!S(!l, !r), t);
      }
    );
 
    memo[f][t] = result;
    return result;
  }
};

struct emb_result {
  bool exists_trace;
  size_t index;
  double emb_ns;
};

emb_result embedding_sat(
  black::formula f,
  std::vector<trace_t> &traces) {
    emb_result result;
    size_t index = 0;
    double time;

    auto t0 = std::chrono::steady_clock::now();
    for (const auto &trace : traces) {
      ++index;
      trace_checker checker(trace);
      if (checker.check(f)) {
        time = std::chrono::duration<double, std::nano>(
            std::chrono::steady_clock::now() - t0).count();

        result.emb_ns = time;
        result.exists_trace = true;
        result.index = index;
        return result;
      }
    }

    time = std::chrono::duration<double, std::nano>(
            std::chrono::steady_clock::now() - t0).count();
            
    result.emb_ns = time;
    result.exists_trace = false;
    result.index = index;
    return result;
}

struct blk_result {
  std::string verdict;
  std::string end_cause;
  int exit_code = 2;
  double solve_ns = 0;
};

struct son_result {
  int exit_code = 2;
  double solve_ns = 0;
};

blk_result black_sat(
  alphabet &sigma, 
  black::formula f) {
    blk_result result;

    int fd[2];
    if (pipe(fd) != 0){
      result.verdict = "UNKNOWN";
      result.end_cause = "crash";
      result.exit_code = 4;
      result.solve_ns = 0;
      return result; 
    }


    pid_t pid = fork();
    if (pid<0) {
      close(fd[0]);
      close(fd[1]);
      result.verdict = "UNKNOWN";
      result.end_cause = "crash";
      result.exit_code = 4;
      result.solve_ns = 0;
      return result;
    } else if (pid == 0) {
      close(fd[0]);
      
      // Setting maximum bytes of RAM that the son can use
      rlim_t limit = MEM_MB * 1024ULL * 1024ULL;
      struct rlimit rl{limit, limit};
      if (setrlimit(RLIMIT_AS, &rl) != 0) {
        close(fd[1]);
        _exit(1);
      }

      son_result sresult;
      try {
        scope xi(sigma);
        solver slv;
        std::optional<std::chrono::seconds> timeout(15);
        double time;

        auto t0 = std::chrono::steady_clock::now();
        black::tribool ans = slv.solve(xi, f, true, 1000000UL, timeout);
        time = std::chrono::duration<double, std::nano>(
          std::chrono::steady_clock::now() - t0).count();
        if (ans == true){
          sresult.exit_code = 1;
        } else if (ans == false) {
          sresult.exit_code = 0;
        } else {
          sresult.exit_code = 2;
        }
        sresult.solve_ns = time;
      } catch (const std::bad_alloc &) {
        sresult.exit_code = 3;
      } catch (...) {
        sresult.exit_code = 4;
      }

      ssize_t res = write(fd[1], &sresult, sizeof(son_result));
      (void)res;
      _exit(0);
    }

    close(fd[1]);
    son_result sresult;
    ssize_t res = read(fd[0], &sresult, sizeof(son_result));
    close(fd[0]);
    (void)res;

    result.exit_code = sresult.exit_code;
    result.solve_ns = sresult.solve_ns;

    int status = 0;
    waitpid(pid, &status, 0);

    switch (result.exit_code) {
      case 0:
        result.verdict = "UNSAT";
        result.end_cause = "ok";
        return result;
      case 1:
        result.verdict = "SAT";
        result.end_cause = "ok";
        return result;
      case 2:
        result.verdict = "UNKNOWN";
        result.end_cause = "timeout";
        return result;
      case 3:
        result.verdict = "UNKNOWN";
        result.end_cause = "memory";
        return result;
      case 4:
        result.verdict = "UNKNOWN";
        result.end_cause = "crash";
        return result;
    }

    // It shouldn't arrive here, however if it does is for a problem in child
    // process creation, thus the result will be considered a crash
    result.verdict = "UNKNOWN";
    result.end_cause = "crash";
    result.exit_code = 4;
    result.solve_ns = 0;
    return result;
}

double hybrid(  
  emb_result &result_e,
  blk_result &result_b) {

    if (result_e.exists_trace) {
      return result_e.emb_ns;
    } else {
      return result_e.emb_ns + result_b.solve_ns;
    }
}

void res_writer(
  std::ofstream &csv,
  emb_result &result_e,
  blk_result &result_b,
  double time_h,
  int n,
  int i) {
    csv << n << "," << i << "," << result_e.exists_trace << "," 
    << result_e.index << "," << result_b.verdict << "," << result_b.end_cause
    << "," << std::fixed  << std::setprecision(3) << result_e.emb_ns << "," 
    << result_b.solve_ns  << "," << time_h <<"\n";
    csv.unsetf(std::ios::floatfield);
    csv.flush();
} 

json serialize_par(
  int ntraces,
  int nf,
  int mindim,
  int maxdim,
  int maxmd,
  unsigned int seed) {
    return {
      {"ntraces", ntraces},
      {"nf", nf},
      {"mindim", mindim},
      {"maxdim", maxdim},
      {"maxmd", maxmd},
      {"seed", seed},
    };
}

int main(int argc, char **argv) {
  std::mt19937 gen((std::random_device())());
  alphabet sigma;
  int ntraces = NUM_TRC, nf = NUM_FRM;
  int mindim = MIN_DIM, maxdim = MAX_DIM, maxmd = MAX_MD;
  unsigned int s = DEFAULT_RNG;
  fs::path res_path = fs::path(RESULT_PATH) / "result_formulas.csv";
  fs::path par_path = fs::path(RESULT_PATH) / "parameters.json";

  int i=1;
  while(i < argc) {
    if(std::strcmp(argv[i], "--ntraces") == 0) {
      try {
        ntraces = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--nf") == 0) {
      try {
        nf = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--mindim") == 0) {
      try {
        mindim = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      } 
    } else if (std::strcmp(argv[i], "--maxdim") == 0) {
      try {
        maxdim = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--maxmd") == 0) {
      try {
        maxmd = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--seed") == 0) {
      try {
        s = std::stoul(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument" << e.what() << "\n";
        exit(1);
      }
    } else {
      std::cerr << "Unkown argument: " << argv[i] << "\n";
      help();
    }
    ++i;
  }

  if (ntraces < 1 || nf < 1 || mindim < 1 || maxdim < 1 || maxmd < 1 ) {
    std::cerr << "Non positive arguments are not allowed.\n";
    help();
  }

  gen.seed(s);

  std::ifstream input(MATRIX_PATH);
  if(!input) {
    std::cerr << "Cannot open " << MATRIX_PATH << "\n";
    return 1;
  }

  json j = json::parse(input);

  // Loading a maximum of NUM_MDL traces from the ones that built the matrix
  // and survived to the clustering
  std::vector<trace_t> traces;

  // Ordering the traces based on the number of '1' that they have in each row
  // this helps in selecting only the best of the best of traces
  const json &jtraces = j.at("traces");
  const json &jmatrix = j.at("matrix");
  std::vector<size_t> order (jtraces.size());
  std::iota(order.begin(), order.end(), 0);

  std::vector<int> one_counter (jtraces.size());
  for (const auto &row : jmatrix) {
    for (size_t i = 0; i < row.size(); ++i) {
      one_counter[i] += row[i].get<int>();
    } 
  }
  std::stable_sort(order.begin(), order.end(), 
    [&](size_t a, size_t b) {
      return one_counter[a] > one_counter[b];
    });
   
  for (size_t index : order) {
    if (traces.size() >= (unsigned long)ntraces){
      break;
    }

    fs::path filename = 
        fs::path(TRACES_PATH) / jtraces.at(index).at("file").get<std::string>();

    std::ifstream file(filename);
    trace_t trace;

    json j = json::parse(file);

    for(const auto &s : j.at("model").at("states")) {
      state_t state;
      for (auto it = s.begin(); it != s.end(); ++it) {
        std::string val = it.value().get<std::string>();
        if (val == "true") {
          state.insert({it.key(), black::tribool(true)});
        } else {
          state.insert({it.key(), black::tribool(false)});
        }
      }
      trace.states.push_back(state);
    }
    
    trace.size = trace.states.size();
    traces.push_back(trace);
  }

  fs::create_directory(RESULT_PATH);  
  std::ofstream res_csv(res_path, std::ios::out);
  if (!res_csv) {
    std::cerr << "Cannot open: " << res_path << "\n";
    exit(1);
  }
  res_csv << RES_HEADER << "\n";
  res_csv.flush();

  json p = serialize_par(ntraces, nf, mindim, maxdim, maxdim, s);
  std::ofstream par_js(par_path, std::ios::out);
  par_js << p.dump(2);

  // Creating 3 vectors of n elements, in which we'll save the times of 
  // respectively only embedding, only black native solver and hybrid solver
  const int n = maxdim - mindim + 1;
  std::vector<double> time_emb(n), time_blk(n), time_hyb(n);

  for (int n = mindim; n <= maxdim; ++n) {
    std::cerr << "Dimension: " << n << "\n";

    double time_h;
    emb_result result_e;
    blk_result result_b;

    for (int i = 0; i < nf; ++i) {
      alphabet sigma;
      black::formula f = random_ltl_formula(gen, sigma, n, maxmd, AP);
      if ((i + 1) % (nf/4) == 0) {
        std::cerr << ((i + 1) * 100 / nf) << "%\n";
      }

      // Embedding 
      result_e = embedding_sat(f, traces);

      // Black
      result_b = black_sat(sigma, f);

      // Hybrid
      time_h = hybrid(result_e, result_b);

      res_writer(res_csv, result_e, result_b, time_h, n, i);

    }

    std::cout << "\033[2J\033[H" << std::flush;
  }

  return 0;
}