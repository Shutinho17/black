#include <black/logic/parser.hpp>
#include <black/logic/logic.hpp>
#include <black/solver/solver.hpp>
#include <black/support/tribool.hpp>
#include <black/logic/prettyprint.hpp>
#include <black/internal/debug/random_formula.hpp>
#include <nlohmann/json.hpp>

#include <iostream>
#include <fstream>
#include <random>
#include <cstring>
#include <cmath>
#include <thread>
#include <atomic>
#include <algorithm>
#include <filesystem>
#include <stdexcept>

using namespace black;
using json = nlohmann::json;
namespace fs = std::filesystem;

const int DEFAULT_DIM = 5;              // Inital matrix dimension
const int DEFAULT_WRL = 10;             // Size of each trace
const int DEFAULT_HGT = 10;             // Height of each formula
const int DEFAULT_MDT = 5;              // Max. modal depth of each formula
const int DEFAULT_TRD = 10;             // Number of thread for matrix eval.
const double DEFAULT_SIM = 0.60;        // Default similary threshold
const int MAX_ITERATE = 1000;           
const unsigned int DEFAULT_RNG = 17;

const size_t TRD_CELLS = 1;

using state_t = std::unordered_map<std::string, black::tribool>;

struct trace_t {
  size_t size = DEFAULT_WRL;
  std::vector<state_t> states;
};

[[ noreturn ]] void help();
std::vector<std::string> parse_ap(std::string);

void help() {
  std::cerr
      << "\nGenerator for a semantic embedding matrix.\n"
      << "\nUsage semantic_embedding [options]\n"
      << "\nOptions:\n"
      << "\t--dim <x>   : Number of formulas and models wanted, must be x>0."
      << "\n\t\t            : Default is " << DEFAULT_DIM << "\n"
      << "\t--worlds <x>: Maximum number of worlds in each model, must be x>0"
      << "\n\t\t            : Default is " << DEFAULT_WRL << "\n"
      << "\t--height <x>: Maximum height of each formula, must be x>0."
      << "\n\t\t            : Default is " << DEFAULT_HGT << "\n"
      << "\t--md <x>    : Maximum modal depth of each formula, must be x>0."
      << "\n\t\t           : Default is " << DEFAULT_MDT << "\n"
      << "\t--ap<xs>    : Set of propositional given in the form '[p,q,...]'."
      << "\n\t\t            : Default is a set '[p1,..,pn]' with n  as the log2"
      << "\n\t\t            : of the dimension of the generated formual.\n"
      << "\t--threshold : Maximum similarity treshold for rows and coloumns"
      << "\n\t\t            : Defualt is " << DEFAULT_SIM << "\n"
      << "\t--seed <x>  : Integer number used to init the random generator."
      << "\n\t\t            : Default is " << DEFAULT_RNG << "\n";
  exit(1);
}

std::vector<std::string> parse_ap(std::string str_ap) {
  std::vector<std::string> ap;
  std::string p;

  if (str_ap.front() != '[' || str_ap.back() != ']') {
    std::cerr << "Malformed propositional set expression: " << str_ap << "\n";
    exit(1);
  }

  unsigned long i=1;
  while (i < str_ap.size()-1) {
    if (str_ap[i] == ',') {
      ap.push_back(p);
      p.clear();
    } else {
      if (str_ap[i] != ' ') p.push_back(str_ap[i]);
    }
    ++i;
  }

  if (!p.empty()) ap.push_back(p);

  return ap;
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
 
// Trace Checker call
int eval(
  const black::formula &f, 
  const trace_t &trace) {
  trace_checker checker(trace);
  return checker.check(f) ? 1 : 0;
}

// Implementation of cosine similarity function
double cosine_similarity(
  const std::vector<int>& row_a,
  const std::vector<int>& row_b,
  int i) {

  int sum_a = 0, sum_b = 0, numerator = 0;
  for (int k = 0; k < i; ++k) {
    numerator += row_a[k] & row_b[k];
    sum_a += row_a[k];
    sum_b += row_b[k];
  }

  if ((sum_a == 0) || (sum_b == 0)) {
    return (sum_a == 0 && sum_b == 0) ? 1 : 0;
  }

  return numerator / (std::sqrt(sum_a) * std::sqrt(sum_b));
}

// Clustering function, only the remaining rows (or coloums) are checked and 
// the first not assigned to anything becomes the representative of its cluster
// meanwhile all of the others gets the status 'assigned' iff the cosine 
// similarity function (see above) return a value ge than the threshold.
std::vector<int> clustering(
  std::vector<std::vector<int>> active_el, 
  double threshold) {
    int n = active_el.size();
    std::vector<bool> in_cluster(n, false);
    std::vector<int> representative;


    for (int i = 0; i < n; ++i) {
      if (in_cluster[i]) {
        continue;
      } 

      in_cluster[i] = true;
      representative.push_back(i);
      for (int j = i + 1; j < n; ++j){
        if (in_cluster[j]) {
          continue;
        }
        double cs = 
          cosine_similarity(active_el[i], active_el[j], active_el[i].size());
        if ((cs > threshold) 
            || (abs(cs - threshold) < std::numeric_limits<double>::epsilon()))
            {
              in_cluster[j] = true;
        }
      }
    }

    return representative;
  }

// Function that permits to reduce the number of rows based on clustering 
// function (see above). In particoular based on indexes vectors rows and cols
// we select only those rows that are seen as representative of their cluster
// thus reducing the number of actually useful rows. A 'true' boolean value 
// is returned when something has changed.
bool reduce_rows(
  const std::vector<std::vector<int>>& matrix, 
  std::vector<int>& rows,
  const std::vector<int>& cols,
  double threshold) {

    std::vector<std::vector<int>> active_rows;

    for (size_t i = 0; i < rows.size(); ++i){
      std::vector<int> r_temp;
      for (size_t j = 0; j < cols.size(); ++j) {
        r_temp.push_back(matrix[rows[i]][cols[j]]);
      }
      active_rows.push_back(r_temp);
    }

    std::vector<int> representative = clustering(active_rows, threshold);
    if (representative.size() == rows.size()) {
      return false;
    }

    std::vector<int> new_rows;
    for (size_t i = 0; i < representative.size(); ++i) {
      new_rows.push_back(rows[representative[i]]);
    }
    rows = new_rows;
    
    return true;
}

// Same thing as reduce_rows function, using indexes we start reducing coloumns
// that are too similar to each other, returning a boolean value 'true' when
// something has changed.
bool reduce_cols(
  const std::vector<std::vector<int>>& matrix, 
  const std::vector<int>& rows,
  std::vector<int>& cols,
  double threshold) {
    std::vector<std::vector<int>> active_cols;

    for (size_t i = 0; i < cols.size(); ++i) {
      std::vector<int> c_temp;
      for(size_t j = 0; j < rows.size(); ++j) {
        c_temp.push_back(matrix[rows[j]][cols[i]]);
      }
      active_cols.push_back(c_temp);
    }

    std::vector<int> representative = clustering(active_cols, threshold);
    if (representative.size() == cols.size()) {
      return false;
    }

    std::vector<int> new_cols;
    for (size_t i = 0; i < representative.size(); ++i) {
      new_cols.push_back(cols[representative[i]]);
    }
    cols = new_cols;
    
    return true;

}


trace_t random_traces(
  int num, 
  std::mt19937 &gen, 
  std::vector<std::string> ap) {
  trace_t trace;
  trace.size = (size_t)num;

  std::uniform_int_distribution<> dist(0,1);

  for (int i = 0; i < num; ++i) {
    state_t state;
    for (const auto &p : ap) {
      state.insert({p, black::tribool(dist(gen) ? true : false)});
    }
    trace.states.push_back(state);
  }

  return trace;
}

json serialize_trace(const trace_t &t) {
  json states = json::array();

  for (const auto &s : t.states) {
    json js = json::object();
    for (const auto &[name, value] : s) {
      if (value == true){
        js[name] = "true";
      } else {
        js[name] = "false";
      }
    }
    states.push_back(js);
  }

  json j;
  j["model"]["size"] = t.states.size();
  j["model"]["states"] = states;
  return j;
}

void save_traces(const std::vector<trace_t> &traces, const std::string &dir) {
  std::error_code ec;
  fs::create_directories(dir, ec);
  if (ec) {
    std::cerr << "Cannot create directory " << dir << ": "
              << ec.message() << "\n";
    exit(1);
  }
 
  for (size_t n = 0; n < traces.size(); ++n) {
    fs::path filename = fs::path(dir) / ("trace_"+std::to_string(n)+".json");
    std::ofstream out(filename);
    if (!out) {
      std::cerr << "Cannot open file: " << filename << "\n";
      exit(1);
    }
    out << serialize_trace(traces[n]).dump(2) << "\n";
  }
}

json serialize_embedding (
  const std::vector<std::vector<int>>& matrix,
  const std::vector<int>& rows,
  const std::vector<int>& cols,
  const std::vector<black::formula>& formulas,
  const std::string &traces_path) {
    json j;

    j["formulas"] = json::array();
    for (int r : rows) {
      j["formulas"].push_back({
        {"index", r},
        {"ltl_encoding", to_string(formulas[r])}
      });
    }
 
    j["traces_dir"] = traces_path;
    j["traces"] = json::array();
    for (int c : cols) {
      j["traces"].push_back({
        {"index", c},
        {"file", "trace_" + std::to_string(c) + ".json"}
      });
    }
 
    j["matrix"] = json::array();
    for (int r : rows) {
      json row = json::array();
      for (int c : cols) {
        row.push_back(matrix[r][c]);
      }
      j["matrix"].push_back(row);
    }
 
  return j;
  }

int main(int argc, char **argv) {
  std::mt19937 gen((std::random_device())());
  unsigned int s = DEFAULT_RNG;
  int dim = DEFAULT_DIM, worlds = DEFAULT_WRL;
  int height = DEFAULT_HGT, md = DEFAULT_MDT;
  int nthreads = DEFAULT_TRD;
  double sim_threshold = DEFAULT_SIM;
  std::vector<std::string> ap;
  bool ap_set = false;
  
  std::string traces_path = "./build/tests/json_traces/";
  std::string matrix_path = "./build/tests/embedding.json";

  int i=1;
  while (i < argc) {
    if (std::strcmp(argv[i], "--dim") == 0) {
      try {
        dim = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--worlds") == 0) {
      try {
        worlds = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--height") == 0) {
      try {
        height = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--md") == 0) {
      try {
        md = std::stoi(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--threshold") == 0) {
      try{
        sim_threshold = std::stod(argv[++i]);
      } catch (const std::invalid_argument &e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--seed") == 0) {
      try {
        s = std::stoul(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--ap") == 0) {
      ap = parse_ap(argv[++i]);
      ap_set = true;
    } else {
      std::cerr << "Unknow argument: " << argv[i] << "\n";
      help();
    }
    ++i;
  }
  
  if (dim < 1 || worlds < 1 || height < 1 || md < 1) {
    std::cerr << "Non positive arguments are not allowed.\n";
    help();
  }

  gen.seed(s);

  if (!ap_set && ap.empty()){
    for (int j=1; j<=(int)floor(log2(dim)); j++) {
      ap.push_back("p" + std::to_string(j));
    }
  }

  alphabet sigma(alphabet_mode::concurrent);

  std::vector<black::formula> formulas;
  std::vector<trace_t> traces;
  std::vector<std::vector<int>> matrix(dim, std::vector<int>(dim, 0));
  formulas.reserve(dim);
  traces.reserve(dim);

  for (int i = 0; i < dim; ++i) {
    formulas.push_back(random_ltl_formula(gen, sigma, height, md, ap));
    traces.push_back(random_traces(worlds, gen, ap));
  }

  save_traces(traces, traces_path); 

  std::vector<std::thread> threads;
  const size_t chunk_dim = (dim + TRD_CELLS -1) / TRD_CELLS;
  const size_t total_tasks = dim * chunk_dim;
  std::atomic<size_t> next_task{0};

  for (int t = 0; t < nthreads; ++t) {
    threads.push_back(std::thread([&, t]() {
      while (true) {
        size_t task = next_task.fetch_add(1, std::memory_order_relaxed);
        if (task >= total_tasks) {
          break;
        }
        
        size_t i = task / chunk_dim;
        size_t chunk = task % chunk_dim;
        size_t j_start = chunk * TRD_CELLS;
        size_t j_end = std::min(j_start + TRD_CELLS, 
                                static_cast<size_t>(dim));
        
        for (size_t j = j_start; j < j_end; ++j) {
          matrix[i][j] = eval(formulas[i], traces[j]);
          std::cerr << "Cella:" << i << ", " << j << "\n";
        }
      }
    }));
  }

  for (size_t t = 0; t < threads.size(); ++t) {
    threads[t].join();
  }

  std::vector<int> rows(dim), cols(dim);
  std::iota(rows.begin(), rows.end(), 0);
  std::iota(cols.begin(), cols.end(), 0);

  bool m_changes = true;
  bool r_changes, c_changes;

  while(m_changes) {
    r_changes = reduce_rows(matrix, rows, cols, sim_threshold);
    c_changes = reduce_cols(matrix, rows, cols, sim_threshold);

    m_changes = r_changes || c_changes;
  }

  json out = serialize_embedding(matrix, rows, cols, formulas, traces_path);
  
  std::ofstream file(matrix_path);
  if (!file) {
    std::cerr << "Cannot open output file: " << matrix_path << "\n";
    return 1;
  }
  file << out.dump(2) << "\n";

  for (int r : rows) {
    for (int c : cols) {
      std::cout << "\t" << matrix[r][c];
    }
    std::cout << "\n";
  }
}