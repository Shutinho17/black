#include <black/logic/parser.hpp>
#include <black/logic/logic.hpp>
#include <black/solver/solver.hpp>
#include <black/logic/prettyprint.hpp>
#include <black/internal/debug/random_formula.hpp>
#include <black/internal/debug/random_models.hpp>
#include <nlohmann/json.hpp>

#include <iostream>
#include <fstream>
#include <random>
#include <cstring>
#include <cmath>
#include <thread>
#include <atomic>
#include <algorithm>

using namespace black;
using json = nlohmann::json;

const int DEFAULT_DIM = 5;
const int DEFAULT_WRL = 10;
const int DEFAULT_HGT = 10;
const int DEFAULT_MDT = 5;
const int DEFAULT_TRD = 10;
const double DEFAULT_SIM = 0.60;
const int MAX_ITERATE = 1000;
const unsigned int DEFAULT_RNG = 17;

const size_t TRD_CELLS = 1;

[[ noreturn ]] void help();
std::vector<std::string> parse_ap(std::string);

void help() {
  std::cerr
      << "\nGenerator for a semantica embedding matrix.\n"
      << "\nUsage embedding_matrix [options]\n"
      << "\nOptions:\n"
      << "\t--dim <x>   : Number of formulas and models wanted, must be x>0."
      << "\n\t            : Default is " << DEFAULT_DIM << "\n"
      << "\t--worlds <x>: Maximum number of worlds in each model, must be x>0"
      << "\n\t            : Default is " << DEFAULT_WRL << "\n"
      << "\t--height <x>: Maximum height of each formula, must be x>0."
      << "\n\t            : Default is " << DEFAULT_HGT << "\n"
      << "\t--md <x>    : Maximum modal depth of each formula, must be x>0."
      << "\n\t            : Default is " << DEFAULT_MDT << "\n"
      << "\t--ap<xs>    : Set of propositional given in the form '[p,q,...]'."
      << "\n\t            : Default is a set '[p1,..,pn]' with n  as the log2"
      << "\n\t            : of the dimension of the generated formual.\n"
      << "\t--threshold : Maximum similarity treshold for rows and coloumns"
      << "\n\t            : Defualt is " << DEFAULT_SIM << "\n"
      << "\t--seed <x>  : Integer number used to init the random generator."
      << "\n\t            : Default is " << DEFAULT_RNG << "\n";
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

// Model checking operation on 'm AND !(f)'. If the tribool answer is true, then 
// it means that our model checking is false leading to a 0 in the matrix.
// If the tribool answer is false, the opposite occur, so 1 is returned.
int eval(black::formula f, rand_model m, alphabet& sigma) {
  scope xi(sigma);
  solver slv;

  size_t k_max = 50;
  std::optional<std::chrono::seconds> timeout(600);

  std::optional<black::formula> fs = m.ltl_encoding && !(f);
  black::tribool answer = slv.solve(xi, *fs, false, k_max, timeout);

  if (answer == true) {
    return 0;
  }
  return 1;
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

json serialize_embedding(
  const std::vector<std::vector<int>>& matrix,
  const std::vector<int>& rows,
  const std::vector<int>& cols,
  const std::vector<black::formula>& formulas,
  const std::vector<black::rand_model>& models) {
    json j;

    j["formulas"] = json::array();
    for (int r : rows) {
      j["formulas"].push_back({
        {"index", r}, 
        {"ltl_encoding", to_string(formulas[r])}
      });
    }

    j["models"] = json::array();
    for (int c : cols) {
      j["models"].push_back({
        {"index", c}, 
        {"ltl_encoding", to_string(models[c].ltl_encoding)}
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
  int edges = DEFAULT_WRL, nthreads = DEFAULT_TRD;
  double sim_threshold = DEFAULT_SIM;
  std::vector<std::string> ap;
  bool ap_set = false;
  std::string json_path = "./build/tests/embedding.json";

  // Parsing CLI arguments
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
    // We could also reset to DEFAULT values
    std::cerr << "Non positivi arguments are not allowed.\n";
    help();
  }

  gen.seed(s);

  if (!ap_set && ap.empty()){
    for (int j=1; j<=(int)floor(log2(dim)); j++) {
      ap.push_back("p" + std::to_string(j));
    }
  }

  std::uniform_int_distribution<> distrib(worlds, worlds * worlds);
  edges = distrib(gen);

  alphabet sigma{alphabet_mode::concurrent};
  std::vector<black::formula> formulas;
  std::vector<black::rand_model> models;
  std::vector<std::vector<int>> matrix(dim, std::vector<int>(dim, 0));

  formulas.reserve(dim);
  models.reserve(dim);

  std::vector<std::thread> threads;

  // Creation of dim formulas and dim models
  for (int i = 0; i < dim; ++i) {
    formulas.push_back(random_ltl_formula(gen, sigma, height, md, ap));
    models.push_back(random_model(gen, sigma, worlds, edges, ap));
  }

  // Chunks for balancing threads load
  const size_t chunk_dim = (dim + TRD_CELLS -1) / TRD_CELLS;
  const size_t total_tasks = dim * chunk_dim;
  std::atomic<size_t> next_task{0};

  // Matrix evaluation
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
          matrix[i][j] = eval(formulas[i], models[j], sigma);
          std::cerr << "Cella:" << i << ", " << j << "\n";
      
        }
      }
    }));
  }

  for (size_t t = 0; t < threads.size(); ++t) {
    threads[t].join();
  }

  // Matrix's indexes for similarity checks 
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

  json out = serialize_embedding(matrix, rows, cols, formulas, models);

  std::ofstream file(json_path);
  if (!file) {
    std::cerr << "Cannot open output file: " << json_path << "\n";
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