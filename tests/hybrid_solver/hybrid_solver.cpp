#include <black/logic/parser.hpp>
#include <black/logic/logic.hpp>
#include <black/solver/solver.hpp>
#include <black/logic/prettyprint.hpp>
#include <black/internal/debug/random_formula.hpp>
#include <nlohmann/json.hpp>
 
#include <chrono>
#include <fstream>
#include <iostream>
#include <optional>
#include <random>
#include <string>
#include <vector>
 
using namespace black;
using json = nlohmann::json;

const std::string JSON_PATH = "embedding.json";
const size_t NUM_MDL = 8;
const int NUM_FRM = 10;
const int MIN_HGT = 1;
const int MAX_HGT = 5;
const int DEFAULT_MDT = 2;
const unsigned int DEFAULT_RNG = 17;
const std::vector<std::string> AP = {"p", "q", "r"};

bool embedding_sat(
  alphabet &sigma,
  black::formula f,
  std::vector<black::formula> &models) {

    for (const auto &model : models) {
      scope xi(sigma);
      solver slv;
      std::optional<std::chrono::seconds> timeout(600);

      black::tribool res = slv.solve(xi, model && !f, false, 10, timeout);

      if (res == false) {
        return true;
      }
    }
    return false;
  }

bool black_sat(alphabet &sigma, black::formula f) {
  scope xi(sigma);
    solver slv;
    std::optional<std::chrono::seconds> timeout(600);

    black::tribool res = slv.solve(xi, f, false, 10, timeout);

    if (res == true){
      return true;
    }
    return false;
}


bool hybrid(  
  alphabet &sigma,
  black::formula f,
  std::vector<black::formula> &models) {
    if (embedding_sat(sigma, f, models) == true) {
      return true;
    } else {
      return black_sat(sigma, f);
    }
}

int main() {
  std::mt19937 gen(DEFAULT_RNG);
  alphabet sigma;

  std::ifstream input(JSON_PATH);
  if(!input) {
    std::cerr << "Cannot open " << JSON_PATH << "\n";
    return 1;
  }

  json j = json::parse(input);

  // For every model in range [0, ..., NUM_MDL - 1] we transcribe its 
  // ltl_encoding into a vector of formulas 
  std::vector<black::formula> models_enc;
  for (const auto &model : j.at("models")) {
    if (models_enc.size() >= NUM_MDL){
      break;
    }

    auto enc = black::parse_formula(
      sigma, model.at("ltl_encoding").get<std::string>(),
    [](std::string const &err) {std::cerr << err << "\n"; });

    if (!enc) {
      std::cerr << "Error while importing the models encoding \n";
      return 2; 
    }

    models_enc.push_back(*enc);
  }

  // Creating 3 vectors of n elements, in which we'll save the times of 
  // respectively only embedding, only black native solver and hybrid solver
  const int n = MAX_HGT - MIN_HGT + 1;
  std::vector<double> time_emb(n), time_blk(n), time_hyb(n);

  for (int h = MIN_HGT; h <= MAX_HGT; ++h) {
    std::cerr << "Height: " << h << "\n";
    
    double time_e = 0, time_b = 0, time_h = 0;

    for (int i = 0; i < NUM_FRM; ++i) {
      alphabet sigma;
      black::formula f = random_ltl_formula(gen, sigma, h, DEFAULT_MDT, AP);
      std::cerr << "h=" << h << "i=" << i << " f=" << to_string(f) << std::endl;

      // Embedding 
      std::cerr << "  embedding..." << std::endl;
      auto t0 = std::chrono::steady_clock::now();
      embedding_sat(sigma, f, models_enc);
      time_e += std::chrono::duration<double, std::nano>(
        std::chrono::steady_clock::now() - t0).count();

      // Black
      std::cerr << "  black..." << std::endl;
      t0 = std::chrono::steady_clock::now();
      black_sat(sigma, f);
      time_b += std::chrono::duration<double, std::nano>(
        std::chrono::steady_clock::now() - t0).count();
      
      // Hybrid
      std::cerr << "  hybrid..." << std::endl;
      t0 = std::chrono::steady_clock::now();
      hybrid(sigma, f, models_enc);
      time_h += std::chrono::duration<double, std::nano>(
        std::chrono::steady_clock::now() - t0).count();
      }

    // Calculating mean times
    time_emb[h - MIN_HGT] = time_e / NUM_FRM;
    time_blk[h - MIN_HGT] = time_b / NUM_FRM;
    time_hyb[h - MIN_HGT] = time_h / NUM_FRM;
  }

  auto coords = [&](const std::vector<double> &v) {
    std::string s;
    for (int i = 0; i < n; ++i)
      s += "(" + std::to_string(i + MIN_HGT) + "," + std::to_string(v[i]) + ")";
    return s;
  };
  
  std::string s_emb = coords(time_emb);
  std::string s_blk = coords(time_blk);
  std::string s_hyb = coords(time_hyb);
 
  std::cout << "Embedding:\n" << s_emb << "\n\n";
  std::cout << "BLACK:\n" << s_blk << "\n\n";
  std::cout << "Hybrid:\n" << s_hyb << "\n";
 
  std::ofstream out("hybrid_sat.tex");
  out << "\\begin{tikzpicture}\n"
      << "\\begin{axis}[\n"
      << "    title={Satisfiability},\n"
      << "    xlabel={Formula height},\n"
      << "    ylabel={Time (ns)},\n"
      << "    xmin=" << MIN_HGT << ", xmax=" << MAX_HGT << ",\n"
      << "    legend pos=north west,\n"
      << "    ymajorgrids=true,\n"
      << "    grid style=dashed,\n"
      << "]\n"
      << "\\addplot[color=blue, mark=square] coordinates {" << s_emb << "};\n"
      << "\\addplot[color=red, mark=square] coordinates {" << s_blk << "};\n"
      << "\\addplot[color=green, mark=square] coordinates {" << s_hyb << "};\n"
      << "\\legend{embedding, black, hybrid}\n"
      << "\\end{axis}\n"
      << "\\end{tikzpicture}\n";
 
  return 0;

}
