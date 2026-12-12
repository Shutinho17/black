#include <black/logic/logic.hpp>
#include <black/logic/parser.hpp>
#include <black/logic/prettyprint.hpp>
#include <black/solver/solver.hpp>
#include <black/support/tribool.hpp>

#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

#include <nlohmann/json.hpp>
using json = nlohmann::json;

const int DEFAULT_SIZE = 5;

using state_t = std::unordered_map<std::string, black::tribool>;

struct trace_t {
  std::optional<std::string> result;
  size_t size = DEFAULT_SIZE;
  std::vector<state_t> states;
};


/* ---------------------------------- MAIN ---------------------------------- */
[[ noreturn ]] void help();
std::vector<std::string> parse_ap(std::string);

void help() {
  std::cerr
			<< "\nGenerator for random traces.\n"
			<< "\nUsage random_traces_generator [options]\n"
			<< "\nOptions:\n"
			<< "\t--num <x>		: Number of traces wanted, must be x>0. Default is 1\n"
			<< "\t--dim <x>	  : Size of each trace, must be x>0."
			<< "\n\t					: Default is " << DEFAULT_SIZE << "\n" 
			<< "\t--ap <xs>		: Set of propositional given in the form '[p,q,..]'.\n"
      << "\t            : Default is a set '[p1,..,pn]' with n the log2 of the"
      << "\n"
      << "\t            : number of worlds in each trace.\n"
			<< "\t --seed <x>	: Integer number used to init the random generator.\n";
	exit(1);
}

std::vector<std::string> parse_ap(std::string str_ap) {
	std::vector<std::string> ap;
	std::string p;

	if (str_ap.front() != '[' || str_ap.back() != ']')  {
		std::cerr << "Malformed propositionals set expression: " << str_ap << "\n";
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

// Parsing function for tribool types
std::string tribool_to_string(black::tribool v) {
  if (v == true) return "true";
  if (v == black::tribool::undef) return "undef";
  return "false";
}

// Serializing function
json trace_to_json(const trace_t &t) {
  json states = json::array();
 
  for (const auto &s : t.states) {
    json js = json::object();
    for (const auto &[name, value] : s)
      js[name] = tribool_to_string(value);
    states.push_back(js);
  }
 
  json j;
  j["model"]["size"] = t.states.size();
  j["model"]["states"] = states;
  return j;
}

int main(int argc, char **argv) {
  std::mt19937 gen((std::random_device())());
  std::uniform_int_distribution<> dist(0,1);
  unsigned int s = 0;
  int dim = DEFAULT_SIZE, num = 1;
  std::vector<std::string> ap;
  bool ap_set = false;
  std::string json_path =
   "tests/formulas_generators/random_traces/json_traces/";

  int i=1;
  while (i < argc) {
    if (std::strcmp(argv[i], "--num") == 0) {
      try {
        num = std::stoi(argv[++i]);
      } catch (const std::invalid_argument &e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
    } else if (std::strcmp(argv[i], "--seed") == 0) {
      try {
        s = (uint32_t) std::stoul(argv[++i]);
      } catch (const std::invalid_argument& e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
        exit(1);
      }
      gen.seed(s);
    } else if(std::strcmp(argv[i], "--dim") == 0) {
      try {
        dim = std::stoi(argv[++i]);
      } catch (const std::invalid_argument &e) {
        std::cerr << "Invalid argument: " << e.what() << "\n";
      }
    } else if (std::strcmp(argv[i], "--ap") == 0) {
        ap = parse_ap(argv[++i]);
        ap_set = true;
		} else {
        std::cerr << "Unknown argument: " << argv[i] << "\n";
        help();
    }
    ++i;	
  }  
    
  if (num < 1 || dim < 1) {
    std::cerr << "Non positive argument are not allowed. \n";
    help();
  }

  if (!ap_set && ap.empty()) {
	  for (int j=1; j<=(int)floor(log2(dim)); j++){
	  	ap.push_back("p" + std::to_string(j));
	  }
  }
 
  std::error_code ec;
  std::filesystem::create_directories(json_path, ec);
  if (ec) {
    std::cerr << "Cannot create directory " << json_path << ": "
              << ec.message() << "\n";
    return 1;
  }

  // Random creation of all the traces
  for (int n = 0; n < num; ++n) {
    trace_t t;
    t.size = (size_t)dim;


    for (int j = 0; j < dim; ++j) {
      state_t state;
      for (const auto &p : ap) {
        state.insert({p, black::tribool(dist(gen) ? true : false)});
      }
      t.states.push_back(state);
    }
  
    std::string filename = json_path + "trace_" + std::to_string(n) + ".json";
    std::ofstream out(filename);
    if (!out) {
      std::cerr << "Cannot open file: " << filename << "\n";
      return 1;
    }
    out << trace_to_json(t).dump(2) << "\n";
   }
 
  std::cout << "Generated " << num << " trace(s) in " << json_path << "\n";
  return 0;

}