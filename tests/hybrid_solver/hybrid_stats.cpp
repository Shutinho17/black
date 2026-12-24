#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdlib>
#include <exception>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <string>
#include <filesystem>

#include <nlohmann/json.hpp>

using json = nlohmann::json;
namespace fs = std::filesystem;


const std::string RESULT_PATH =
    "./benchmarks/embedding_matrix/result_formulas.csv";

const std::string PARAMETERS_PATH =
    "./benchmarks/embedding_matrix/parameters.json";

const std::string PLOTS_PATH = "./benchmarks/embedding_matrix/";


struct csv_row {
  int dim;
  int index;
  bool witness;
  int scanned;
  std::string verdict;
  std::string end_cause;
  double emb_ns;
  double blk_ns;
  double hyb_ns;
};


std::vector<csv_row> load_csv() {
  std::vector<csv_row> rows;

  std::ifstream in(RESULT_PATH);
  if (!in) {
      return rows;
  }

  std::string line;
  std::getline(in, line);         // Header is read here, and ignored

  while (std::getline(in, line)) {
    std::vector<std::string> tokens;
    std::stringstream ss(line);
    std::string element;
    while (std::getline(ss, element, ',')) {
        tokens.push_back(element);
    }
    try {
        csv_row row;
        row.dim = std::stoi(tokens[0]);
        row.index = std::stoi(tokens[1]);
        row.witness = (tokens[2] == "1");
        row.scanned = std::stoi(tokens[3]);
        row.verdict = tokens[4];
        row.end_cause = tokens[5];
        row.emb_ns = std::stod(tokens[6]);
        row.blk_ns = std::stod(tokens[7]);
        row.hyb_ns = std::stod(tokens[8]);
        rows.push_back(row);
    } catch (const std::exception &) {
        continue;
    }
  }

  return rows;
}


double median(std::vector<double> values) {
  std::size_t n = values.size();

  if ((n % 2) != 0) {
      return values[n / 2];
  }

  return (values[n / 2 - 1] + values[n / 2]) / 2.0;
}


void write_plot(
  std::ofstream &out,
  std::string s_emb,
  std::string s_blk,
  std::string s_hyb,
  int mindim,
  int maxdim) {
    out << "\\begin{tikzpicture}\n"
        << "\\begin{axis}[\n"
        << "    title={SAT times},\n"
        << "    xlabel={Formula dimension},\n"
        << "    ylabel={Time (ns)},\n"
        << "    xmin=" << mindim << ", xmax=" << maxdim << ",\n"
        << "    legend pos=north west,\n"
        << "    ymajorgrids=true,\n"
        << "    grid style=dashed,\n"
        << "]\n"
        << "\\addplot[color=green, mark=circle] coordinates {"<< s_emb <<"};\n"
        << "\\addplot[color=black, mark=circle] coordinates {"<< s_blk <<"};\n"
        << "\\addplot[color=red, mark=circle] coordinates {"<< s_hyb <<"};\n"
        << "\\legend{embedding, black, hybrid}\n"
        << "\\end{axis}\n"
        << "\\end{tikzpicture}\n";
}


int main() {
  std::vector<csv_row> rows;
  rows = load_csv();
  int mindim, maxdim, nf;

  std::ifstream slv_par(PARAMETERS_PATH);
  json j = json::parse(slv_par);

  mindim = j.at("mindim").get<int>();
  maxdim = j.at("maxdim").get<int>();
  nf = j.at("nf").get<int>();

  int inter = maxdim - mindim + 1;

  // Statistical Analysis (Mean, Median and Standard Deviation)
  std::vector<double> mean_emb(inter), mean_blk(inter), mean_hyb(inter);
  std::vector<double> med_emb(inter), med_blk(inter), med_hyb(inter);
  std::vector<double> std_emb(inter), std_blk(inter), std_hyb(inter);

  // Means and medians
  for (int i = 0; i < inter; ++i) {
    double mean_e = 0, mean_b = 0, mean_h = 0;
    std::vector<double> med_e(nf), med_b(nf), med_h(nf);

    for (int n = 0; n < nf; ++n) {
        // ri = Real Index, used for selecting all of the nf formulas for each
        //      dimension, in this case it ranges from 0 to 99
        int ri = i * nf + n;
        mean_e += rows[ri].emb_ns;
        mean_b += rows[ri].blk_ns;
        mean_h += rows[ri].hyb_ns;
        med_e[n] = rows[ri].emb_ns;
        med_b[n] = rows[ri].blk_ns;
        med_h[n] = rows[ri].hyb_ns;
    }

    std::stable_sort(med_e.begin(), med_e.end());
    std::stable_sort(med_b.begin(), med_b.end());
    std::stable_sort(med_h.begin(), med_h.end());
    
    med_emb[i] = median(med_e);
    med_blk[i] = median(med_b);
    med_hyb[i] = median(med_h);

    mean_emb[i] = mean_e / nf;
    mean_blk[i] = mean_b / nf;
    mean_hyb[i] = mean_h / nf;
  }

  // Standard Deviation
  for (int i = 0; i < inter; ++i) {
      double std_e = 0, std_b = 0, std_h = 0;

      for (int n = 0; n < nf; ++n) {
          int ri = i * nf + n;
          std_e += pow(rows[ri].emb_ns - mean_emb[i], 2);
          std_b += pow(rows[ri].blk_ns - mean_blk[i], 2);
          std_h += pow(rows[ri].hyb_ns - mean_hyb[i], 2);
      }

      std_emb[i] = sqrt(std_e / nf);
      std_blk[i] = sqrt(std_b / nf);
      std_hyb[i] = sqrt(std_h / nf);
  }

  // LaTeX plots
  auto coords = [&](const std::vector<double> &v) {
      std::string s;
      for (int i = 0; i < inter; ++i) {
          s += "(" + std::to_string(i + mindim) + ","
             + std::to_string(v[i]) + ") ";
      }
      return s;
  };

  std::string s_emb = coords(mean_emb);
  std::string s_blk = coords(mean_blk);
  std::string s_hyb = coords(mean_hyb);

  // Means
  fs::path mean_path = fs::path(PLOTS_PATH) / "means.tex";
  std::ofstream out(mean_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << mean_path << "\n";
      return 1;
  }
  write_plot(out, s_emb, s_blk, s_hyb, mindim, maxdim);
  out.close();

  // Medians
  s_emb = coords(med_emb);
  s_blk = coords(med_blk);
  s_hyb = coords(med_hyb);
  fs::path median_path = fs::path(PLOTS_PATH) / "medians.tex";
  out.open(median_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << median_path << "\n";
      return 1;
  }
  write_plot(out, s_emb, s_blk, s_hyb, mindim, maxdim);
  out.close();

  // SAT related Analysis
  // In this section there will be every consideration about the:
  //    - Hit Rate % (how many times x dimension we found a trace)
  //    - Win Rate % (how many times x dimension we beat black)
  //    - Global Geometrical Speedup (black vs hybrid)
  //    - Geometrical Speedup x dimension

  // Hit rate & Win rate
  std::vector<int> witness_counter(inter, 0);
  std::vector<int> wins_counter(inter, 0);
  for (int i = 0; i < inter; ++i) {
    for (int n = 0; n < nf; n++) { 
      int ri = i * nf + n;
      if (rows[ri].witness) {
          ++witness_counter[i];
          if (rows[ri].emb_ns < rows[ri].blk_ns) {
              ++wins_counter[i];
          }
      }
    }
  }

  // Percentages calculation
  std::vector<double> hit_percentage(inter);
  std::vector<double> win_percentage(inter);

  for (int i = 0; i < inter; ++i) {
    hit_percentage[i] = ((double)witness_counter[i] / nf) * 100.0;
    win_percentage[i] = ((double)wins_counter[i] / nf) * 100.0;
  }

  std::string s_hitper = coords(hit_percentage);
  fs::path hit_path = fs::path(PLOTS_PATH) / "hit.tex";
  out.open(hit_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << hit_path << "\n";
      return 1;
  }
  
  out << "\\begin{tikzpicture}\n"
      << "\\begin{axis}[\n"
      << "    title={Hit Rate Percentage},\n"
      << "    xlabel={Formula dimension},\n"
      << "    ylabel={Percentage},\n"
      << "    xmin=" << mindim << ", xmax=" << maxdim << ",\n"
      << "    legend pos=north west,\n"
      << "    ymajorgrids=true,\n"
      << "    grid style=dashed,\n"
      << "]\n"
      << "\\addplot[color=black, mark=circle] coordinates {"<< s_hitper <<"};\n"
      << "\\legend{embedding}\n"
      << "\\end{axis}\n"
      << "\\end{tikzpicture}\n";
  
  out.close();

  std::string s_winper = coords(win_percentage);
  fs::path win_path = fs::path(PLOTS_PATH) / "win.tex";
  out.open(win_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << win_path << "\n";
      return 1;
  }
  
  out << "\\begin{tikzpicture}\n"
      << "\\begin{axis}[\n"
      << "    title={Win Rate Percentage},\n"
      << "    xlabel={Formula dimension},\n"
      << "    ylabel={Percentage},\n"
      << "    xmin=" << mindim << ", xmax=" << maxdim << ",\n"
      << "    legend pos=north west,\n"
      << "    ymajorgrids=true,\n"
      << "    grid style=dashed,\n"
      << "]\n"
      << "\\addplot[color=black, mark=circle] coordinates {"<< s_winper <<"};\n"
      << "\\legend{embedding}\n"
      << "\\end{axis}\n"
      << "\\end{tikzpicture}\n";
  
  out.close();

  std::vector<double> diffs(inter);
  for(int i = 0; i < inter; ++i) {
    diffs[i] = hit_percentage[i] - win_percentage[i];
  }

  std::string s_diffs = coords(diffs);
  fs::path diff_path = fs::path(PLOTS_PATH) / "diff.tex";
  out.open(diff_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << diff_path << "\n";
      return 1;
  }
  
  out << "\\begin{tikzpicture}\n"
      << "\\begin{axis}[\n"
      << "    title={Difference between Hits and Wins Percentage},\n"
      << "    xlabel={Formula dimension},\n"
      << "    ylabel={Percentage},\n"
      << "    xmin=" << mindim << ", xmax=" << maxdim << ",\n"
      << "    legend pos=north west,\n"
      << "    ymajorgrids=true,\n"
      << "    grid style=dashed,\n"
      << "]\n"
      << "\\addplot[color=black, mark=circle] coordinates {"<< s_diffs <<"};\n"
      << "\\legend{embedding}\n"
      << "\\end{axis}\n"
      << "\\end{tikzpicture}\n";

  out.close();

  // Global GS and GS x dimension
  std::vector<double> dim_gs(inter);
  double global_counter = 0.0, global_gs;

  for (int i = 0; i < inter; ++i) {
    double dim_counter = 0.0;
    for (int n = 0; n < nf; ++n) {
      int ri = i * nf + n;

      double speedup = rows[ri].blk_ns / rows[ri].hyb_ns; 
      dim_counter += std::log(speedup);
      global_counter += std::log(speedup); 
    }

    dim_gs[i] = std::exp(dim_counter / nf);
  }

  global_gs = std::exp(global_counter/ (inter * nf));
  std::cout << "hybrid è circa: "<< global_gs <<" volte piu' veloce di black\n";

  std::string s_gms = coords(dim_gs);
  fs::path gms_path = fs::path(PLOTS_PATH) / "gms.tex";
  out.open(gms_path, std::ios::out);
  if (!out) {
      std::cerr << "Cannot open: " << gms_path << "\n";
      return 1;
  }

  out << "\\begin{tikzpicture}\n"
      << "\\begin{axis}[\n"
      << "    title={Geometric Mean Speedup per Dimension},\n"
      << "    xlabel={Formula dimension},\n"
      << "    ylabel={GMS},\n"
      << "    xmin=" << mindim << ", xmax=" << maxdim << ",\n"
      << "    legend pos=north west,\n"
      << "    ymajorgrids=true,\n"
      << "    grid style=dashed,\n"
      << "]\n"
      << "\\addplot[color=blue, mark=square] coordinates {" << s_gms << "};\n"
      << "\\addplot[color=red, dashed, domain=" << mindim << ":" << maxdim  
      << "]  {1};\n"
      << "\\legend{Hybrid speedup, Equal performance}\n"
      << "\\end{axis}\n"
      << "\\end{tikzpicture}\n";

  out.close();

  return 0;
}