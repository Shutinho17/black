#include <algorithm>
#include <cmath>
#include <exception>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <string>

#include <nlohmann/json.hpp>
using json = nlohmann::json;

const std::string RESULT_PATH = 
  "./benchmarks/embedding_matrix/result_formulas.csv";

const std::string PARAMETERS_PATH =
  "./benchmarks/embedding_matrix/parameters.json";

struct csv_row{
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

double median(
  int nf,
  std::vector<double> values) {
    if(nf % 2) {
      int left = (nf / 2) - 1;
      int right = nf / 2;
      return (values[left] + values[right]) / 2.0;
    }
    return values[nf / 2];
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

    med_emb[i] = median(nf, med_e);
    med_blk[i] = median(nf, med_b);
    med_hyb[i] = median(nf, med_h);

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



  return 0;
  
}