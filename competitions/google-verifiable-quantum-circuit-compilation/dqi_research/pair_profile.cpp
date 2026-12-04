// Compare exact affine-line agreement by field rows and by unordered site
// pairs. Input: little-endian uint16, field powers, ordinary slopes, then
// complete residual rows.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Word = std::uint16_t;
using Clock = std::chrono::steady_clock;
constexpr int q = 4096, ordinary = 4024;

std::vector<Word> read_words(std::ifstream &stream, int n) {
  std::vector<Word> result(n);
  if (!stream.read(reinterpret_cast<char *>(result.data()), n * sizeof(Word)))
    throw std::runtime_error("incomplete chart or mask");
  return result;
}

struct Field {
  std::vector<Word> powers, logs;
  explicit Field(std::vector<Word> orbit) : powers(2 * (q - 1)), logs(q, q) {
    for (int k = 0; k < q - 1; ++k) {
      Word x = orbit[k];
      if (!x || x >= q || logs[x] != q)
        throw std::runtime_error("bad field orbit");
      logs[x] = k;
      powers[k] = powers[k + q - 1] = x;
    }
  }
  int product(int a, int b) const {
    return a && b ? powers[logs[a] + logs[b]] : 0;
  }
};

struct Optimal {
  int merit = 0, x = 0, y = 0;
  void offer(int m, int a, int b) {
    if (m > merit) {
      merit = m;
      x = a;
      y = b;
    }
  }
};

// Count each unordered pair at its earlier matching site. A timestamp resets
// only the bins touched at that site, including the infinity vote at slope
// zero.
Optimal pairs(const Field &f, const std::vector<Word> &a,
              const std::vector<Word> &r) {
  const int n = a.size();
  std::vector<int> counts(q), stamp(q, -1);
  Optimal best;
  for (int i = 0; i < n; ++i) {
    if (n - i + 1 <= best.merit)
      break;
    int top = 1, index = 0;
    stamp[0] = i;
    counts[0] = 1; // The infinity coordinate receives 0, so it votes for x=0.
    for (int j = i + 1; j < n; ++j) {
      int dy = r[i] ^ r[j], bin = 0;
      if (dy) {
        int k = int(f.logs[dy]) - int(f.logs[a[i] ^ a[j]]);
        bin = 1 + (k < 0 ? k + q - 1 : k);
      }
      if (stamp[bin] != i) {
        stamp[bin] = i;
        counts[bin] = 0;
      }
      int votes = ++counts[bin];
      if (votes > top) {
        top = votes;
        index = bin;
      }
    }
    int x = index ? f.powers[index - 1] : 0;
    best.offer(1 + top, x, r[i] ^ f.product(a[i], x));
  }
  return best;
}

Optimal rows(const std::vector<Word> &products, const std::vector<Word> &r) {
  std::vector<int> counts(q);
  Optimal best;
  const int n = r.size();
  for (int x = 0; x < q; ++x) {
    std::fill(counts.begin(), counts.end(), 0);
    for (int i = 0; i < n; ++i)
      ++counts[r[i] ^ products[x * n + i]];
    auto p = std::max_element(counts.begin(), counts.end());
    best.offer(*p + (x == 0), x, int(p - counts.begin()));
  }
  return best;
}

// A standard sparse histogram visits only occupied bins and also avoids the
// O(q) maximum scan per row. The table of matrix images is shared by masks.
Optimal sparse_rows(const std::vector<Word> &products,
                    const std::vector<Word> &r) {
  std::vector<int> counts(q), stamp(q, -1);
  Optimal best;
  const int n = r.size();
  for (int x = 0; x < q; ++x) {
    int top = 0, y = 0;
    for (int i = 0; i < n; ++i) {
      int v = r[i] ^ products[x * n + i];
      if (stamp[v] != x) {
        stamp[v] = x;
        counts[v] = 0;
      }
      int hits = ++counts[v];
      if (hits > top) {
        top = hits;
        y = v;
      }
    }
    best.offer(top + (x == 0), x, y);
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  std::ifstream in(argv[1], std::ios::binary);
  int n = std::stoi(argv[2]), masks = std::stoi(argv[3]);
  if (n < 1 || n > ordinary || masks < 1 ||
      std::numeric_limits<Word>::digits != 16)
    return 2;
  auto orbit = read_words(in, q - 1);
  Field field(orbit);
  auto slopes = read_words(in, ordinary);
  slopes.resize(n);
  slopes.push_back(0);
  auto sorted = slopes;
  std::sort(sorted.begin(), sorted.end());
  if (sorted.back() >= q ||
      std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
    return 3;
  std::vector<Word> products(q * (n + 1));
  for (int x = 0; x < q; ++x)
    for (int i = 0; i <= n; ++i)
      products[x * (n + 1) + i] = field.product(x, slopes[i]);
  double pair_seconds = 0, row_seconds = 0, sparse_seconds = 0;
  std::cout << "{\"profiles\":[";
  for (int k = 0; k < masks; ++k) {
    auto r = read_words(in, ordinary);
    if (*std::max_element(r.begin(), r.end()) >= q)
      return 3;
    r.resize(n);
    r.push_back(0); // Received value at the finite zero slope.
    Optimal a, b, c;
    auto timed = [&](auto fn, Optimal &out, double &seconds) {
      auto start = Clock::now();
      out = fn();
      seconds += std::chrono::duration<double>(Clock::now() - start).count();
    };
    auto by_pair = [&] { return pairs(field, slopes, r); };
    auto by_row = [&] { return rows(products, r); };
    auto sparse = [&] { return sparse_rows(products, r); };
    if (k % 3 == 0) {
      timed(by_row, a, row_seconds);
      timed(by_pair, b, pair_seconds);
      timed(sparse, c, sparse_seconds);
    }
    if (k % 3 == 1) {
      timed(sparse, c, sparse_seconds);
      timed(by_row, a, row_seconds);
      timed(by_pair, b, pair_seconds);
    }
    if (k % 3 == 2) {
      timed(by_pair, b, pair_seconds);
      timed(sparse, c, sparse_seconds);
      timed(by_row, a, row_seconds);
    }
    int realized = (b.x == 0);
    for (int i = 0; i <= n; ++i)
      realized += (field.product(b.x, slopes[i]) ^ b.y) == r[i];
    if (realized != a.merit || realized != b.merit || realized != c.merit)
      return 4;
    if (k)
      std::cout << ",";
    std::cout << "[" << b.merit << "," << b.x << "," << b.y << "]";
  }
  if (in.peek() != std::char_traits<char>::eof())
    return 3;
  std::cout << "],\"ordinary_sites\":" << n
            << ",\"pair_seconds\":" << pair_seconds
            << ",\"histogram_seconds\":" << row_seconds
            << ",\"sparse_histogram_seconds\":" << sparse_seconds << "}\n";
}
