// Record 64 deterministic mask trajectories at the two cuts of the pinned 900Q
// decoder. Each uint64_t stores one classical bit in 64 lanes. Output is
// little-endian.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using Word = std::uint64_t;
constexpr int residual_base = 154959, mu_base = 154935, lambda_base = 154923;
constexpr int width = 12, rows = 4024;
constexpr long prefix = 1822800, tail = 82065720;
Word sample(Word &state) {
  Word z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
int main(int argc, char **argv) {
  bool mask_full = argc == 5 && std::strcmp(argv[3], "--mask-full") == 0;
  bool full = mask_full || (argc == 4 && std::strcmp(argv[3], "--full") == 0);
  bool mask_prefix = argc == 5 && std::strcmp(argv[3], "--mask-prefix") == 0;
  if (argc != 3 && !full && !mask_prefix)
    return 2;
  FILE *input = std::fopen(argv[1], "rb"), *out = std::fopen(argv[2], "wbx");
  if (!input || !out)
    return 3;
  std::vector<Word> bits(699050), stack;
  Word rng = 416580337, mask = ~Word(0);
  if (mask_prefix || mask_full) {
    FILE *raw = std::fopen(argv[4], "rb");
    if (!raw)
      return 3;
    for (int w = 0; w < 4095; ++w) {
      int lo = std::fgetc(raw), hi = std::fgetc(raw);
      if (lo == EOF || hi == EOF || hi >= 16)
        return 10;
      for (int j = 0; j < width; ++j)
        bits[w * width + j] = ((lo + 256 * hi) >> j) & 1 ? mask : 0;
    }
    if (std::fgetc(raw) != EOF || std::ferror(raw))
      return 10;
    std::fclose(raw);
  } else {
    for (int i = 0; i < 49140; ++i)
      bits[i] = sample(rng);
  }
  char line[1024];
  bool reached = false;
  for (long k = 1; k <= (full ? 178500000L : tail); ++k) {
    if (!std::fgets(line, sizeof(line), input))
      return 4;
    char *guard = std::strstr(line, " if b");
    if (std::strncmp(line, "PUSH_CONDITION", 14) == 0) {
      if (!guard)
        return 5;
      stack.push_back(mask);
      mask &= bits.at(std::atoi(guard + 5));
    } else if (std::strncmp(line, "POP_CONDITION", 13) == 0) {
      if (stack.empty())
        return 5;
      mask = stack.back();
      stack.pop_back();
    } else if (std::strncmp(line, "BIT_", 4) == 0) {
      char *dest = std::strchr(line, 'b');
      if (!dest)
        return 5;
      Word &b = bits.at(std::atoi(dest + 1));
      Word active = guard ? mask & bits.at(std::atoi(guard + 5)) : mask;
      if (std::strncmp(line, "BIT_STORE0 ", 11) == 0)
        b &= ~active;
      else if (std::strncmp(line, "BIT_STORE1 ", 11) == 0)
        b |= active;
      else if (std::strncmp(line, "BIT_INVERT ", 11) == 0)
        b ^= active;
      else
        return 6;
    } else if (std::strncmp(line, "HMR ", 4) == 0) {
      // An unmodelled measured classical input would invalidate these
      // trajectories.
      return 7;
    }
    bool finish =
        full ? std::strcmp(line, "BIT_STORE0 b658312\n") == 0 : k == tail;
    if (k == prefix || finish) {
      if (!stack.empty())
        return 8;
      if (k == prefix && std::fwrite(&bits[residual_base], sizeof(Word),
                                     rows * width, out) != rows * width)
        return 9;
      if (k == prefix && mask_prefix) {
        reached = true;
        break;
      }
      if (finish &&
          (std::fwrite(&bits[mu_base], sizeof(Word), width, out) != width ||
           std::fwrite(&bits[lambda_base], sizeof(Word), width, out) != width))
        return 9;
      if (finish) {
        reached = true;
        break;
      }
    }
  }
  std::fclose(input);
  return std::fclose(out) == 0 && reached ? 0 : 9;
}
