// Record which preceding nonlinear outputs reach each quantum control through
// the intervening linear gates. Two fixed interpretations of classical guards
// give reproducible structural fingerprints without enumerating transcripts.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using Word = std::uint64_t;

struct Frame {
    std::vector<Word> qubits;
    explicit Frame(int count) : qubits(count) {}

    void forget(Word tag) {
        for (Word &wire : qubits) wire &= ~tag;
    }
};

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const int width = std::atoi(argv[3]);
    FILE *source = std::fopen(argv[1], "rb");
    FILE *out = std::fopen(argv[2], "wb");
    if (!source || !out || width < 1) return 2;
    std::array<Frame, 2> frames = {Frame(width), Frame(width)};
    Word line_number = 0, count = 0;
    int depth = 0;
    char line[4096];
    while (std::fgets(line, sizeof(line), source)) {
        ++line_number;
        if (line[0] == 'P') {
            if (line[1] == 'U') ++depth;
            else if (line[1] == 'O') --depth;
            if (depth < 0) return 3;
            continue;
        }
        bool ccx = std::strncmp(line, "CCX ", 4) == 0;
        bool ccz = std::strncmp(line, "CCZ ", 4) == 0;
        bool cswap = std::strncmp(line, "CSWAP ", 6) == 0;
        bool cx = std::strncmp(line, "CX ", 3) == 0;
        bool swap = std::strncmp(line, "SWAP ", 5) == 0;
        bool reset = std::strncmp(line, "R ", 2) == 0 || std::strncmp(line, "HMR ", 4) == 0;
        const bool paid = ccx || ccz || cswap;
        if (!paid && !cx && !swap && !reset) continue;

        int q[3] = {}, arity = 0;
        for (char *p = line; (p = std::strchr(p, 'q')) != nullptr; ++p) {
            if (p[1] < '0' || p[1] > '9' || arity == 3) return 4;
            q[arity] = std::atoi(p+1);
            if (q[arity++] >= width) return 4;
        }
        if (arity != (paid ? 3 : (reset ? 1 : 2))) return 4;
        bool unconditional = depth == 0 && !std::strstr(line, " if ");
        const int shift = static_cast<int>(count % 64);
        const Word tag = Word(1) << shift;
        std::array<Word, 8> record = {line_number, ccx ? 1U : (ccz ? 2U : 3U)};
        for (int i = 0; i < 2; ++i) {
            auto &frame = frames[i];
            auto &state = frame.qubits;
            if (paid) {
                frame.forget(tag);
                Word p = state[q[0]], s = state[q[1]], t = state[q[2]];
                if (cswap) s ^= t;
                record[2 + 3*i] = std::rotr(p, shift);
                record[3 + 3*i] = std::rotr(s, shift);
                record[4 + 3*i] = ccz ? std::rotr(t, shift) : 0;
            }
            if (i == 1 && !unconditional) continue;
            if (ccx || cswap) {
                state[q[2]] ^= tag;
                if (cswap) state[q[1]] ^= tag;
            } else if (cx) {
                state[q[1]] ^= state[q[0]];
            } else if (swap) {
                std::swap(state[q[0]], state[q[1]]);
            } else if (reset) {
                state[q[0]] = 0;
            }
        }
        if (paid) {
            if (std::fwrite(record.data(), sizeof(Word), record.size(), out) != record.size()) return 5;
            ++count;
        }
    }
    if (depth || std::ferror(source) || std::fclose(out)) return 5;
    std::fclose(source);
    std::printf("%llu lines, %llu nonlinear operations\n", (unsigned long long)line_number, (unsigned long long)count);
}
