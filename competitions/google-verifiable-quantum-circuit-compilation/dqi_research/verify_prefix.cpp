// Prove the exact affine map at the selector entry by evaluating every input basis vector.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace {
using Word = uint64_t;
constexpr int inputs = 49140, work_bits = 204255, base = 154959, outputs = 4024 * 12;
constexpr int prefix_lines = 1822800, words_per_batch = 8, input_words = (inputs + 63) / 64;
using Batch = std::array<Word, words_per_batch>;
enum class Kind { copy_xor, zero, flip, conditional_zero };
struct Gate {
    int target, source;
    Kind kind;
};
struct Expected {
    int output;
    Word bits;
};

bool read_prefix(FILE *stream, std::vector<Gate> &gates) {
    char line[1024];
    for (int i = 0; i < prefix_lines; ++i) {
        if (!std::fgets(line, sizeof(line), stream))
            return false;
        if (!std::strncmp(line, "REGISTER ", 9) || !std::strncmp(line, "APPEND_TO_REGISTER ", 19))
            continue;
        bool invert = !std::strncmp(line, "BIT_INVERT ", 11);
        if (!invert && std::strncmp(line, "BIT_STORE0 ", 11))
            return false;
        int target = std::atoi(line + 12);
        const char *condition = std::strstr(line + 11, " if b");
        int source = condition ? std::atoi(condition + 5) : -1;
        if (target < 0 || target >= work_bits || source >= work_bits)
            return false;
        auto kind = invert ? (condition ? Kind::copy_xor : Kind::flip)
                           : (condition ? Kind::conditional_zero : Kind::zero);
        gates.push_back({target, source, kind});
    }
    return true;
}

bool live_slice(const std::vector<Gate> &gates, std::vector<Gate> &selected) {
    std::vector<bool> live(work_bits);
    std::fill_n(live.begin() + base, outputs, true);
    for (auto it = gates.rbegin(); it != gates.rend(); ++it) {
        if (!live[it->target])
            continue;
        if (it->kind == Kind::conditional_zero)
            return false;
        selected.push_back(*it);
        if (it->kind == Kind::copy_xor)
            live[it->source] = true;
        if (it->kind == Kind::zero)
            live[it->target] = false;
    }
    std::reverse(selected.begin(), selected.end());
    return true;
}

int read_reference(FILE *stream, std::vector<std::vector<Expected>> &columns) {
    char line[1024];
    if (!std::fgets(line, sizeof(line), stream))
        return -1;
    int rows = 0;
    while (std::fgets(line, sizeof(line), stream)) {
        char *cursor = line;
        int index = std::strtol(cursor, &cursor, 10);
        int source = std::strtol(cursor, &cursor, 10);
        if (index < 0 || index >= outputs / 12 || source < 0 || source >= inputs / 12)
            return -1;
        int bit = 12 * source, offset = bit % 64;
        for (int j = 0; j < 12; ++j) {
            Word mask = std::strtoul(cursor, &cursor, 16);
            if (mask >= 4096)
                return -1;
            Word low = mask << offset;
            if (low)
                columns[bit / 64].push_back({index * 12 + j, low});
            if (offset > 52) {
                Word high = mask >> (64 - offset);
                if (high)
                    columns[bit / 64 + 1].push_back({index * 12 + j, high});
            }
        }
        ++rows;
    }
    return rows;
}

bool check(const std::vector<Gate> &gates, const std::vector<std::vector<Expected>> &columns) {
    std::vector<Batch> state(work_bits), expected(outputs);
    // Block -1 is the all-zero input; every other block checks up to 512 independent unit inputs.
    for (int block = -1; block < input_words; block += block < 0 ? 1 : words_per_batch) {
        std::fill(state.begin(), state.end(), Batch{});
        std::fill(expected.begin(), expected.end(), Batch{});
        int count = block < 0 ? 1 : std::min(words_per_batch, input_words - block);
        if (block >= 0) {
            for (int w = 0; w < count; ++w) {
                int first = 64 * (block + w);
                for (int k = 0; k < 64 && first + k < inputs; ++k)
                    state[first + k][w] = Word(1) << k;
                for (const auto &entry : columns[block + w])
                    expected[entry.output][w] ^= entry.bits;
            }
        }
        for (const auto &gate : gates) {
            auto &target = state[gate.target];
            switch (gate.kind) {
            case Kind::copy_xor:
                for (int w = 0; w < words_per_batch; ++w)
                    target[w] ^= state[gate.source][w];
                break;
            case Kind::zero:
                target.fill(0);
                break;
            case Kind::flip:
                for (auto &word : target)
                    word = ~word;
                break;
            case Kind::conditional_zero:
                return false;
            }
        }
        for (int r = 0; r < outputs; ++r) {
            for (int w = 0; w < count; ++w) {
                if (state[base + r][w] != expected[r][w]) {
                    std::fprintf(stderr, "Mismatch in input block %d, output %d, word %d\n", block,
                                 r, w);
                    return false;
                }
            }
        }
    }
    return true;
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    FILE *source = std::fopen(argv[1], "rb"), *maps = std::fopen(argv[2], "rb");
    if (!source || !maps)
        return 2;
    std::vector<Gate> gates, selected;
    if (!read_prefix(source, gates) || !live_slice(gates, selected))
        return 3;
    std::vector<std::vector<Expected>> columns(input_words);
    int rows = read_reference(maps, columns);
    if (rows != 289728 || !check(selected, columns))
        return 4;
    std::printf("{\"status\":\"PASS_EXACT_AFFINE_PREFIX\",\"cut_line\":%d,\"input_bits\":%d,"
                "\"output_bits\":%d,\"coefficients_checked\":%lld,\"constant_terms_checked\":%d,"
                "\"live_affine_instructions\":%zu,\"source_matrix_rows\":%d}\n",
                prefix_lines, inputs, outputs, static_cast<long long>(inputs) * outputs, outputs,
                selected.size(), rows);
    std::fclose(maps);
    std::fclose(source);
    return 0;
}
