// Insert an anchored finite-field mode search into one digest-pinned native DQI circuit.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int bits = 12, residuals = 4024, mode_rows = 4025, padded_rows = 4096;
constexpr int normal = 154959, native_score = 154896, native_lambda = 154923, native_mu = 154935;
// This classical range is unused at the prefix cut. The entire range is cleared before handover.
constexpr int words = 250000, diff = words + padded_rows * bits, greater = diff + bits;
constexpr int equal = greater + 1, count = equal + 1, best = count + bits;
constexpr int mode_value = best + bits, scratch = mode_value + bits;
// These bits survive the native six-anchor selector and are cleared after the comparison.
constexpr int saved_score = 692000, saved_mu = saved_score + bits, saved_lambda = saved_mu + bits;
constexpr int saved_scratch = saved_lambda + bits;
// The emitter verifies these coordinates have no native read or write through the second cut.
// They are restored to their initial zero state before the parent first uses them.
constexpr int original_residuals = 610000, actual = original_residuals + residuals * bits;
constexpr int projected = actual + bits, is_zero = projected + bits;
constexpr long prefix_end = 1822800, native_selector_end = 82065720, source_lines = 132100188;
FILE *output;

void zero(int target) { std::fprintf(output, "BIT_STORE0 b%d\n", target); }
void one(int target) { std::fprintf(output, "BIT_STORE1 b%d\n", target); }
void flip(int target) { std::fprintf(output, "BIT_INVERT b%d\n", target); }
void xor_if(int target, int control) {
    std::fprintf(output, "BIT_INVERT b%d if b%d\n", target, control);
}
void clear_if(int target, int control) {
    std::fprintf(output, "BIT_STORE0 b%d if b%d\n", target, control);
}
void push(int control) { std::fprintf(output, "PUSH_CONDITION if b%d\n", control); }
void pop() { std::fputs("POP_CONDITION\n", output); }

void clear_word(int target) {
    for (int j = 0; j < bits; ++j)
        zero(target + j);
}
void copy_word(int target, int source) {
    for (int j = 0; j < bits; ++j) {
        zero(target + j);
        xor_if(target + j, source + j);
    }
}
void matrix_vector(int target, const uint16_t *matrix, int source) {
    for (int j = 0; j < bits; ++j) {
        zero(target + j);
        for (int k = 0; k < bits; ++k)
            if (matrix[j] >> k & 1)
                xor_if(target + j, source + k);
    }
}

// Comparing least-significant bits first lets each higher unequal bit set the result.
void compare(int a, int b, int result, int difference) {
    zero(result);
    for (int j = 0; j < bits; ++j) {
        zero(difference + j);
        xor_if(difference + j, a + j);
        xor_if(difference + j, b + j);
        xor_if(result, a + j);
        clear_if(result, difference + j);
        xor_if(result, a + j);
    }
}
void compare_exchange(int first, int second) {
    int a = words + bits * first;
    int b = words + bits * second;
    compare(a, b, greater, diff);
    push(greater);
    for (int j = 0; j < bits; ++j) {
        xor_if(a + j, diff + j);
        xor_if(b + j, diff + j);
    }
    pop();
}
// Batcher odd-even mergesort is a fixed circuit independent of the measurement words.
void odd_even_merge(int start, int size, int stride) {
    int step = stride * 2;
    if (step < size) {
        odd_even_merge(start, size, step);
        odd_even_merge(start + stride, size, step);
        for (int i = start + stride; i + stride < start + size; i += step)
            compare_exchange(i, i + stride);
    } else {
        compare_exchange(start, start + stride);
    }
}
void sort_words(int start, int size) {
    if (size > 1) {
        sort_words(start, size / 2);
        sort_words(start + size / 2, size / 2);
        odd_even_merge(start, size, 1);
    }
}
void increment(int target) {
    for (int j = 0; j < bits - 1; ++j)
        push(target + j);
    flip(target + bits - 1);
    for (int j = bits - 2; j >= 0; --j) {
        pop();
        flip(target + j);
    }
}
void select_mode() {
    clear_word(count);
    clear_word(best);
    clear_word(mode_value);
    for (int i = 0; i < mode_rows; ++i) {
        int word = words + bits * i;
        if (i) {
            one(equal);
            for (int j = 0; j < bits; ++j) {
                zero(diff);
                xor_if(diff, word + j);
                xor_if(diff, word - bits + j);
                clear_if(equal, diff);
            }
            flip(equal);
            push(equal);
            clear_word(count);
            pop();
        }
        increment(count);
        compare(count, best, greater, diff);
        push(greater);
        copy_word(best, count);
        copy_word(mode_value, word);
        pop();
    }
}

void prepare_anchor(int anchor, FILE *map_file) {
    std::vector<uint16_t> maps((residuals - 1) * bits + bits * 2);
    if (std::fread(maps.data(), sizeof(uint16_t), maps.size(), map_file) != maps.size())
        throw std::runtime_error("Truncated field matrices");
    int anchor_word = normal + bits * anchor;
    int row = 0;
    for (int i = 0; i < residuals; ++i) {
        if (i == anchor)
            continue;
        copy_word(scratch, normal + bits * i);
        for (int j = 0; j < bits; ++j)
            xor_if(scratch + j, anchor_word + j);
        matrix_vector(words + bits * row, &maps[bits * row], scratch);
        ++row;
    }
    // Add the mu=0 and lambda=0 bonus points before padding to the next power of two.
    clear_word(words + bits * row++);
    matrix_vector(words + bits * row++, &maps[residuals * bits], anchor_word);
    for (; row < padded_rows; ++row)
        for (int j = 0; j < bits; ++j)
            one(words + bits * row + j);
    sort_words(0, padded_rows);
    select_mode();
    compare(best, saved_score, greater, diff);
    push(greater);
    copy_word(saved_score, best);
    copy_word(saved_mu, mode_value);
    matrix_vector(saved_lambda, &maps[(residuals - 1) * bits], mode_value);
    for (int j = 0; j < bits; ++j)
        xor_if(saved_lambda + j, anchor_word + j);
    pop();
}

void combine_selectors() {
    clear_word(saved_scratch);
    for (int j = 0; j < 4; ++j)
        xor_if(saved_scratch + j, native_score + j);
    int result = saved_scratch + bits, difference = result + 1;
    compare(saved_score, saved_scratch, result, difference);
    push(result);
    copy_word(native_lambda, saved_lambda);
    copy_word(native_mu, saved_mu);
    pop();
    for (int i = saved_score; i < difference + bits; ++i)
        zero(i);
}

void count_zero_word(int word) {
    one(is_zero);
    for (int j = 0; j < bits; ++j)
        clear_if(is_zero, word + j);
    push(is_zero);
    increment(actual);
    pop();
}

// Compare the best anchored gauge with the full merit of the actual native incumbent.
void combine_full(const std::filesystem::path &map_dir) {
    auto path = map_dir / "gauge-matrices.bin";
    FILE *file = std::fopen(path.string().c_str(), "rb");
    std::vector<uint16_t> matrices(residuals * bits);
    if (!file || std::fread(matrices.data(), sizeof(uint16_t), matrices.size(), file) != matrices.size())
        throw std::runtime_error("Missing full gauge matrices");
    std::fclose(file);
    clear_word(actual);
    count_zero_word(native_lambda);
    count_zero_word(native_mu);
    for (int i = 0; i < residuals; ++i) {
        matrix_vector(projected, &matrices[bits * i], native_mu);
        for (int j = 0; j < bits; ++j) {
            xor_if(projected + j, native_lambda + j);
            xor_if(projected + j, original_residuals + bits * i + j);
        }
        count_zero_word(projected);
    }
    increment(saved_score);  // The fixed anchor itself always vanishes.
    int result = saved_scratch, difference = result + 1;
    compare(saved_score, actual, result, difference);
    push(result);
    copy_word(native_lambda, saved_lambda);
    copy_word(native_mu, saved_mu);
    pop();
    for (int i = saved_score; i < difference + bits; ++i)
        zero(i);
    for (int i = original_residuals; i <= is_zero; ++i)
        zero(i);
}
} // namespace

int main(int argc, char **argv) {
    if (argc < 5)
        return 2;
    bool full = std::string(argv[4]) == "--full";
    if (full ? argc < 6 : argc != 5)
        return 2;
    std::vector<int> anchors;
    for (int j = full ? 5 : 4; j < argc; ++j) {
        int anchor = std::stoi(argv[j]);
        if (anchor < 0 || anchor >= residuals)
            return 2;
        anchors.push_back(anchor);
    }
    FILE *source = std::fopen(argv[1], "rb");
    output = std::fopen(argv[2], "wb");
    if (!source || !output)
        return 3;
    std::setvbuf(output, nullptr, _IOFBF, 1 << 20);
    auto map_dir = std::filesystem::path(argv[3]);
    char line[2048];
    long number = 0;
    while (std::fgets(line, sizeof(line), source)) {
        ++number;
        if (full && number <= native_selector_end) {
            for (const char *p = std::strchr(line, 'b'); p; p = std::strchr(p + 1, 'b')) {
                if (p[1] == '6') {
                    long id = std::strtol(p + 1, nullptr, 10);
                    if (original_residuals <= id && id <= is_zero)
                        throw std::runtime_error("Native prefix uses protected residual storage");
                }
            }
        }
        std::fputs(line, output);
        if (number == prefix_end) {
            clear_word(saved_score);
            clear_word(saved_lambda);
            clear_word(saved_mu);
            if (full)
                for (int i = 0; i < residuals; ++i)
                    copy_word(original_residuals + bits * i, normal + bits * i);
            for (int anchor : anchors) {
                auto path = map_dir / ("anchor-" + std::to_string(anchor) + ".bin");
                FILE *maps = std::fopen(path.string().c_str(), "rb");
                if (!maps)
                    return 4;
                prepare_anchor(anchor, maps);
                std::fclose(maps);
            }
            for (int i = words; i < scratch + bits; ++i)
                zero(i);
        }
        if (number == native_selector_end) {
            if (full) combine_full(map_dir);
            else combine_selectors();
        }
    }
    const bool io_error = std::ferror(source) || std::ferror(output);
    std::fclose(source);
    if (std::fclose(output) != 0 || io_error)
        return 6;
    return number == source_lines ? 0 : 5;
}
