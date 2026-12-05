// Exact search by paid auxiliary values. The Python driver constructs the forced-target
// forest ranks and the exceptional pair and triangle placements with integer arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Count = std::uint64_t;
int cardinality(Mask mask) { return std::popcount(mask); }

struct Pair {
    int a, b;
    Mask labels;
};
struct Triangle {
    int a, b, c;
    Mask labels;
};
struct Change {
    int value;
    Mask support, pinned;
};

struct Search {
    int limit, goal_count, selected_branch;
    Count node_limit, nodes = 0, terminal_checks = 0;
    Mask all, initial_forced;
    bool complete_triangles, interrupted = false;
    std::vector<int> goals, available, path, witness;
    std::vector<unsigned char> present, forbidden, preferred, initial_rank;
    std::vector<Mask> goal_bit, support, pinned;
    std::vector<Change> changes;
    std::vector<std::vector<int>> anchors;
    std::vector<unsigned char> exceptional_operand;
    std::vector<std::uint32_t> entered;
    std::uint32_t epoch = 0;
    std::array<int, 13> rank_count{};
    std::vector<Pair> pairs;
    std::vector<Triangle> triangles;

    template <class Emit> void outputs(int a, int b, Emit emit) const {
        if (a < b)
            std::swap(a, b);
        if (a <= limit - b)
            emit(a + b);
        if (a > b)
            emit(a - b);
        if (a <= limit / b)
            emit(a * b);
        if (a % b == 0)
            emit(a / b);
    }
    bool generatable(int v) const {
        // Solving an oriented operation backwards has the same positive integer
        // candidates as computing on the output and one operand.
        if (v == 1)
            return true;
        for (int a : available) {
            bool found = false;
            outputs(v, a, [&](int b) {
                if (present[b])
                    found = true;
            });
            if (found)
                return true;
        }
        return false;
    }
    void add(int value) {
        if (!present[value]) {
            present[value] = 1;
            available.push_back(value);
        }
    }
    void restore(std::size_t mark) {
        while (available.size() > mark) {
            present[available.back()] = 0;
            available.pop_back();
        }
    }
    Mask close(Mask hit) {
        Mask previous;
        do {
            previous = hit;
            for (int t : goals)
                if (!(hit & goal_bit[t]) && generatable(t)) {
                    add(t);
                    hit |= goal_bit[t];
                }
        } while (hit != previous);
        return hit;
    }
    std::vector<int> frontier(bool ordered = true) {
        if (++epoch == 0) {
            std::fill(entered.begin(), entered.end(), 0);
            ++epoch;
        }
        std::vector<int> result;
        for (std::size_t j = 0; j < available.size(); ++j)
            for (std::size_t k = 0; k <= j; ++k)
                outputs(available[j], available[k], [&](int v) {
                    if (!present[v] && !forbidden[v] && !goal_bit[v] && entered[v] != epoch) {
                        entered[v] = epoch;
                        result.push_back(v);
                    }
                });
        if (ordered)
            std::sort(result.begin(), result.end(), [&](int a, int b) {
                if (preferred[a] != preferred[b])
                    return preferred[a] > preferred[b];
                return a < b;
            });
        return result;
    }
    int rank(int value) const {
        // Each additional distinct target grounded by a paid operand can raise
        // graphic rank by at most one. Target count is an independent upper bound.
        return std::min(cardinality(support[value]),
                        initial_rank[value] + cardinality(pinned[value]));
    }
    int largest(int count) const {
        int total = 0;
        for (int r = goal_count; r > 0 && count; --r) {
            int take = std::min(count, rank_count[r]);
            total += take * r;
            count -= take;
        }
        return total;
    }
    void condition(int x) {
        for (int t : goals)
            outputs(t, x, [&](int value) {
                const Mask label = goal_bit[t];
                if (goal_bit[value] || (pinned[value] & label))
                    return;
                changes.push_back({value, support[value], pinned[value]});
                if (!(support[value] & label))
                    anchors[std::countr_zero(label)].push_back(value);
                --rank_count[rank(value)];
                support[value] |= label;
                pinned[value] |= label;
                ++rank_count[rank(value)];
            });
    }
    void undo(std::size_t mark) {
        while (changes.size() > mark) {
            auto [v, s, p] = changes.back();
            changes.pop_back();
            Mask removed = support[v] & ~s;
            if (removed)
                anchors[std::countr_zero(removed)].pop_back();
            --rank_count[rank(v)];
            support[v] = s;
            pinned[v] = p;
            ++rank_count[rank(v)];
        }
    }
    bool pair_possible(Mask forced) const {
        int required = cardinality(forced);
        if (largest(2) + 1 >= required)
            return true;
        for (auto [a, b, labels] : pairs) {
            if (!(forced & ~(labels | support[a] | support[b])) &&
                rank(a) + rank(b) + cardinality(labels & forced) >= required)
                return true;
        }
        return false;
    }
    bool can_be_first(int x, int minimum_rank, Mask forced) const {
        if (rank(x) >= minimum_rank)
            return true;
        for (auto [a, b, c, labels] : triangles) {
            if (x != a && x != b && x != c)
                continue;
            if (present[a] || present[b] || present[c] || forbidden[a] || forbidden[b] ||
                forbidden[c])
                continue;
            const Mask pair_labels = labels & forced;
            if (cardinality(pair_labels) >= 3 &&
                !(forced & ~(pair_labels | support[a] | support[b] | support[c])) &&
                cardinality(forced) <= cardinality(pair_labels) + rank(a) + rank(b) + rank(c))
                return true;
        }
        return false;
    }
    bool last_two(Mask hit, Mask forced) {
        if (!pair_possible(forced))
            return false;
        int other = largest(1), required = cardinality(forced);
        for (int x : frontier(false)) {
            if (rank(x) + other + 1 < required && !exceptional_operand[x])
                continue;
            Mask missing = forced & ~support[x];
            int goal = -1;
            for (int j = 0; j < goal_count; ++j)
                if ((missing >> j & 1u) && (goal < 0 || anchors[j].size() < anchors[goal].size()))
                    goal = j;
            auto mark = available.size();
            add(x);
            Mask after = support[x] ? close(hit) : hit;
            if (after == all) {
                witness = path;
                witness.push_back(x);
                restore(mark);
                return true;
            }
            auto try_second = [&](int y) {
                if (present[y] || forbidden[y] || goal_bit[y])
                    return false;
                Mask left = missing & ~support[y];
                if (left)
                    outputs(x, y, [&](int v) { left &= ~goal_bit[v]; });
                if (left || !generatable(y))
                    return false;
                ++terminal_checks;
                auto save = available.size();
                add(y);
                bool done = close(after) == all;
                restore(save);
                if (done) {
                    witness = path;
                    witness.push_back(x);
                    witness.push_back(y);
                }
                return done;
            };
            bool found = false;
            for (int j = 0; j < goal_count && !found; ++j) {
                if (goal >= 0 ? j != goal : bool(after >> j & 1u))
                    continue;
                for (int y : anchors[j])
                    if (try_second(y)) {
                        found = true;
                        break;
                    }
                if (!found)
                    outputs(x, goals[j], [&](int y) {
                        if (!found)
                            found = try_second(y);
                    });
            }
            restore(mark);
            if (found)
                return true;
        }
        return false;
    }
    bool last(Mask hit, Mask forced) {
        ++terminal_checks;
        // A single helper can cover a forced label only through a singleton incidence.
        for (int x : frontier())
            if (!(forced & ~support[x])) {
                auto save = available.size();
                add(x);
                bool found = close(hit) == all;
                restore(save);
                if (found) {
                    witness = path;
                    witness.push_back(x);
                    return true;
                }
            }
        return false;
    }
    bool visit(Mask hit, Mask forced, int remaining, bool root = false) {
        if (++nodes > node_limit) {
            interrupted = true;
            return false;
        }
        if (hit == all) {
            witness = path;
            return true;
        }
        if (remaining == 0)
            return false;
        if (remaining == 1)
            return last(hit, forced);
        if (remaining == 2 && !root)
            return last_two(hit, forced);
        const int need =
            (remaining == 3 && complete_triangles) ? cardinality(forced) - 2 - largest(2) : 0;
        std::vector<int> options = frontier(), skipped;
        bool found = false;
        for (std::size_t j = 0; j < options.size() && !interrupted && !found; ++j) {
            int x = options[j];
            if ((!root || selected_branch < 0 || selected_branch == static_cast<int>(j)) &&
                (need <= 0 || can_be_first(x, need, forced))) {
                auto mark = available.size(), ledger = changes.size();
                Mask next_forced = forced & ~support[x];
                add(x);
                path.push_back(x);
                condition(x);
                found = visit(close(hit), next_forced, remaining - 1);
                undo(ledger);
                path.pop_back();
                restore(mark);
            }
            forbidden[x] = 1;
            skipped.push_back(x);
        }
        for (int x : skipped)
            forbidden[x] = 0;
        return found;
    }
};
int one_case() {
    Search s;
    int starts, preferred, records, n_pairs, n_triangles, helpers;
    if (!(std::cin >> s.limit >> starts >> s.goal_count >> preferred >> helpers >>
          s.selected_branch >> s.node_limit))
        return 2;
    if (preferred < 0 || s.selected_branch < -1 || s.limit < 1 || s.limit > 5000000 || starts < 1 ||
        s.goal_count < 1 || s.goal_count > 12 || helpers < 0 || !s.node_limit)
        return 2;
    s.all = (1u << s.goal_count) - 1;
    s.rank_count[0] = s.limit;
    s.goal_bit.resize(s.limit + 1);
    s.support.resize(s.limit + 1);
    s.pinned.resize(s.limit + 1);
    s.initial_rank.resize(s.limit + 1);
    s.present.resize(s.limit + 1);
    s.forbidden.resize(s.limit + 1);
    s.preferred.resize(s.limit + 1);
    s.exceptional_operand.resize(s.limit + 1);
    s.entered.resize(s.limit + 1);
    s.anchors.resize(s.goal_count);
    auto value = [&]() {
        int v = 0;
        std::cin >> v;
        if (v < 1 || v > s.limit)
            throw std::runtime_error("value outside limit");
        return v;
    };
    for (int i = 0; i < starts; ++i)
        s.add(value());
    for (int i = 0; i < s.goal_count; ++i) {
        int v = value();
        if (s.goal_bit[v] || s.present[v])
            return 2;
        s.goals.push_back(v);
        s.goal_bit[v] = 1u << i;
    }
    for (int i = 0; i < preferred; ++i)
        s.preferred[value()] = 1;
    std::cin >> s.initial_forced >> records;
    if (s.initial_forced > s.all || records < 0)
        return 2;
    for (int i = 0; i < records; ++i) {
        int v = value(), r;
        Mask m;
        std::cin >> m >> r;
        if (m > s.all || r < 0 || r > cardinality(m) || s.support[v])
            return 2;
        for (int j = 0; j < s.goal_count; ++j)
            if (m >> j & 1u)
                s.anchors[j].push_back(v);
        s.support[v] = m;
        s.initial_rank[v] = static_cast<unsigned char>(r);
        --s.rank_count[0];
        ++s.rank_count[r];
    }
    std::cin >> n_pairs;
    if (n_pairs < 0)
        return 2;
    for (int i = 0; i < n_pairs; ++i) {
        int a = value(), b = value();
        Mask mask = 0;
        s.outputs(a, b, [&](int t) { mask |= s.goal_bit[t]; });
        s.pairs.push_back({a, b, mask});
        s.exceptional_operand[a] = s.exceptional_operand[b] = 1;
    }
    std::cin >> n_triangles;
    if (n_triangles < -1)
        return 2;
    s.complete_triangles = n_triangles >= 0;
    for (int i = 0; i < n_triangles; ++i) {
        int a = value(), b = value(), c = value();
        Mask mask = 0;
        for (auto [u, v] : {std::pair{a, b}, std::pair{a, c}, std::pair{b, c}})
            s.outputs(u, v, [&](int t) { mask |= s.goal_bit[t]; });
        s.triangles.push_back({a, b, c, mask});
    }
    if (!std::cin)
        return 2;
    auto hit = s.close(0), size = static_cast<unsigned>(s.frontier().size());
    if (s.selected_branch >= static_cast<int>(size))
        return 2;
    bool found = s.visit(hit, s.initial_forced, helpers, true);
    std::cout << (found           ? "witness"
                  : s.interrupted ? "unknown"
                                  : "excluded")
              << ' ' << size << ' ' << s.nodes << ' ' << s.terminal_checks;
    for (int x : s.witness)
        std::cout << ' ' << x;
    std::cout << '\n';
    return 0;
}
int main() {
    while (std::cin >> std::ws && std::cin.peek() != std::char_traits<char>::eof()) {
        int rc = one_case();
        if (rc)
            return rc;
    }
    return 0;
}
