// Exact bounded-helper decision for a small positive-integer register puzzle.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using N = std::int64_t;
using Values = std::vector<N>;
struct Solver {
    N limit, budget, visits = 0, final_tests = 0;
    Values targets, path, answer;
    bool unknown = false;
    bool contains(const Values &s, N x) const {
        return std::find(s.begin(), s.end(), x) != s.end();
    }
    bool produces(N a, N b, N t) const {
        return a + b == t || (t % a == 0 && t / a == b) || a - b == t || b - a == t ||
               (a % b == 0 && a / b == t) || (b % a == 0 && b / a == t);
    }
    bool derives(const Values &s, N t) const {
        for (std::size_t i = 0; i < s.size(); ++i)
            for (std::size_t j = 0; j <= i; ++j)
                if (produces(s[i], s[j], t))
                    return true;
        return false;
    }
    void close(Values &s) const {
        for (;;) {
            auto before = s.size();
            for (N t : targets)
                if (!contains(s, t) && derives(s, t))
                    s.push_back(t);
            if (s.size() == before)
                return;
        }
    }
    Values next(const Values &s) const {
        Values out;
        auto emit = [&](N x) {
            if (x > 0 && x <= limit && !contains(s, x))
                out.push_back(x);
        };
        for (std::size_t i = 0; i < s.size(); ++i)
            for (std::size_t j = 0; j <= i; ++j) {
                N a = s[i], b = s[j];
                emit(a + b);
                if (a <= limit / b)
                    emit(a * b);
                emit(std::abs(a - b));
                if (a % b == 0)
                    emit(a / b);
                if (b % a == 0)
                    emit(b / a);
            }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
        return out;
    }
    // Relax every other missing target to an available operand. Any unsupported
    // target must now use the last helper. Filtering is one-sided and exact.
    Values unsupported(Values const &closed, Values const &missing) const {
        Values must;
        for (N t : missing) {
            Values relaxed = closed;
            for (N u : missing)
                if (u != t)
                    relaxed.push_back(u);
            if (!derives(relaxed, t))
                must.push_back(t);
        }
        return must;
    }
    void inverse_partners(N t, N a, Values &out) const {
        if (t > a)
            out.push_back(t - a);
        if (a > t)
            out.push_back(a - t);
        if (t <= limit - a)
            out.push_back(t + a);
        if (t % a == 0)
            out.push_back(t / a);
        if (a % t == 0)
            out.push_back(a / t);
        if (t <= limit / a)
            out.push_back(t * a);
    }
    static void unique(Values &v) {
        std::sort(v.begin(), v.end());
        v.erase(std::unique(v.begin(), v.end()), v.end());
    }
    // Partners when all remaining targets except t are granted as free operands.
    Values partners(N t, Values const &s, Values const &missing) const {
        Values out;
        for (N v : s)
            inverse_partners(t, v, out);
        for (N v : missing)
            if (v != t)
                inverse_partners(t, v, out);
        if (t % 2 == 0)
            out.push_back(t / 2);
        N root = static_cast<N>(std::sqrt((long double)t));
        while ((root + 1) <= t / (root + 1))
            ++root;
        while (root > t / root)
            --root;
        if (t % root == 0 && t / root == root)
            out.push_back(root);
        unique(out);
        return out;
    }
    bool last_two(Values const &s, Values const &missing, Values const &options,
                  std::set<N> const &excluded) {
        Values must = unsupported(s, missing);
        std::vector<Values> lists;
        // t=1 can be made as x/x for any positive x. Omitting it weakens this filter safely.
        must.erase(std::remove(must.begin(), must.end(), 1), must.end());
        for (N t : must)
            lists.push_back(partners(t, s, missing));
        for (N x : options) {
            bool restricted = false;
            Values candidates;
            for (std::size_t j = 0; j < must.size(); ++j) {
                const auto &list = lists[j];
                if (std::binary_search(list.begin(), list.end(), x))
                    continue;
                if (!restricted) {
                    candidates = list;
                    inverse_partners(must[j], x, candidates);
                    unique(candidates);
                    restricted = true;
                } else {
                    candidates.erase(std::remove_if(candidates.begin(), candidates.end(),
                                                    [&](N y) {
                                                        return !std::binary_search(list.begin(),
                                                                                   list.end(), y) &&
                                                               !produces(x, y, must[j]);
                                                    }),
                                     candidates.end());
                }
                if (candidates.empty())
                    break;
            }
            if (restricted && candidates.empty())
                continue;
            Values first = s;
            first.push_back(x);
            close(first);
            Values rest;
            for (N t : missing)
                if (!contains(first, t))
                    rest.push_back(t);
            if (rest.empty()) {
                answer = path;
                answer.push_back(x);
                return true;
            }
            if (!restricted)
                candidates = next(first);
            for (N y : candidates) {
                if (excluded.count(y) || contains(first, y) || !derives(first, y))
                    continue;
                Values trial = first;
                trial.push_back(y);
                close(trial);
                if (std::all_of(rest.begin(), rest.end(),
                                [&](N t) { return contains(trial, t); })) {
                    answer = path;
                    answer.push_back(x);
                    answer.push_back(y);
                    return true;
                }
            }
        }
        return false;
    }
    bool last(Values const &s, Values const &missing, Values const &options) {
        ++final_tests;
        Values must = unsupported(s, missing);
        for (N x : options) {
            bool ok = true;
            for (N t : must) {
                bool hit = produces(x, x, t);
                for (N v : s)
                    if (!hit)
                        hit = produces(x, v, t);
                for (N v : missing)
                    if (!hit && v != t)
                        hit = produces(x, v, t);
                if (!hit) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            Values trial = s;
            trial.push_back(x);
            close(trial);
            if (std::all_of(missing.begin(), missing.end(),
                            [&](N t) { return contains(trial, t); })) {
                answer = path;
                answer.push_back(x);
                return true;
            }
        }
        return false;
    }
    // Persistent sets form nodes of a canonical search tree. A final helper set
    // has one greedy order: take its smallest currently generatable helper. A
    // skipped smaller alternative can never be selected later on this branch.
    bool visit(Values s, int left, std::set<N> excluded) {
        if (++visits > budget) {
            unknown = true;
            return false;
        }
        close(s);
        Values missing;
        for (N t : targets)
            if (!contains(s, t))
                missing.push_back(t);
        if (missing.empty()) {
            answer = path;
            return true;
        }
        if (!left)
            return false;
        Values options = next(s);
        options.erase(
            std::remove_if(options.begin(), options.end(), [&](N x) { return excluded.count(x); }),
            options.end());
        if (left == 1)
            return last(s, missing, options);
        if (left == 2)
            return last_two(s, missing, options, excluded);
        for (N x : options) {
            Values v = s;
            v.push_back(x);
            path.push_back(x);
            if (visit(v, left - 1, excluded))
                return true;
            path.pop_back();
            if (unknown)
                return false;
            excluded.insert(x);
        }
        return false;
    }
};
int main(int argc, char **argv) {
    if (argc != 1 && !(argc == 2 && std::string(argv[1]) == "--first-choices") &&
        !(argc == 3 && std::string(argv[1]) == "--first-helper"))
        return 2;
    int k, s, t;
    std::string id;
    while (std::cin >> id >> k >> s >> t) {
        Solver z;
        if (!(std::cin >> z.limit >> z.budget) || k < 0 || k > 48 || s < 1 || s > 48 ||
            t < 0 || t > 32 || z.limit < 1 || z.limit > 1000000000000000000LL ||
            z.budget <= 0 || z.budget > 1000000000000000000LL)
            return 3;
        Values initial(s);
        z.targets.resize(t);
        for (auto &x : initial)
            if (!(std::cin >> x) || x < 1 || x > z.limit) return 3;
        for (auto &x : z.targets)
            if (!(std::cin >> x) || x < 1 || x > z.limit) return 3;
        if (std::set<N>(initial.begin(), initial.end()).size() != initial.size() ||
            std::set<N>(z.targets.begin(), z.targets.end()).size() != z.targets.size())
            return 3;
        bool found;
        if (argc > 1) {
            z.close(initial);
            Values options = z.next(initial);
            if (argc == 2) {
                for (N x : options)
                    std::cout << x << ' ';
                std::cout << std::endl;
                continue;
            }
            N x = std::stoll(argv[2]);
            auto it = std::lower_bound(options.begin(), options.end(), x);
            if (k < 1 || it == options.end() || *it != x)
                return 3;
            std::set<N> earlier(options.begin(), it);
            initial.push_back(x);
            z.path.push_back(x);
            found = z.visit(initial, k - 1, earlier);
        } else
            found = z.visit(initial, k, {});
        std::cout << id << ' ' << k << ' '
                  << (found       ? "witness"
                      : z.unknown ? "unknown"
                                  : "exhausted")
                  << ' ' << z.visits << ' ' << z.final_tests;
        for (auto x : z.answer)
            std::cout << ' ' << x;
        std::cout << std::endl;
    }
}
