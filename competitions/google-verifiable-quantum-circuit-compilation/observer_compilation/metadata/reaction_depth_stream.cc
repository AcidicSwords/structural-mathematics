// Streaming port of Qualtran/Kickmix compute_reaction_depth.
//
// Upstream: quantumlib/Qualtran, commit
// f559b12af459e7e97e6c6c382434431c03b903c9,
// kickmix/src/kickmix/circuit/circuit_util.cc (Apache-2.0; see upstream/LICENSE).
// The recurrence below intentionally retains upstream operation order,
// conditional-reset semantics, frozen condition-stack entries, and final max.
// This is a memory workaround for known upstream issue #1993, not a new metric.
//
// INPUT CONTRACT: canonical .kmx emitted by the pinned native Circuit.to_file.
// In particular, Z_POW decimal angles have already undergone native 128-bit
// rounding. This is not an interchangeable parser for arbitrary raw decimals.
// Register declarations are metadata, not counted native operations.

#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/resource.h>
#include <vector>

using D = uint64_t;
using SV = std::string_view;

struct State {
    std::vector<D> x, z, c, conditions{0};
    uint64_t ops = 0, lines = 0, max_stack = 1, guarded = 0;
    std::map<std::string, uint64_t> counts;
    explicit State(size_t nq, size_t nb) : x(nq), z(nq), c(nb) {}
    static void bump(D &a, D b) { a = std::max(a, b); }
    size_t id(SV s, char prefix) const {
        if (s.size() < 2 || s[0] != prefix)
            throw std::runtime_error("wrong identifier kind: " + std::string(s));
        size_t v = 0;
        auto [end, err] = std::from_chars(s.data()+1, s.data()+s.size(), v);
        if (err != std::errc{} || end != s.data()+s.size())
            throw std::runtime_error("malformed identifier: " + std::string(s));
        const size_t bound = prefix == 'q' ? x.size() : c.size();
        if (v >= bound) throw std::runtime_error("identifier outside declared allocation");
        return v;
    }
    static bool integral_angle(SV a) {
        size_t start = (!a.empty() && (a[0] == '-' || a[0] == '+')) ? 1 : 0;
        auto dot = a.find('.');
        if (dot == SV::npos || dot == start || dot+1 == a.size())
            throw std::runtime_error("noncanonical angle");
        for (size_t j=start; j<a.size(); j++)
            if (j != dot && (a[j]<'0' || a[j]>'9'))
                throw std::runtime_error("nondecimal angle");
        for (size_t j=dot+1; j<a.size(); j++) if (a[j] != '0') return false;
        return true;
    }
    void line(const std::string &line) {
        ++lines;
        SV s(line);
        auto end_comment = s.find('#');
        if (end_comment != SV::npos) s = s.substr(0, end_comment);
        auto start = s.find_first_not_of(" \t\r");
        if (start == SV::npos) return;
        s.remove_prefix(start);
        const auto first_end = s.find_first_of(" \t\r");
        SV op = s.substr(0, first_end);
        // Canonical metadata strings use escaped #, quotes and newlines.
        if (op == "REGISTER" || op == "APPEND_TO_REGISTER") return;
        if (op == "INFO_TAG") {
            ++ops; ++counts["INFO_TAG"];
            return;
        }
        std::array<SV, 8> tokens;
        size_t n = 0;
        while (!s.empty()) {
            auto a = s.find_first_not_of(" \t\r");
            if (a == SV::npos) break;
            s.remove_prefix(a);
            auto b = s.find_first_of(" \t\r");
            if (n == tokens.size()) throw std::runtime_error("too many tokens");
            tokens[n++] = s.substr(0,b);
            if (b == SV::npos) break;
            s.remove_prefix(b);
        }
        bool has_guard = n>=3 && tokens[n-2] == "if";
        D cond = conditions.back();
        if (has_guard) { bump(cond, c[id(tokens[n-1], 'b')]); n -= 2; ++guarded; }
        bool unconditional = conditions.size()==1 && !has_guard;
        auto arity = [&](size_t expected) {
            if (n != expected+1) throw std::runtime_error("incorrect arity");
        };
        auto q = [&](size_t pos) { return id(tokens[pos], 'q'); };
        auto b = [&](size_t pos) { return id(tokens[pos], 'b'); };
        ++ops;
        ++counts[std::string(op) + (has_guard ? "_IF" : "")];
        if (op=="NEG") { arity(0); }
        else if (op=="DEBUG_PRINT") {
            // Canonical native export expands register debug targets.
            if (n>2) throw std::runtime_error("incorrect DEBUG_PRINT arity");
            if (n==2) {
                if (tokens[1][0]=='q') (void)q(1);
                else if (tokens[1][0]=='b') (void)b(1);
                else throw std::runtime_error("DEBUG_PRINT register not canonical");
            }
        } else if (op=="X") { arity(1); bump(x[q(1)], cond); }
        else if (op=="Z") { arity(1); bump(z[q(1)], cond); }
        else if (op=="BIT_INVERT") { arity(1); bump(c[b(1)], cond); }
        else if (op=="BIT_STORE0" || op=="BIT_STORE1") {
            arity(1);
            if (unconditional) c[b(1)]=0; else bump(c[b(1)],cond);
        } else if (op=="CX") {
            arity(2); auto a=q(1), t=q(2);
            bump(x[t],cond); bump(x[t],x[a]);
            bump(z[a],cond); bump(z[a],z[t]);
        } else if (op=="CZ") {
            arity(2); auto a=q(1), t=q(2);
            bump(z[t],cond); bump(z[t],x[a]);
            bump(z[a],cond); bump(z[a],x[t]);
        } else if (op=="SWAP") {
            arity(2); auto a=q(1), t=q(2);
            if (unconditional) { std::swap(x[t],x[a]); std::swap(z[t],z[a]); }
            else {
                bump(x[t],x[a]); bump(z[t],z[a]);
                bump(x[a],x[t]); bump(z[a],z[t]);
                bump(z[t],cond); bump(x[t],cond);
                bump(z[a],cond); bump(x[a],cond);
            }
        } else if (op=="R") {
            arity(1); auto t=q(1);
            if (unconditional) { x[t]=0; z[t]=0; } else bump(x[t],cond);
        } else if (op=="HMR") {
            arity(2); auto t=q(1), cb=b(2);
            if (unconditional) { c[cb]=z[t]+1; x[t]=0; z[t]=0; }
            else {
                bump(c[cb],cond); bump(c[cb],z[t]+1);
                bump(x[t],cond); bump(z[t],cond);
            }
        } else if (op=="CCX") {
            // Native iter_ops: q_control1 is the second printed control.
            arity(3); auto a=q(2), bq=q(1), t=q(3);
            bump(x[t],cond+1); bump(x[t],x[a]+1); bump(x[t],x[bq]+1);
            bump(z[a],cond+1); bump(z[a],z[t]+1); bump(z[a],x[bq]+1);
            bump(z[bq],cond+1); bump(z[bq],z[t]+1); bump(z[bq],x[a]+1);
        } else if (op=="CCZ") {
            arity(3); auto a=q(2), bq=q(1), t=q(3);
            bump(z[t],cond+1); bump(z[t],x[a]+1); bump(z[t],x[bq]+1);
            bump(z[a],cond+1); bump(z[a],x[t]+1); bump(z[a],x[bq]+1);
            bump(z[bq],cond+1); bump(z[bq],x[t]+1); bump(z[bq],x[a]+1);
        } else if (op=="CSWAP") {
            // iter_ops maps FIRST KMX qubit to q_control2, second to
            // q_control1, third to q_target: first is the Fredkin control.
            arity(3); auto ctl=q(1), a=q(2), t=q(3);
            D dx=std::max(x[t],x[a]), dz=std::max(z[t],z[a]), dxc=x[ctl];
            bump(x[t],cond+1); bump(x[t],dx+1); bump(x[t],dxc+1);
            bump(x[a],cond+1); bump(x[a],dx+1); bump(x[a],dxc+1);
            bump(z[t],cond+1); bump(z[t],dz+1); bump(z[t],dxc+1);
            bump(z[a],cond+1); bump(z[a],dz+1); bump(z[a],dxc+1);
            bump(z[ctl],cond+1); bump(z[ctl],dx+1); bump(z[ctl],dz+1);
        } else if (op=="Z_POW") {
            arity(2); auto t=q(1);
            if (integral_angle(tokens[2])) bump(z[t],cond);
            else { bump(z[t],cond+1); bump(z[t],x[t]+1); }
        } else if (op=="PUSH_CONDITION") {
            arity(0);
            if (!has_guard) throw std::runtime_error("missing PUSH_CONDITION guard");
            conditions.push_back(cond); max_stack=std::max(max_stack,uint64_t(conditions.size()));
        } else if (op=="POP_CONDITION") {
            arity(0);
            if (has_guard) throw std::runtime_error("unexpected POP_CONDITION guard");
            if (conditions.size()>1) conditions.pop_back();
        } else throw std::runtime_error("unknown operation: "+std::string(op));
    }
    D result() const {
        D d=0;
        for (const auto &v : {&x,&z,&c}) for (D a : *v) d=std::max(d,a);
        return d;
    }
};

int main(int argc,char **argv) {
    if (argc!=5 || std::string(argv[1])!="--canonical-kmx") {
        std::cerr<<"usage: reaction_depth_stream --canonical-kmx FILE NUM_QUBITS NUM_BITS\n";
        return 2;
    }
    auto start=std::chrono::steady_clock::now();
    State state(std::stoull(argv[3]),std::stoull(argv[4]));
    std::ifstream f(argv[2]);
    if (!f) { std::cerr<<"cannot open input\n"; return 2; }
    std::string line;
    try { while (std::getline(f,line)) state.line(line); }
    catch (const std::exception &e) {
        std::cerr<<"line "<<state.lines<<": "<<e.what()<<"\n"; return 1;
    }
    if (!f.eof()) { std::cerr<<"input I/O failure\n"; return 1; }
    rusage ru{}; getrusage(RUSAGE_SELF,&ru);
    auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"{\n  \"reaction_depth\": "<<state.result()
             <<",\n  \"num_operations\": "<<state.ops
             <<",\n  \"physical_lines\": "<<state.lines
             <<",\n  \"num_qubits\": "<<state.x.size()
             <<",\n  \"num_bits\": "<<state.c.size()
             <<",\n  \"guarded_operations\": "<<state.guarded
             <<",\n  \"max_condition_stack_size\": "<<state.max_stack
             <<",\n  \"final_condition_stack_size\": "<<state.conditions.size()
             <<",\n  \"max_rss_kib\": "<<ru.ru_maxrss
             <<",\n  \"elapsed_seconds\": "<<elapsed<<",\n  \"operation_counts\": {";
    bool comma=false;
    for (const auto &[key,value]:state.counts) {
        if (comma) std::cout<<",";
        comma=true; std::cout<<"\n    \""<<key<<"\": "<<value;
    }
    std::cout<<"\n  }\n}\n";
}

