// Exact logical-zero lifetime packing for canonical Kickmix assembly.
// No input, output, measurement record, or phase is specialized to a sample.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using SV = std::string_view;
enum Value : unsigned char { ZERO, ONE, UNKNOWN };
Value land(Value a, Value b) { return a==ZERO || b==ZERO ? ZERO : a==ONE && b==ONE ? ONE : UNKNOWN; }
Value join(Value a, Value b) { return a==b ? a : UNKNOWN; }
Value inv(Value a) { return a==ZERO ? ONE : a==ONE ? ZERO : UNKNOWN; }

// A conservative, exact abstraction. Each coordinate denotes a Boolean
// function of inputs and prior records. A nonlinear result gets a fresh
// coordinate; no independence of actual functions is assumed. Gaussian
// rebasing preserves every formal linear identity while bounding storage.
struct Affine {
    static constexpr int NQ=900, WORDS=64, CAP=WORDS*64;
    using Vec=std::array<uint64_t,WORDS>;
    std::array<Vec,NQ> rows{};
    int next=1;uint64_t rebases=0;int max_rebased_rank=0;
    static void add(Vec&a,const Vec&b) {for(int j=0;j<WORDS;++j)a[j]^=b[j];}
    static bool zero(const Vec&a) {for(auto w:a)if(w)return false;return true;}
    static bool one(const Vec&a) {if(a[0]!=1)return false;for(int j=1;j<WORDS;++j)if(a[j])return false;return true;}
    static int pivot(const Vec&a) {
        for(int j=WORDS-1;j>=0;--j)if(a[j])return 64*j+63-__builtin_clzll(a[j]);
        return -1;
    }
    static void set(Vec&a,int i){a[i/64]|=uint64_t(1)<<(i%64);}
    void rebase() {
        std::vector<Vec> basis;std::array<int,CAP> index;index.fill(-1);
        Vec c{};c[0]=1;basis.push_back(c);index[0]=0;
        std::array<Vec,NQ> reduced{};
        for(int q=0;q<NQ;++q) {
            Vec v=rows[q];
            for(int p;p=pivot(v),p>=0;) {
                if(index[p]<0){index[p]=basis.size();basis.push_back(v);set(reduced[q],index[p]);break;}
                set(reduced[q],index[p]);add(v,basis[index[p]]);
            }
        }
        rows=std::move(reduced);next=basis.size();++rebases;
        max_rebased_rank=std::max(max_rebased_rank,next);
    }
    Vec fresh() {if(next==CAP)rebase();Vec v{};set(v,next++);return v;}
    void unknown(int q){Vec v=fresh();rows[q]=v;}
    void unknown_xor(int q){Vec v=fresh();add(rows[q],v);}
    void nonlinear_xor(int a,int b,int t, bool unconditional) {
        if(unconditional) {
            if(zero(rows[a])||zero(rows[b]))return;
            if(rows[a]==rows[b]||one(rows[b])){add(rows[t],rows[a]);return;}
            if(one(rows[a])){add(rows[t],rows[b]);return;}
            Vec v=rows[a];add(v,rows[b]);if(one(v))return;
        }
        unknown_xor(t);
    }
    void controlled_swap(int a,int b,int c,bool classical) {
        if(rows[a]==rows[b])return;
        if(classical&&one(rows[c])){std::swap(rows[a],rows[b]);return;}
        Vec v=fresh();add(rows[a],v);add(rows[b],v);
    }
};

struct Program {
    static constexpr int NQ=900, NB=692061;
    std::array<int,NQ> where, home;
    std::vector<int> owner;
    std::array<bool,NQ> registered{};
    std::array<Value,NB> bit{};
    std::set<int> free;
    std::vector<Value> guards{ONE};
    std::map<std::string,uint64_t> counts, removed;
    std::ostream *output;
    Affine affine;
    bool use_affine;
    uint64_t lines=0, nq=0, live=0, peak=0, peak_line=0, resets=0, transfers=0;
    uint64_t omitted_zero_controls=0, register_count=0, quantum_ops=0;
    std::string peak_instruction;
    std::vector<std::pair<uint64_t,std::string>> peak_entries;
    uint64_t snapshot_line=0;
    std::vector<int> snapshot_live;
    std::array<Affine::Vec,NQ> snapshot_rows{};
    int snapshot_coordinates=0;
    explicit Program(std::ostream *out,bool use) : output(out),use_affine(use) {
        where.fill(-1);home.fill(-1);
        const char* requested=std::getenv("VQCC_SNAPSHOT_LINE");
        if(requested)snapshot_line=std::stoull(requested);
    }
    static int id(SV s, char kind, int limit) {
        if(s.size()<2 || s[0]!=kind) throw std::runtime_error("wrong identifier");
        int v=0;
        for(size_t i=1;i<s.size();++i) {
            if(s[i]<'0'||s[i]>'9') throw std::runtime_error("malformed identifier");
            v=10*v+s[i]-'0';
            if(v>=limit) throw std::runtime_error("identifier out of bounds");
        }
        return v;
    }
    int alloc(int q, const std::string& line) {
        if(where[q]>=0) return where[q];
        int p;
        if(free.empty()) { p=nq++; owner.push_back(-1); }
        else { p=*free.begin(); free.erase(free.begin()); }
        where[q]=p; owner[p]=q; ++live;
        if(live>peak) {peak=live; peak_line=lines; peak_instruction=line;peak_entries.clear();}
        if(live==peak)peak_entries.push_back({lines,line});
        return p;
    }
    void release(int q) {
        int p=where[q];
        if(p<0) return;
        where[q]=-1;owner[p]=-1;free.insert(p);--live;++resets;
    }
    void emit(const std::string& line) { if(output) *output<<line<<'\n'; }
    void line(const std::string& source) {
        ++lines;
        if(lines==snapshot_line) {
            for(int q=0;q<NQ;++q)if(where[q]>=0)snapshot_live.push_back(q);
            if(use_affine){snapshot_rows=affine.rows;snapshot_coordinates=affine.next;}
        }
        std::vector<std::string> t;
        std::istringstream ss(source);
        std::string word;
        while(ss>>word) t.push_back(word);
        if(t.empty()) {emit(source);return;}
        const std::string& op=t[0];
        if(op=="REGISTER"||op=="INFO_TAG") {emit(source);return;}
        if(op=="APPEND_TO_REGISTER") {
            if(t.size()!=3) throw std::runtime_error("bad register append");
            if(t[1][0]=='q') {
                int q=id(t[1],'q',NQ);
                if(!registered[q]) {
                    if(quantum_ops) throw std::runtime_error("late quantum registration");
                    registered[q]=true;home[q]=alloc(q,source);++register_count;affine.unknown(q);
                }
                emit(op+" q"+std::to_string(home[q])+" "+t[2]);
            } else if(t[1][0]=='b') { bit[id(t[1],'b',NB)]=UNKNOWN; emit(source); }
            else throw std::runtime_error("bad register member");
            return;
        }
        ++counts[op];
        bool conditioned=t.size()>=3&&t[t.size()-2]=="if";
        Value g=guards.back();
        if(conditioned) g=land(g,bit[id(t.back(),'b',NB)]);
        size_t n=t.size()-(conditioned?2:0);
        if(op=="PUSH_CONDITION") {
            if(!conditioned||n!=1) throw std::runtime_error("bad PUSH_CONDITION");
            guards.push_back(g);emit(source);return;
        }
        if(op=="POP_CONDITION") {
            if(conditioned||n!=1||guards.size()==1) throw std::runtime_error("bad POP_CONDITION");
            guards.pop_back();emit(source);return;
        }
        if(op=="BIT_STORE0"||op=="BIT_STORE1"||op=="BIT_INVERT") {
            if(n!=2) throw std::runtime_error("bad bit operation");
            int b=id(t[1],'b',NB); Value v=op=="BIT_STORE0"?ZERO:op=="BIT_STORE1"?ONE:inv(bit[b]);
            if(g==ONE) bit[b]=v;else if(g==UNKNOWN) bit[b]=join(bit[b],v);
            emit(source);return;
        }
        if(op=="NEG") {emit(source);return;}
        std::vector<int> q;
        for(size_t j=1;j<n;++j) if(t[j][0]=='q') q.push_back(id(t[j],'q',NQ));
        if(op=="DEBUG_PRINT") throw std::runtime_error("DEBUG_PRINT requires explicit semantic handling");
        if(q.empty()) throw std::runtime_error("unknown instruction "+op);
        ++quantum_ops;
        if(g==ZERO) {++removed[op+"_false"];return;}
        auto zero=[&](int i){return where[q.at(i)]<0;};
        if(op=="R") {
            if(n!=2) throw std::runtime_error("bad R");
            // A reset of an already-zero logical wire is the identity.
            if(zero(0)) {++removed[op+"_zero"];return;}
        } else if(op=="CX"||op=="CCX") {
            if(n!=(op=="CX"?3:4)) throw std::runtime_error("bad controlled X");
            if(zero(0)||(op=="CCX"&&zero(1))) {++removed[op+"_zero"];++omitted_zero_controls;return;}
        } else if(op=="Z"||op=="CZ"||op=="CCZ"||op=="Z_POW") {
            bool any=false;for(int a:q) any|=where[a]<0;
            if(any) {++removed[op+"_zero"];return;}
        } else if(op=="SWAP") {
            if(n!=3) throw std::runtime_error("bad SWAP");
            if(zero(0)&&zero(1)) {++removed[op+"_zero"];return;}
            if(g==ONE) {
                std::swap(where[q[0]],where[q[1]]);
                if(use_affine)std::swap(affine.rows[q[0]],affine.rows[q[1]]);
                for(int a:q) if(where[a]>=0) owner[where[a]]=a;
                ++transfers;++removed["SWAP_renamed"];return;
            }
        } else if(op=="CSWAP") {
            if(n!=4) throw std::runtime_error("bad CSWAP");
            if(zero(0)||(zero(1)&&zero(2))) {++removed[op+"_zero"];return;}
        } else if(op=="HMR") {
            if(n!=3||q.size()!=1) throw std::runtime_error("bad HMR");
        } else if(op=="X") {
            if(n!=2) throw std::runtime_error("bad X");
        } else throw std::runtime_error("unknown quantum op "+op);
        for(int a:q) alloc(a,source);
        std::string rewritten=op;
        for(size_t j=1;j<t.size();++j) {
            rewritten+=' ';
            if(j<n&&t[j][0]=='q') rewritten+="q"+std::to_string(where[id(t[j],'q',NQ)]);
            else rewritten+=t[j];
        }
        emit(rewritten);
        if(use_affine) {
            auto &a=affine;
            if(op=="X") {if(g==ONE)a.rows[q[0]][0]^=1;else a.unknown_xor(q[0]);}
            else if(op=="CX") {if(g==ONE)Affine::add(a.rows[q[1]],a.rows[q[0]]);else a.unknown_xor(q[1]);}
            else if(op=="CCX") a.nonlinear_xor(q[0],q[1],q[2],g==ONE);
            else if(op=="SWAP") a.controlled_swap(q[0],q[1],q[0],false);
            else if(op=="CSWAP") a.controlled_swap(q[1],q[2],q[0],g==ONE);
            else if(op=="HMR"||op=="R") {if(g==ONE)a.rows[q[0]]={};else a.unknown(q[0]);}
            for(int i:q)if(Affine::zero(a.rows[i]))release(i);
        }
        if(op=="R"||op=="HMR") {
            if(g==ONE) release(q[0]);
            if(op=="HMR") {
                int b=id(t[2],'b',NB);
                if(g!=ZERO) bit[b]=UNKNOWN;
            }
        }
    }
    void finish() {
        if(guards.size()!=1) throw std::runtime_error("unclosed conditions");
        // Reserve distinct physical zeros for zero-valued outputs first;
        // otherwise a later output swap could reuse an already-fixed zero.
        for(int q=0;q<NQ;++q)if(registered[q]&&where[q]<0)alloc(q,"final zero output reservation");
        // Reinstall all declared output values at their original physical homes.
        for(int q=0;q<NQ;++q) if(registered[q]) {
            int target=home[q],source=where[q];
            if(source==target) continue;
            emit("SWAP q"+std::to_string(source)+" q"+std::to_string(target));
            int a=owner[source],b=owner[target];
            std::swap(owner[source],owner[target]);
            free.erase(source);free.erase(target);
            if(a>=0) where[a]=target;else free.insert(target);
            if(b>=0) where[b]=source;else free.insert(source);
        }
        for(int q=0;q<NQ;++q) if(registered[q]&&where[q]>=0&&where[q]!=home[q]) throw std::runtime_error("output permutation failed");
    }
    void report() const {
        std::cout<<"{\n\"physical_lines\":"<<lines<<",\n\"registered_qubits\":"<<register_count
          <<",\n\"packed_qubits\":"<<nq<<",\n\"peak_live\":"<<peak<<",\n\"peak_line\":"<<peak_line
          <<",\n\"peak_instruction\":\""<<peak_instruction<<"\",\n\"logical_resets\":"<<resets
          <<",\n\"unconditional_swaps_renamed\":"<<transfers<<",\n\"omitted_zero_controls\":"<<omitted_zero_controls
          <<",\n\"affine_enabled\":"<<(use_affine?"true":"false")<<",\n\"affine_rebases\":"<<affine.rebases
          <<",\n\"max_rebased_formal_rank_with_constant\":"<<affine.max_rebased_rank
          <<",\n\"removed\":{";
        bool first=true;for(auto [op,n]:removed){if(!first)std::cout<<',';first=false;std::cout<<'"'<<op<<"\":"<<n;}
        std::cout<<"},\n\"input_counts\":{";first=true;
        for(auto [op,n]:counts){if(!first)std::cout<<',';first=false;std::cout<<'"'<<op<<"\":"<<n;}
        std::cout<<"},\n\"peak_entries\":[";first=true;
        for(auto [line,text]:peak_entries){if(!first)std::cout<<',';first=false;std::cout<<"{\"line\":"<<line<<",\"instruction\":\""<<text<<"\"}";}
        std::cout<<"],\n\"snapshot_line\":"<<snapshot_line<<",\n\"snapshot_live\":[";first=true;
        for(int q:snapshot_live){if(!first)std::cout<<',';first=false;std::cout<<q;}
        std::cout<<"],\n\"snapshot_coordinates\":"<<snapshot_coordinates<<",\n\"snapshot_formal_supports\":[";
        if(snapshot_coordinates)for(int q=0;q<NQ;++q) {
            if(q)std::cout<<',';std::cout<<'[';first=true;
            for(int j=0;j<snapshot_coordinates;++j)if((snapshot_rows[q][j/64]>>(j%64))&1) {
                if(!first)std::cout<<',';first=false;std::cout<<j;
            }
            std::cout<<']';
        }
        std::cout<<"]\n}\n";
    }
};
int main(int argc,char**argv) {
    bool affine=argc>2&&std::string(argv[argc-1])=="--affine";
    if(affine)--argc;
    if(argc<2||argc>3) {std::cerr<<"usage: lifetime_pack INPUT.kmx [OUTPUT.kmx] [--affine]\n";return 2;}
    std::ifstream input(argv[1]);if(!input)throw std::runtime_error("cannot open input");
    std::ofstream output;if(argc==3){output.open(argv[2]);if(!output)throw std::runtime_error("cannot open output");}
    Program p(argc==3?&output:nullptr,affine);std::string line;
    try {
        while(std::getline(input,line))p.line(line);
        if(!input.eof())throw std::runtime_error("input read failed");
        p.finish();
        if(argc==3){output.flush();if(!output.good())throw std::runtime_error("output write failed");}
    }
    catch(const std::exception&e){std::cerr<<"line "<<p.lines<<": "<<e.what()<<'\n';return 1;}
    p.report();
}
