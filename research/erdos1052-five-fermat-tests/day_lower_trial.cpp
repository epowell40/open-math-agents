// Trial the two lower Fermat levels through an explicitly stated cutoff.
// Uses the same progression and sieve as the three high levels, with
// single-digit Montgomery arithmetic for moduli below 2^64.
#define main upper_trial_main
#include "day_upper_trial.cpp"
#undef main

struct LowerArithmetic {
    U64 q, negative_inverse, scale;
    explicit LowerArithmetic(U64 m) : q(m) {
        U64 t=q-1;
        // t has at least 22 trailing zeroes, so t^3=0 modulo 2^64.
        negative_inverse=t-1-t*t;
        scale=U64((Wide{1}<<64)%q);
    }
    U64 square(U64 x) const {
        Wide prod=Wide(x)*x;
        U64 u=U64(prod)*negative_inverse;
        Wide correction=Wide(u)*q;
        Wide reduced=(prod>>64)+(correction>>64)+(U64(prod)!=0);
        return U64(reduced>=q ? reduced-q : reduced);
    }
    U64 residue(unsigned t) const {
        U64 x=U64((Wide(scale)<<32)%q);
        for(unsigned j=5;j<t;++j) x=square(x);
        return x;
    }
};
int main(int argc,char** argv) {
    if(argc==2 && std::string(argv[1])=="--test") {
        std::mt19937_64 rng(105224);
        for(unsigned level:{20u,24u}) for(unsigned i=0;i<4096;++i) {
            U64 step=U64{1}<<(level+2), k=1+rng()%(UINT64_MAX/step);
            U64 q=step*k+1;
            LowerArithmetic test(q);
            Wide x=2;
            for(unsigned j=0;j<level;++j) x=x*x%q;
            if(U64((x<<64)%q)!=test.residue(level) || q*test.negative_inverse!=UINT64_MAX)
                throw std::runtime_error("64-bit modular arithmetic cross-check failed");
        }
        std::cout<<"Passed 8192 cross-checks against direct unsigned 128-bit division.\n";
        return 0;
    }
    if(argc!=5) { std::cerr<<"Usage: lower LEVEL CUTOFF_BITS START END (exclusive, or full)\n";return 2; }
    unsigned level=std::stoul(argv[1]), bits=std::stoul(argv[2]), shift=level+2;
    if((level!=20 && level!=24)||bits>64 || bits<=shift) throw std::invalid_argument("Unsupported range");
    U64 radix=U64{1}<<shift, offset=shift%2?2:1;
    U64 maxk=U64(((Wide{1}<<bits)-1)/radix);
    U64 count=1+(maxk-offset)/3, first=std::stoull(argv[3]);
    U64 end=std::string(argv[4])=="full"?count:std::stoull(argv[4]);
    if(first>end || end>count) throw std::invalid_argument("Invalid endpoints");
    auto table=strike_table(radix,unsigned(offset),200003);
    constexpr U64 width=1<<18;
    std::vector<unsigned char> sieve(width);
    auto start=std::chrono::steady_clock::now();
    U64 checked=0,pos=first,hits=0;
    for(U64 at=first;at<end;at+=width) {
        U64 len=std::min(width,end-at);
        std::fill(sieve.begin(),sieve.begin()+len,0);
        for(auto [p,r]:table) {
            unsigned skip=(r+p-at%p)%p;
            for(U64 j=skip;j<len;j+=p) sieve[j]=1;
        }
        for(U64 j=0;j<len;++j) if(!sieve[j]) {
            U64 q=radix*(3*(at+j)+offset)+1;
            LowerArithmetic test(q);
            ++checked;
            if(test.residue(level)==q-test.scale) {
                ++hits;
                std::cout<<"HIT "<<level<<' '<<(at+j)<<' '<<q<<std::endl;
            }
        }
        if(at+len==end || at+len-pos>=512*width) {
            auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cout<<"range "<<level<<' '<<first<<' '<<at+len<<" of "<<count<<" capbits "<<bits
                     <<" tested "<<checked<<" hits "<<hits<<" seconds "<<sec<<std::endl;
            pos=at+len;
        }
    }
    return hits?1:0;
}
