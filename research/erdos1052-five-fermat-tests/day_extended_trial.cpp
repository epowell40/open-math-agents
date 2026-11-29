// Exact single-digit Montgomery reduction for moduli between 2^64 and 2^69.
// A residue has one full 64-bit digit and a second digit at most 31.
#define main upper_trial_main
#include "day_upper_trial.cpp"
#undef main

constexpr Wide word=Wide{1}<<64;
struct ExtendedArithmetic {
    Wide modulus;
    U64 lo,hi,inverse;
    explicit ExtendedArithmetic(Wide q) : modulus(q),lo(U64(q)),hi(U64(q>>64)) {
        U64 m=lo-1;
        inverse=m-1-m*m;
        if(!hi || hi>31 || (m&((U64{1}<<22)-1))) throw std::invalid_argument("Unsupported modulus");
    }
    Wide square(Wide x) const {
        U64 a=U64(x),b=U64(x>>64);
        Wide product=Wide(a)*a;
        U64 u=U64(product)*inverse;
        Wide cancel=Wide(u)*lo;
        Wide result=(product>>64)+(cancel>>64)+(U64(product)!=0)
                   +Wide(2*b)*a+(Wide(b*b)<<64)+Wide(u)*hi;
        // result is exactly (x*x+u*q)/2^64, congruent to x*x/2^64
        // modulo q. Each subtraction below preserves the residue.
        while(result>=modulus)result-=modulus;
        return result;
    }
    Wide residue(unsigned level) const {
        Wide x=(word<<32)%modulus;
        for(unsigned j=5;j<level;++j)x=square(x);
        return x;
    }
};
int main(int argc,char**argv) {
    if(argc==2 && std::string(argv[1])=="--test") {
        std::mt19937_64 rng(105269);
        for(unsigned i=0;i<8000;++i) {
            unsigned level=i%2?20:24,shift=level+2;
            U64 k=(1+rng()%31)*(U64{1}<<(64-shift))+(rng()>>(shift));
            Wide q=(Wide(k)<<shift)+1;
            ExtendedArithmetic test(q);
            Wide x=2;
            for(unsigned j=0;j<level;++j)x=reference_product(x,x,q);
            if(test.residue(level)!=reference_product(x,word,q) || test.lo*test.inverse!=UINT64_MAX)
                throw std::runtime_error("Independent extended arithmetic mismatch");
        }
        std::cout<<"Passed 8000 independent extended-arithmetic residue checks.\n";
        return 0;
    }
    if(argc!=5){std::cerr<<"Usage: extended LEVEL BITS START END (exclusive or full)\n";return 2;}
    unsigned level=std::stoul(argv[1]),bits=std::stoul(argv[2]);
    if((level!=20 && level!=24)||bits<65 || bits>69) throw std::invalid_argument("Unsupported trial");
    unsigned shift=level+2;
    U64 radix=U64{1}<<shift,offset=shift%2?2:1;
    U64 cap=U64(((Wide{1}<<bits)-1)/radix);
    U64 count=1+(cap-offset)/3, first=std::stoull(argv[3]);
    U64 end=std::string(argv[4])=="full"?count:std::stoull(argv[4]);
    if(Wide(radix)*(3*first+offset)+1<word || first>end || end>count)
        throw std::invalid_argument("Invalid interval");
    auto table=strike_table(radix,unsigned(offset),200003);
    constexpr U64 width=1<<18;
    std::vector<unsigned char> sieve(width);
    auto start=std::chrono::steady_clock::now();
    U64 tested=0,pos=first,hits=0;
    for(U64 at=first;at<end;at+=width) {
        U64 len=std::min(width,end-at);
        std::fill(sieve.begin(),sieve.begin()+len,0);
        for(auto [p,r]:table){
            unsigned skip=(r+p-at%p)%p;
            for(U64 j=skip;j<len;j+=p)sieve[j]=1;
        }
        for(U64 j=0;j<len;++j)if(!sieve[j]){
            Wide q=Wide(radix)*(3*(at+j)+offset)+1;
            ExtendedArithmetic test(q);
            ++tested;
            if(test.residue(level)==q-word){
                ++hits;std::cout<<"HIT "<<level<<' '<<(at+j)<<' '<<decimal(q)<<std::endl;
            }
        }
        if(at+len==end || at+len-pos>=128*width){
            auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cout<<"range "<<level<<' '<<first<<' '<<at+len<<" of "<<count<<" capbits "<<bits
                     <<" tested "<<tested<<" hits "<<hits<<" seconds "<<sec<<std::endl;
            pos=at+len;
        }
    }
    return hits?1:0;
}
