// Independent trial of possible exceptional factors of three Fermat numbers.
// Build with g++ -O3 -std=c++17. Uses unsigned 128-bit integer arithmetic.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using Wide = __uint128_t;

std::string decimal(Wide value) {
    if (!value) return "0";
    std::string out;
    while (value) {
        out += char('0' + value % 10);
        value /= 10;
    }
    std::reverse(out.begin(), out.end());
    return out;
}

struct Arithmetic {
    unsigned shift;
    U64 radix, mask, multiplier;
    Wide modulus;
    Arithmetic(unsigned bits, U64 k)
        : shift(bits), radix(U64{1} << bits), mask(radix - 1), multiplier(k),
          modulus(Wide(radix) * k + 1) {
        if (!k || k >= radix) throw std::invalid_argument("Modulus exceeds the two-digit radix");
    }
    // The low base-radix digit of the modulus is one. Adding u*modulus
    // with u the negative low digit therefore cancels the low digit exactly.
    Wide square(Wide x) const {
        U64 lo = U64(x) & mask, hi = U64(x >> shift);
        Wide low = Wide(lo) * lo;
        U64 u = -U64(low) & mask;
        Wide mid = ((low + u) >> shift) + 2 * Wide(lo) * hi + Wide(u) * multiplier;
        U64 v = -U64(mid) & mask;
        Wide high = ((mid + v) >> shift) + Wide(hi) * hi + Wide(v) * multiplier;
        return high >= modulus ? high - modulus : high;
    }
    Wide residue(unsigned level) const {
        Wide scale = (Wide(radix) * radix) % modulus;
        Wide x = (scale << 32) % modulus; // 2^(2^5) in Montgomery form
        for (unsigned j = 5; j < level; ++j) x = square(x);
        return x;
    }
    bool divides(unsigned level) const {
        return residue(level) == modulus - ((Wide(radix) * radix) % modulus);
    }
};

struct Strike { unsigned prime, first; };
unsigned modpow(unsigned a, unsigned e, unsigned p) {
    U64 x = a % p, result = 1;
    while (e) {
        if (e & 1) result = result*x % p;
        x = x*x % p;
        e >>= 1;
    }
    return result;
}
std::vector<Strike> strike_table(U64 radix, unsigned offset, unsigned limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<Strike> out;
    for (unsigned p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        for (U64 i = U64(p)*p; i <= limit; i += p) composite[i] = true;
        if (p <= 3) continue;
        U64 first = ((radix % p)*offset + 1) % p;
        U64 step = ((radix % p)*3) % p;
        out.push_back({p,unsigned((p-first)*modpow(unsigned(step),p-2,p)%p)});
    }
    return out;
}

// Independent double-and-add modular multiplication. Both inputs are reduced
// and each addition uses at most 70 bits for the moduli tested here.
Wide reference_product(Wide a, Wide b, Wide m) {
    Wide answer=0;
    while (b) {
        if (b&1) {
            answer+=a;
            if(answer>=m) answer-=m;
        }
        a+=a;
        if(a>=m) a-=m;
        b>>=1;
    }
    return answer;
}
void self_test() {
    std::mt19937_64 rng(1052);
    for (unsigned level : {33u,34u,35u}) {
        unsigned shift = level+2;
        U64 radix = U64{1} << shift;
        U64 maxk = U64(((Wide{1} << 69)-1) / radix);
        unsigned offset = shift%2 ? 2 : 1;
        auto strikes = strike_table(radix,offset,997);
        for (unsigned j=0; j<1600; ++j) {
            auto k = 1+rng()%maxk;
            Arithmetic test(shift,k);
            Wide m=test.modulus, x=2;
            for (unsigned i=0;i<level;++i) x=reference_product(x,x,m);
            Wide scaled=reference_product(x,Wide{1}<<(2*shift),m);
            if (test.residue(level)!=scaled || test.divides(level)!=(x==m-1))
                throw std::runtime_error("Independent modular arithmetic mismatch");
            U64 index = rng()%(1+((maxk-offset)/3));
            Wide q = Wide(radix)*(3*index+offset)+1;
            if (q%3!=2 || q>(Wide{1}<<69)) throw std::runtime_error("Bad progression");
            for (auto row : strikes)
                if ((index%row.prime==row.first)!=(q%row.prime==0))
                    throw std::runtime_error("Sieve strike mismatch");
        }
    }
    if (!Arithmetic(5,20).divides(5)) throw std::runtime_error("Missed divisor 641 of F5");
    if (!Arithmetic(16,37).divides(9)) throw std::runtime_error("Missed divisor 2424833 of F9");
    std::cout << "Independent arithmetic, sieve and positive-control checks passed.\n";
}
int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--test") { self_test(); return 0; }
    if (argc!=4) { std::cerr<<"Usage: trial LEVEL START END (exclusive, or full)\n"; return 2; }
    unsigned level=std::stoul(argv[1]);
    if (level<33 || level>35) throw std::invalid_argument("Expected level 33, 34 or 35");
    unsigned shift=level+2, offset=shift%2 ? 2 : 1;
    U64 radix=U64{1}<<shift, cap=U64(((Wide{1}<<69)-1)/radix);
    U64 count=1+(cap-offset)/3, first=std::stoull(argv[2]);
    U64 end=std::string(argv[3])=="full" ? count : std::stoull(argv[3]);
    if (end>count || first>end) throw std::invalid_argument("Invalid interval");
    auto table=strike_table(radix,offset,200003);
    constexpr U64 width=1<<18;
    std::vector<unsigned char> sieve(width);
    U64 tested=0,hits=0,checkpoint=first;
    auto start=std::chrono::steady_clock::now();
    for (U64 at=first;at<end;at+=width) {
        U64 len=std::min(width,end-at);
        std::fill(sieve.begin(),sieve.begin()+len,0);
        for(auto [p,r]:table) {
            unsigned skip=(r+p-at%p)%p;
            for(U64 j=skip;j<len;j+=p) sieve[j]=1;
        }
        for(U64 j=0;j<len;++j) if (!sieve[j]) {
            Arithmetic candidate(shift,3*(at+j)+offset);
            ++tested;
            if(candidate.divides(level)) {
                ++hits;
                std::cout<<"HIT "<<level<<' '<<(at+j)<<' '<<decimal(candidate.modulus)<<std::endl;
            }
        }
        if (at+len==end || at+len-checkpoint>=16*width) {
            auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cout<<"range "<<level<<' '<<first<<' '<<(at+len)<<" of "<<count
                     <<" tested "<<tested<<" hits "<<hits<<" seconds "<<elapsed<<std::endl;
            checkpoint=at+len;
        }
    }
    return hits ? 1 : 0;
}
