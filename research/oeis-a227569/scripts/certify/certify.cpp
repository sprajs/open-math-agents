#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <algorithm>
#include <stdexcept>
using Z=mpz_class;
struct State {
    Z p=1,q=1,r=1;
    std::vector<unsigned long> a,b;
    void take(unsigned long n, bool first) {
        r = n*r - (first ? q : p);
        (first ? p : q) *= n;
        (first ? a : b).push_back(n);
    }
};
struct Block { Z mul,sub; };
Block dense(unsigned long l, unsigned long h) {
    if(l>h) return {1,0};
    if(h-l<32) {
        Block v{1,0};
        for(auto i=l;i<=h;++i) {v.mul*=i; v.sub=v.sub*i+1;}
        return v;
    }
    auto m=l+(h-l)/2;
    auto a=dense(l,m),b=dense(m+1,h);
    return {a.mul*b.mul,a.sub*b.mul+b.sub};
}
void append_dense(State& s, unsigned long l,unsigned long h){
    auto b=dense(l,h); s.r=s.r*b.mul-s.p*b.sub; s.q*=b.mul;
}
// x = p times the remaining contribution required from the sparse side.
// All future dense digits exceed D, so (r-p)/q < x < r/q.
// For a strictly increasing infinite sequence starting t >= 2,
// 1/t < F < 1/(t-1). Every valid completion thus gives the same next digit
// if the whole enclosure is strictly inside one such cell.
std::vector<Z> extend(const State& s,unsigned long D,unsigned long digit_limit){
    Z u=s.r,e=s.p,last=D;
    std::vector<Z> out;
    while(u>e && out.size()<digit_limit){
        Z t=s.q/u+1;
        if(t*(u-e)<=s.q || (t-1)*u>=s.q) break;
        if(t<=last) throw std::runtime_error("certified obstruction: repeated or decreasing digit");
        out.push_back(t); last=t; u=u*t-s.q; e*=t;
    }
    return out;
}
int main(int argc,char**argv){
    const unsigned long D=64, final=argc>1?std::stoul(argv[1]):100000;
    std::vector<State> v(1);
    for(unsigned long n=2;n<=D;++n){
        std::vector<State> next;
        for(const auto& s:v) for(bool f:{true,false}){
            if(n==2 && !f) continue;
            State c=s; c.take(n,f);
            unsigned long m=n+1;
            if(c.r*m*(m+1)<(m+2)*std::min(c.p,c.q)) continue;
            if(c.r*m*m>(m+1)*(c.p+c.q)) continue;
            next.push_back(std::move(c));
        }
        v=std::move(next);
    }
    std::cout<<"canonical prefixes: "<<v.size()<<" at "<<D<<std::endl;
    for(auto& s:v){
        if(s.p>s.q){std::swap(s.p,s.q);std::swap(s.a,s.b);}
        std::cout<<"seed";for(auto n:s.a)std::cout<<" "<<n;
        unsigned long cut=D;
        while(cut<final){
            auto ds=extend(s,cut,100000);
            if(ds.empty() || ds.back()<=cut+1) throw std::runtime_error("no upgrade");
            Z m=ds.back()-1;
            auto end= m<final?m.get_ui():final;
            for(const auto &t:ds){
                if(t>end) break;
                auto n=t.get_ui();append_dense(s,cut+1,n-1);s.take(n,true);cut=n;
            }
            append_dense(s,cut+1,end);cut=end;
        }
        auto more=extend(s,cut,100000);
        std::cout<<" | cutoff "<<cut<<", prefix digits "<<s.a.size()<<", further forced "<<more.size();
        if(!more.empty()){
            auto last=more.back().get_str();
            std::cout<<", last "<<last.substr(0,16)<<"... ("<<last.size()<<" digits)";
        }
        // Releasing the last forced digit yields two honest infinite completions
        // on opposite sides by perturbing that digit. Check previous+1 < t.
        if(more.size()>=2 && more.back()-more[more.size()-2]>1){
            // For t-1, the first term alone beats the upper endpoint. For t+1,
            // use a much larger following digit to make the tail arbitrarily small.
            std::cout<<", adjacent bracketing prefixes available";
        }
        std::cout<<std::endl;
    }
}
