from fractions import Fraction as F
def states(sp,n):
    p=q=1;s=F(0)
    for i in range(1,n+1):
        if i in sp:p*=i;s+=F(1,p)
        else:q*=i;s+=F(1,q)
    return p,q,s
def greedy(sp,start,end,target):
    p,q,s=states(sp,start)
    R=(target-s)*p*q
    den=R.denominator; R=R.numerator
    digits=[]
    lock=None
    deep=0
    for t in range(start+1,end+1):
        if lock is None and p>=t*q:lock=t
        # Compare tR - q*den with t*p*den*H_t using exact enclosures.
        h=t*R-q*den
        if h>=p*den: take=True
        elif h*(t+1)<=t*p*den: take=False
        else:
            deep+=1
            u,v=0,1
            for j in range(t+1,t+100000):
                u=u*j+1;v*=j
                if h*v<=t*p*den*u: take=False;break
                if h*v*j>=t*p*den*(j*u+1):take=True;break
            else: raise ArithmeticError
        if take:
            R=h;p*=t;digits.append(t)
        else:
            R=t*R-p*den;q*=t
        if lock is not None:assert take
    return digits,lock,deep
if __name__=='__main__':
    paths=[(4,6,15,23,29,61,976,1877,1971),(4,5,49,106,154,195),(3,29,36,42,183,773),(2,8,67,91,264),(2,3,7,1171,1362),(2,3,5,22,51,104,1442,1952)]
    for path in paths:
        sp=tuple(i for i in path if i<=64)
        ds,lock,deep=greedy(sp,64,2000,F(2))
        assert tuple(ds)==tuple(i for i in path if i>64) and lock is None
        print(sp,'greedy agrees through',2000,'extra enclosures',deep)
    sp=(3,29,36,42,183)
    p,q,s=states(sp,772)
    c=s+F(1,773*p)
    ds,lock,deep=greedy(sp,772,2000,c)
    assert ds==list(range(774,2001)) and lock
    print('gap control, last dense digit 773, permanent takeover certified before digit',lock,'extra enclosures',deep)
