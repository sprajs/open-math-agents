# Any arithmetic structure in R?  (a pure rational Engel expansion terminates when R | Q)
import math,sys
sys.set_int_max_str_digits(0)
P,Q,R=3,13440,477
for t in range(9,1200):
    if t*R>=P+Q:
        P,R=t*P,t*R-Q
        g=math.gcd(R,Q); h=math.gcd(R,P)
        print('after sparse',t,'gcd(R,Q) has',len(str(g)),'digits; R has',len(str(R)),'digits; gcd(R,P)=',h,'; R/gcd(R,Q) digits',len(str(R//g)))
    else:
        R,Q=t*R-P,t*Q
