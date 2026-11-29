import math,sys
rows=[l.split() for l in open(sys.argv[1]) if l.strip()]
br={}
for r in rows: br.setdefault(tuple(r[:3]),[]).append((int(r[3]),float(r[4]),float(r[5])))
allth=[]
for k,v in br.items():
    th=[x[1] for x in v]; allth+=th
    n=len(th); s=sorted(th)
    ks=max(max(abs((i+1)/n-s[i]),abs(i/n-s[i])) for i in range(n))
    m=sum(th)/n; var=sum((x-m)**2 for x in th)/n
    ac=sum((th[i]-m)*(th[i+1]-m) for i in range(n-1))/(n-1)/var
    close=sorted((x[2],x[0]) for x in v)[:3]
    # growth: digits-length slope
    print(k,'n',n,'mean %.3f var %.4f (unif .0833) KS*sqrt(n) %.2f lag1 %.3f'%(m,var,ks*math.sqrt(n),ac),'closest (1-theta)*t, len(t):',[(round(c,2),L) for c,L in close])
n=len(allth); s=sorted(allth)
ks=max(max(abs((i+1)/n-s[i]),abs(i/n-s[i])) for i in range(n))
print('pooled n',n,'KS*sqrt(n) %.2f (5%% crit 1.36)'%(ks*math.sqrt(n)))
h=[0]*10
for x in allth: h[min(9,int(x*10))]+=1
print('histogram deciles',h)
