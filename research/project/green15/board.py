from pathlib import Path
def clauses(n):
    for color, k in [(-1,3),(1,15)]:
        for d in range(1,(n-1)//(k-1)+1):
            for a in range(n-(k-1)*d):
                inds=[a+t*d for t in range(k)]
                yield tuple(sorted({color*(1+min(i,n-1-i)) for i in inds}))
for n in (201,206):
    all_clauses=sorted(set(clauses(n)), key=lambda c: (len(c),c))
    with Path(f'{n}.cnf').open('w') as f:
        print('p cnf', (n+1)//2, len(all_clauses),file=f)
        for c in all_clauses: print(*c,0,file=f)
