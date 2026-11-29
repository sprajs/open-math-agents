from pathlib import Path
cases = [('h1', 158, [76], list(range(77, 83))), ('h2', 159, [1, 78], list(range(79, 83)))]
for key,n,red,blue in cases:
    clauses = [[s*(a+1+d*i) for i in range(k)] for s,k in [(-1,3),(1,13)]
               for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
    clauses.extend([p] for p in red)
    clauses.extend([-p] for p in blue)
    with (Path(__file__).parent/f'{key}.cnf').open('w') as f:
        print(f'p cnf {n} {len(clauses)}', file=f)
        for clause in clauses:
            print(*clause,0,file=f)
