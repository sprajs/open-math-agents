# fable1 adviser notes (round 2)
- orbit.py D: exhaustive DFS to depth D (12 survivors at every n in 7..30000), then forced digits with
  enclosure; writes orbit_D.txt rows: branch, len(t), theta = t - Q/R, (1-theta)*t.  stall <=> theta > 1-1/(t+1).
- stats.py orbit_30000.txt: theta is uniform on (0,1) (pooled n=4409, KS*sqrt(n)=0.60), lag-1 autocorr ~0 -> generic orbit.
- sweep.py 80: for 360 random targets c in [1.72,2.0594], survivor count is constant from n=10 to n=80 and <=18;
  no branching anywhere -> reachable set has no interval.
- identity.py: F(D) = e-1 - sum_j pi_{j-1}(1/s_j! - (s_j-1) T(s_j));  1-D recursion
  X_{k+1} = s_{k+1}(X_k - pi_k^2 E(s_k,s_{k+1})) - 1.
