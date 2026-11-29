# fable2 adviser notes (round 3 input)
- trace.py N : exact recurrence from (3,13440,477); at each sparse digit prints theta = t-(P+Q)/R (stall iff theta >~ 1-1/t),
  log10(tQ/P), whether t+1 is sparse; checks the sharp criterion SAT(n) <=> R_n >= Q_n*sum_{j=n+1}^L n!/j! + P_n/L
  (absorbing; ~ R_n/Q_n >= H_n) against the lagging symptom P_n >= nQ_n.
- family.py N : same (P,Q)=(3,13440), all integer R in 1..1679: 190/1679 = 11.3% saturate; last dense digit up to 117
  (log10(Q/P) ~ 190 at that moment); P>=nQ only shows ~1.7x later (114 -> 198).  R=480 dies at 28, 476 has 39,40 consecutive and lives.
- gcdtest.py : no arithmetic structure in R (gcd(R,Q) small).
- verdict: P_n<nQ_n forall n  <=>  no sparse digit t_k has theta_k > 1-1/t_k-O(1/t_k^2)  == round-1 chaotic orbit question. No size argument.
