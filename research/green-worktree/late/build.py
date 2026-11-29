from pathlib import Path
import re,math,subprocess
d=Path(__file__).resolve().parent
old=(Path(__file__).resolve().parents[2] / 'project' / 'astra-close-gap3')
N=185
s=(old/'Sound.lean').read_text()
s=s[:s.index('private lemma goalFromRoot')]
s=s.replace('R_Green14_W_3_14_R1_H1_R1_H4_R1','R_Green14_W_3_14_R1_H1_R1_H3_R1').replace('GapThreeCenter','LateFirstRed')
s=re.sub(r'\b186\b','185',s)
s=s[:s.index('private def Bit')]+s[s.index('private def slots'):]
s=s[:s.index('private lemma ofCase')]
s=re.sub(r'/-!.*?-/', '''/-!
# First red after a long blue interval

A finite search on the 185 sites excludes every coloring with the stated
anchor and gap. Each available fourteen-term progression must contain a red
site. Selecting one excludes the third site of every red arithmetic triple
it would complete. Lean checks each remaining search subtree by reduction.

The bit-mask verifier follows @sprajs's gap-three certificate and
@anmolspace's progression masks (PRs #5642 and #9049). The underlying
van der Waerden number is due to Ahmed, Kullmann and Snevily.
-/''',s,flags=re.S)
rows=[(i-1)*N+e for i in range(1,15) for e in range(13*i,N)]
exec((old/'build.py').read_text().split('def sub(name,val):')[1].split("r=2**91")[0].join(['def sub(name,val):','']))
# Generic soundness from painted facts, independent of the search strategy.
s+='''private theorem fromCase (rs bs : List Nat) (h : Closed (initialCase rs bs))
    {c : Nat → Bool} (hr : ∀ x ∈ rs, Red c x) (hb : ∀ x ∈ bs, ¬Red c x) : Goal 185 c := by
  by_contra hn
  exact h c hn (clearFits bs _ (paintFits hn rs _ (initialFits c) hr) hb)

'''
(d/'base.lean').write_text(s)
z=(d/'s185.cpp').read_text().replace('dfs(r,a,0);printf','dfs(r,a,0);if(fail)return 1;FILE*f=fopen(argv[5],"wb");fwrite(tree.data(),sizeof(Rec),tree.size(),f);fclose(f);printf')
(d/'gen.cpp').write_text(z)
subprocess.run(['g++','-O3','-march=native',d/'gen.cpp','-o',d/'gen'],check=True)
z=(old/'sym.cpp').read_text().split('long long symc=0')[0].replace('186','185')
(d/'portfolio.cpp').write_text(z)
subprocess.run(['g++','-O3','-march=native','-shared','-fPIC',d/'portfolio.cpp','-o',d/'sym.so'],check=True)
