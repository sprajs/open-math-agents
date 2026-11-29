from pathlib import Path
h=Path(__file__).parent
for name,size,lower in [('Full',2207,794),('Full733',2115,1886)]:
 s=(h/(name+'.lean')).read_text()
 i=s.index('set_option maxHeartbeats 0 in',s.index('private def witnesses'))
 j=s.index('private theorem notTerm',i)
 decl=s[i:j]
 expr=decl.split('    decide (n % 4',1)[1].split(' = true := by',1)[0]
 refs='pair' if name=='Full' else 'triple'
 predicate=f'private def verified (n : ℕ) : Bool :=\n  let {refs} := witnesses[n-{lower}]!\n  decide (n % 4'+expr+'\n\n'
 predicate=predicate.replace('let n := i.val + '+str(lower)+'\n','')
 # expression already excludes n/triple let bindings via split
 for lo in range(0,size,32):
  cap=min(32,size-lo)
  predicate+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 10000 in\nprivate theorem c{lo} : ∀ i : Fin {cap}, verified (i.val+{lower+lo}) = true := by decide +kernel\n\n'
 predicate+=f'private theorem certificate : ∀ i : Fin {size}, verified (i.val+{lower}) = true := by\n  intro i\n'
 for lo in range(0,size,32):
  cap=min(32,size-lo)
  if lo+cap<size:
   predicate+=f'  by_cases h{lo} : i.val < {lo+cap}\n  · have cert := c{lo} ⟨i.val-{lo}, by omega⟩\n    change verified (i.val-{lo}+{lower+lo}) = true at cert\n    simpa only [show i.val-{lo}+{lower+lo}=i.val+{lower} by omega] using cert\n'
  else:
   predicate+=f'  have cert := c{lo} ⟨i.val-{lo}, by omega⟩\n  change verified (i.val-{lo}+{lower+lo}) = true at cert\n  simpa only [show i.val-{lo}+{lower+lo}=i.val+{lower} by omega] using cert\n\n'
 out=s[:i]+predicate+'set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\n'+s[j:]
 out=out.replace('  dsimp only at cert','  dsimp only [verified] at cert')
 (h/(name+'Chunked.lean')).write_text(out)
 (h/(name+'ChunkedNative.lean')).write_text(out.replace('decide +kernel','native_decide'))
