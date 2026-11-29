from pathlib import Path
import re

p = Path(__file__).resolve().parent
src = (p / 'proofs/Green14.W_3_14.R1.H3.R1.H4.lean').read_text()
old = re.compile(r'set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def g(\d+) : Gate :=\n  gateOfSlice (\d+) (\d+) (0x[0-9a-f]+) (0x[0-9a-f]+) (#\[[^\]]+\]) (\d+) \(by decide \+kernel\)\n')
slices = list(old.finditer(src))
assert len(slices) == 303
helpers = '''private structure Slice where
  start : Nat
  stop : Nat
  may : Nat
  red : Nat
  bytes : Array Nat
  len : Nat

private def sliceCheck (s : Slice) : Prop :=
  withSlice s.bytes s.len (fromBoard s.may s.red) 185 0 ≠ 0

private def gateOfCheckedSlice (s : Slice) (h : sliceCheck s) : Gate :=
  gateOfSlice s.start s.stop s.may s.red s.bytes s.len h

set_option maxHeartbeats 0
set_option maxRecDepth 12000

'''
def declarations(m):
    i, *data = m.groups()
    return (f'private def d{i} : Slice := ⟨{", ".join(data)}⟩\n'
            f'private theorem v{i} : sliceCheck d{i} := by decide +kernel\n'
            f'private def g{i} : Gate := gateOfCheckedSlice d{i} v{i}\n')
start, stop = slices[0].start(), slices[-1].end()
prefix = src[:start]
full = prefix + helpers + '\n'.join(map(declarations,slices)) + src[stop:]
(p/'SplitGates.lean').write_text(full)
test = prefix + helpers + '\n'.join(map(declarations,slices[::13])) + 'end OMA.W314H4\n'
(p/'SplitSample.lean').write_text(test)
(p/'DonorSample.lean').write_text(prefix + '\n'.join(m.group(0) for m in slices[::13])+'end OMA.W314H4\n')
print(len(full.encode()), len(slices[::13]))
