from pathlib import Path
import re
d=Path(__file__).resolve().parent
f=next((d/'proofs').glob('*.lean'));s=f.read_text()
s=s.replace('private theorem g','set_option maxRecDepth 8000 in\nprivate theorem g')
f.write_text(s)
# Full exact preflight uses the compiler to resolve each independent finite check.
ns=s.replace('by decide +kernel','by native_decide')
(d/'WholeNative.lean').write_text(ns)
