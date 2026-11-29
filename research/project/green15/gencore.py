from pathlib import Path
p=Path('core').read_text()
p=p[:p.index('private structure Rule')]+'''private def SoundTab (c : Nat → Bool) (tab : Nat → Nat → Nat) :=
  ∀ x y, c x = true → c y = true → Blue c (tab x y)
'''+Path('geo').read_text()+p[p.index('private def addBlue'):]
p=p.replace('(tab : Array Nat)','(tab : Nat → Nat → Nat)').replace('lookup tab ','tab ').replace('(table n)','(geometry n)').replace('(table_ok hs hw)','(geometry_ok hs hw)')
Path('FastCore.lean').write_text(p)
