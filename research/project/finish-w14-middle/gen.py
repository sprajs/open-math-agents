from pathlib import Path
p=Path(__file__).parent
src=Path('.oma/astra-close-gap3/gencert.cpp').read_text()
lib=Path('.oma/astra-close-gap3/sym.cpp').read_text().split('long long symc=0')[0]
for n,l in [(180,86),(181,87)]:
 d=p/f'n{n}'
 s=src.replace('186',str(n)).replace('185',str(n-1)).replace('q<93',f'q<{n//2}')
 s=s.replace('r.set(91);r.set(94);add(a,r,91);add(a,r,94);a.drop(92);a.drop(93);',f'r.set({l});r.set(93);add(a,r,{l});add(a,r,93);for(int i={l+1};i<93;i++)a.drop(i);')
 (d/'gencert.cpp').write_text(s)
 (d/'sym.cpp').write_text(lib.replace('186',str(n)))
