from pathlib import Path
p=Path(__file__).parent
s=(p/'auto.py').read_text().replace("r=1<<78;a=(1<<158)-1-sum(1<<p for p in (76,77,79,80,81))", "r=1<<75;a=(1<<158)-1-sum(1<<p for p in (76,77,78,79,80,81))")
(p/'auto.py').write_text(s)
s=(p/'select2.py').read_text().replace('ThreadPoolExecutor(4)','ThreadPoolExecutor(6)')
(p/'select2.py').write_text(s)
