from pathlib import Path
import json,time
d=Path(__file__).resolve().parent
for c,n in [(1,'c1.verdict.json'),(2,'c2.serial.verdict.json'),(3,'c3.serial.verdict.json'),(4,'c4.serial.verdict.json')]:
 p=d/n
 if p.is_file() and p.stat().st_size:
  v=json.loads(p.read_text());print(c,v['verdict'],v['reason'])
 else:print(c,'in progress')
