from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root/'src'))
from verify_smt import run_smt
files=sorted((root/'formal').glob('*.smt2'))
for p in files:
    result=run_smt(p.read_text())
    if result!='unsat':raise RuntimeError(f'{p.name}: {result}')
    print(p.name,result)
print('PASS',len(files),'SMT counterexample queries')
