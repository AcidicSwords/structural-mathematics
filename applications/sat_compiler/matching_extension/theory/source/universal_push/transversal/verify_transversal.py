"""Strict kernel replay for occurrence witnesses and padded source stalling."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
LEAN=ROOT/'machine/lean-4.36.0-linux/bin/lean'
sys.path.insert(0,str(ROOT/'package/horizon'))
import replay_complete as replay
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ENV=dict(os.environ,LEAN_PATH=':'.join(map(str,[HERE,ROOT/'universal_push/global',
 ROOT/'universal_push/conditional',ROOT/'universal_push/quotient',ROOT/'universal_push/compiler',
 ROOT/'universal_push/dual',ROOT/'preservation_push/build',ROOT/'relational_push/build',
 ROOT/'global_reframe/build',ROOT/'sudoku_push/build',ROOT/'history_push/verified_build',
 ROOT/'history_push/upstream',ROOT/'bounds_push/fullbuild',
 ROOT/'global_resolution/magnification/lib',ROOT/'global_push/receiver/deps'])))
def run(args,log,failure=False):
 p=subprocess.run([str(LEAN),'-j','1','-DwarningAsError=true']+args,cwd=HERE,env=ENV,text=True,capture_output=True)
 out=p.stdout+p.stderr;(HERE/log).write_text(out)
 if not failure:assert p.returncode==0 and 'warning:' not in out,out
 return p.returncode,out
modules=[];targets=[]
for name in ['OccurrenceTransversal','StalledSourceTranslation']:
 path=HERE/(name+'.lean');code=path.read_text()
 assert not re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\s',replay.lean_code_only(code),re.M)
 run(['-o',name+'.olean',path.name],name+'.log')
 names=replay.theorem_names(code);targets+=names
 modules.append({'name':name,'sha256':sha(path),'theorem_count':len(names),'theorems':names})
audit='import StalledSourceTranslation\nset_option format.width 1000\n'+''.join('#print axioms '+n+'\n' for n in targets)
(HERE/'TransversalAudit.lean').write_text(audit)
_,out=run(['TransversalAudit.lean'],'axioms.log')
out=re.sub(r'\[([^\]]*)\]',lambda m:'['+' '.join(m.group(1).split())+']',out)
deps={}
for line in out.splitlines():
 m=re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
 assert m,line
 name,axioms=m.groups();xs=axioms.split(', ') if axioms else []
 assert set(xs)<={'propext','Classical.choice','Quot.sound'},xs
 deps[name]=xs
assert set(deps)==set(targets)
controls={
 'reject_forward_witness_loss':'''example : formulaValue
  (OccurrenceTransversal.liftWitness ([[.pos 0]] : Formula (Fin 1)) (fun _ => true))
  (OccurrenceTransversal.target ([[.pos 0]] : Formula (Fin 1))) = false := by decide
''',
 'reject_conflict_erasure':'''example : formulaValue (fun _ => true)
  (OccurrenceTransversal.target ([[.pos 0],[.neg 0]] : Formula (Fin 1))) = true := by decide
''',
 'reject_all_true_atoms_decode':'''example : literalValue
  (OccurrenceTransversal.decodeWitness ([[.pos 0,.neg 0]] : Formula (Fin 1)) (fun _ => true))
  (.neg 0) = true := by decide
''',
 'reject_universal_conditional_acquisition':'''set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
example : Conditional.compile
  (StalledSourceTranslation.target ([[.pos 0]] : Formula (Fin 1))) ≠ none := by decide
''',
}
rejected=[]
for name,body in controls.items():
 p=HERE/(name+'.lean');p.write_text('import StalledSourceTranslation\nopen PvsNP.CNF UniversalPush PreservationPush.SourceHornClosure\n'+body)
 rc,out=run([p.name],name+'.log',failure=True)
 assert rc!=0 and 'proved that the proposition' in out and 'is false' in out,out
 assert not re.search(r'Unknown identifier|unknown namespace|failed to synthesize|unexpected token',out),out
 rejected.append({'name':name,'sha256':sha(p),'rejected':True})
receipt={'status':'PASS','modules':modules,'theorem_count':len(targets),'axioms':deps,
 'negative_controls':rejected,'lean_sha256':sha(LEAN),'runner_sha256':sha(Path(__file__)),
 'scope':'Explicit typed occurrence and degree-padding source construction with finite witness maps and SAT equivalence for every CNF. For nonempty sources without empty clauses the actual conditional compiler and saturation stall, all unit Horn probes are consistent singleton closures, and no clause is blocked. Numeric bit encoding, output-size inequalities, and complete machine clocks are not established by these two modules.'}
(HERE/'transversal_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:receipt[k] for k in ['status','theorem_count','scope']},indent=2))
