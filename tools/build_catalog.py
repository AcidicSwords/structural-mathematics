import pathlib,json,hashlib,re
root=pathlib.Path(__file__).resolve().parents[1];out=[];edges=[]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(id,title,path,lo,hi,status,deps=(),source_status=None):
 p=root/path;out.append({'id':id,'title':title,'file':path,'lines':[lo,hi],'sha256':digest(p),'status':status,'dependencies':list(deps),'source_status':source_status,'formal_status':'no general kernel proof established in this release'})
 for d in deps:edges.append((d,id,'proof_dependency'))
for family in ['implicit_asymptotic_geometry','relational_reconstruction','spectral_certificates']:
 p=root/'research'/family/'math/registry.json';j=json.loads(p.read_text());j=j['records'] if isinstance(j,dict) else j
 for r in j:
  f='research/'+family+'/'+r['source'];assert digest(root/f)==r['sha256']
  deps=[]
  for d in r.get('dependencies',[]):
   if isinstance(d,str):deps.append(d)
   elif isinstance(d,dict):
    k=d.get('id') or d.get('from') or d.get('target');
    if k:deps.append(k)
  put(r['id'],r['title'],f,*r['lines'],'historical source preserved; original status retained',deps,r)
# grouped theorem headings (Gemini): exact section ranges for each theorem number.
p='research/singular_structure_final_v3/THEORY.md';ls=(root/p).read_text().splitlines();h=[(i+1,l) for i,l in enumerate(ls) if l.startswith('## ') or l.startswith('### ')]
for j,(lo,line) in enumerate(h):
 if not re.match(r'### Theorems? \d',line):continue
 nums=re.findall(r'\d+',line.split('(')[0]);hi=(h[j+1][0] if j+1<len(h) else len(ls)+1)-1
 for num in nums:put('GS.'+num.zfill(2),line[4:],p,lo,hi,'Gemini claim, uncompiled and not blanket admitted')
# Section reader for audit and reconstructed / new
for p,pattern in [('research/singular_structure_audit/README.md',r'## (?:Finding|Extension) ([ABCWS]) — (.+)'),('research/reconstructed/AC_and_positive.md',r'## ((?:AC|PS)\.\d\d) — (.+)'),('math/THEORY.md',r'## ((?:RS|OR)\.\d\d) — (.+)'),('math/INTERFACES.md',r'## (FI\.\d\d) — (.+)'),('math/COMPRESSION.md',r'## (OC\.\d\d) — (.+)')]:
 ls=(root/p).read_text().splitlines();h=[(i+1,l) for i,l in enumerate(ls) if l.startswith('## ')]
 newdeps={'RS.01':[],'RS.02':['RS.01','RR.01','SC.01'],'RS.03':['RS.02','SC.01'],'RS.04':['RS.01','SC.01','SC.02'],'RS.05':['RS.04','SC.02'],'RS.06':['RS.03','RS.05'],'OR.01':['SC.02','SC.03'],'OR.02':['OR.01'],'OR.03':['OR.01','OR.02','SC.01','SC.02','SC.03'], 'FI.01':['RS.01'], 'FI.02':['FI.01','SC.01','RR.01'], 'FI.03':['FI.01','FI.02','SC.01','SC.02'], 'FI.04':['FI.01','FI.02','FI.03','SC.01'], 'FI.05':['FI.02','SC.01'], 'FI.06':['FI.01','FI.02','FI.04','FI.05'], 'FI.07':['FI.03','SC.02'], 'FI.08':['FI.01','FI.03','FI.04','FI.05','FI.06','FI.07'], 'OC.01':['FI.05'], 'OC.02':['FI.05','OC.01'], 'OC.03':['FI.05','OC.02','RS.01'], 'OC.04':['OC.01'], 'OC.05':['FI.05','OC.01','OC.04'], 'OC.06':['OC.01'], 'OC.07':['OC.02','OC.03']}
 for j,(lo,line) in enumerate(h):
  m=re.fullmatch(pattern,line)
  if not m:continue
  id,title=m.groups();hi=(h[j+1][0] if j+1<len(h) else len(ls)+1)-1
  if p.startswith('research/singular'):id='AU.'+id;status='historical audit finding or written extension'
  elif p.startswith('research/reconstructed'):status='fresh reconstructed written bridge; original unavailable'
  else:status='new written theorem and scoped exact reference; Lean uncompiled'
  if id=='OC.06':status='written decidability reduction; not implemented; Lean uncompiled'
  if id=='OC.07':status='written all-prime theorem; finite rank-one checks; Lean uncompiled'
  put(id,title,p,lo,hi,status,newdeps.get(id,[]))
# cross-family connections explicitly distinguished from proof dependencies.
for a,b,t in [('AC.02','RR.01','extends'),('RR.05','SC.01','extends'),('RR.09','SC.01','extends'),('PS.01','GS.02','context'),('PS.03','IG.02','extends'),('GS.13','AU.A','counterexample'),('GS.03','AU.B','implementation_defect'),('GS.17','AU.C','alternative_factorization'),('GS.16','AU.W','extends'),('GS.11','AU.S','composition'),('SC.09','RS.05','sharp_successor'),('SC.03','OR.01','extends')]:edges.append((a,b,t))
ids={r['id'] for r in out};assert len(ids)==len(out);print('IDs',len(ids),sorted(ids));
# Retain historical dependency edges only if actual registry target exists; source_status always holds original.
for r in out:
 r['unresolved_external_dependencies']=[a for a in r['dependencies'] if a not in ids];r['dependencies']=[a for a in r['dependencies'] if a in ids]
edges=[e for e in edges if e[0] in ids and e[1] in ids]
(root/'docs/registry.json').write_text(json.dumps({'schema':1,'records':out},indent=2)+'\n');(root/'docs/dependencies.tsv').write_text('from\tto\trelation\n'+''.join('\t'.join(e)+'\n' for e in sorted(set(edges))))
