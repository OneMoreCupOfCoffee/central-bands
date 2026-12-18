"""Run a supplied Nanoda binary on the export, with no Lean or Mathlib.
python -B portable.py path/to/nanoda_bin [directory-containing-proof]
The altered proof is a negative control kept in a temporary folder.
"""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tempfile,shutil
home=Path(__file__).resolve().parent
src=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else home
exe=Path(sys.argv[1]).resolve()
def guard(cond,msg):
    if not cond: raise ValueError(msg)
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
data=src/'proof.ndjson'
expected=json.loads((src/'hashes.json').read_bytes())
for name in ('proof.ndjson','nanoda.json','readback.txt'):
    guard(sha(src/name)==expected[name],name)
cfg=json.loads((src/'nanoda.json').read_bytes())
guard(cfg['unpermitted_axiom_hard_error'] is True and
      set(cfg['permitted_axioms'])=={'Classical.choice','propext','Quot.sound'},'axiom policy')
with tempfile.TemporaryDirectory() as temp:
    d=Path(temp)
    cfg.update(export_file_path='proof.ndjson',pp_output_path='readback.txt')
    (d/'nanoda.json').write_text(json.dumps(cfg),encoding='utf8')
    (d/'readback.txt').touch()
    path=d/'proof.ndjson'
    shutil.copyfile(data,path)
    def run():
        env={k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SYSROOT','LAKE_HOME')}
        return subprocess.run([exe,'nanoda.json'],cwd=d,env=env,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
    good=run()
    print('Nanoda SHA256',sha(exe))
    print('Proof SHA256',sha(path))
    print('Original',good.returncode,good.stdout.strip()[:400],flush=True)
    guard(good.returncode==0 and re.fullmatch(r'Checked [1-9][0-9]+ declarations with no errors',good.stdout.strip()),
          'the original did not validate')
    def read(p): return p.read_text(encoding='utf8').replace('\r','').strip()
    guard(read(d/'readback.txt')==read(src/'readback.txt'),'statement readback mismatch')
    print('Matching declaration readback.',flush=True)
    with path.open('r+b') as f:
        f.seek(-2048,2)
        tail=f.read()
        r=tail.rstrip().splitlines()[-1]
        last=json.loads(r)
        guard('thm' in last and last['thm']['value']!=last['thm']['type'],'expected theorem at end')
        last['thm']['value']=last['thm']['type']
        f.seek(-len(tail)+tail.rfind(r),2)
        f.write(json.dumps(last,separators=(',',':')).encode()+b'\n')
        f.truncate()
    bad=run()
    print('Invalid control',bad.returncode,bad.stdout.strip()[:650])
    guard(bad.returncode!=0 and not 'with no errors' in bad.stdout,'invalid control was accepted')
    guard(sha(data)==expected['proof.ndjson'],'export changed')
    print('Original accepted, modified temporary copy rejected.')
