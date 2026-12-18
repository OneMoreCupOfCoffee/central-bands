"""Prove the stand-alone question and check the proof via Lean4Lean and Nanoda.
Use a fresh output directory. See Review.md for tool revisions and setup."""
from pathlib import Path
import hashlib,json,os,re,sys,subprocess,shutil,importlib.util
from concurrent.futures import ThreadPoolExecutor
here=Path(__file__).resolve().parent
base=here.parent
tools=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True)
ext='.exe' if os.name=='nt' else ''
lean=Path(os.environ.get('CUBE_LEAN',tools/'lean-4.34.0-windows'/'bin'/('lean'+ext)))
math=Path(os.environ.get('CUBE_MATHLIB',tools/'mathlib'))
exporter=tools/'exporter'/'.lake/build/bin'/('lean4export'+ext)
driver=tools/'lean4lean'/'.lake/build/bin'/('sealcheck'+ext)
nanoda=tools/'nanoda/target/release'/('nanoda_bin'+ext)
def sha(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def require(ok,label):
    if not ok: raise ValueError(label)
def dump(p,data):
    (out/p).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
revisions={'nanoda':'7aa17cf6d5aca6a298db935f5a317076db2d1e25',
    'exporter':'076e8e57707e813375e8f9da8bf989799ace9680',
    'lean4lean':'0048ed71e784ecb5344de3c056cc415e8564f016',
    'mathlib':'5ed2965256430c3649e86755f9576b54eca72435'}
for name,rev in revisions.items():
    def git(*xs):
        return subprocess.check_output(['git',*xs],cwd=math if name=='mathlib' else tools/name,encoding='utf8').strip()
    require(git('rev-parse','HEAD')==rev and not git('status','--porcelain','--untracked-files=no'),name)
require(sha(here/'Driver.lean')==sha(tools/'lean4lean/Driver.lean'),'custom driver')
raw={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
raw['PATH']=str(lean.parent)+os.pathsep+raw['PATH']
raw['LEAN_NUM_THREADS']='4'
lib=[math/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir()))]
def env(*roots):
    return dict(raw,LEAN_PATH=os.pathsep.join(map(str,[*roots,*lib])))
def checked(cmd,path,environment,log):
    with (out/log).open('wb') as f:
        v=subprocess.run(cmd,cwd=path,env=environment,stdout=f,stderr=subprocess.STDOUT)
    val=(out/log).read_text(encoding='utf8')
    print(log,v.returncode,val[:850],flush=True)
    v.check_returncode()
    return val.strip()
q=out/'target'
q.mkdir()
def compile_one(name,folder,environment):
    shutil.copyfile(here/(name+'.lean'),folder/(name+'.lean'))
    return checked([lean,'-j3','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                   folder,environment,name+'.log')
compile_one('Question',q,env(q))
if len(sys.argv)>3:
    obj=Path(sys.argv[3]).resolve()
else:
    obj=out/'objects'
    obj.mkdir()
    spec=importlib.util.spec_from_file_location("bandchecker",base/'check.py')
    ck=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ck)
    ck.lean=lean
    ck.math=math
    ck.build([Path(p).stem for p in json.loads((base/'checked.json').read_bytes())['files']],
             obj,True,record=obj/'initial.json')
receipt=json.loads((obj/'initial.json').read_bytes())
require(all(sha(base/name)==info['sha256'] for name,info in receipt['files'].items()),'source mismatch')
def objects():return {p.stem:sha(p) for p in obj.glob('*.olean')}
before=objects()
require(set(before)=={p.stem for p in base.glob('*.lean')}=={Path(p).stem for p in receipt['files']},'module set')
dump('tools.json',dict(revisions=revisions,modules=before,inputs={f:sha(base/f) for f in receipt['files']},
    source={p.name:sha(p) for p in [here/'Question.lean',here/'Seal.lean',here/'Driver.lean',Path(__file__)]},
    executables={p.name:sha(p) for p in [lean,driver,nanoda,exporter]}))
proof=out/'linked'
proof.mkdir()
joined=env(proof,q,obj)
axs=['propext','Classical.choice','Quot.sound']
seal=compile_one('Seal',proof,joined)
match=re.fullmatch(r"'Review.certified' depends on axioms: \[([^\]]+)\]",seal)
require(match and sorted(match[1].split(', '))==sorted(axs),'unexpected axioms')
def fresh():
    v=checked([driver],proof,joined,'lean4lean.log')
    require(re.fullmatch(r'Review.certified, fresh replay, [1-9][0-9]+ additions',v),'fresh replay')
def rust():
    with (out/'proof.ndjson').open('wb') as f,(out/'export.log').open('wb') as log:
        subprocess.run([exporter,'Seal','--','Review.certified'],cwd=proof,env=joined,
                       stdout=f,stderr=log,check=True)
    print('export bytes',(out/'proof.ndjson').stat().st_size,flush=True)
    names=['Review.allowed','Review.minimum','Review.question','Bands.family','Bands.weighted_central','Review.certified']
    cfg=dict(export_file_path='proof.ndjson',use_stdin=False,num_threads=4,stack_size_bytes=67108864,
        permitted_axioms=axs,unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
        pp_declars=names,pp_to_stdout=False,pp_output_path='readback.txt',pp_options=dict(proofs=False,width=115),
        print_success_message=True)
    dump('nanoda.json',cfg)
    (out/'readback.txt').touch()
    v=checked([nanoda,'nanoda.json'],out,joined,'nanoda.log')
    require(re.fullmatch(r'Checked [1-9][0-9]+ declarations with no errors',v),'Rust check')
    read=(out/'readback.txt').read_text(encoding='utf8')
    require(all(n in read for n in names),'missing declaration')
with ThreadPoolExecutor(2) as pool:
    jobs=[pool.submit(f) for f in [fresh,rust]]
    for job in jobs: job.result()
require(before==objects(),'object hashes changed')
dump('hashes.json',{p.name:sha(p) for p in out.iterdir() if p.is_file()})
print('Cross-check OK')
