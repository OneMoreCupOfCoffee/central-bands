"""Compile proof modules using a local Lean 4.34.0 installation and built Mathlib."""
from pathlib import Path
import os,subprocess,sys,re,tempfile,hashlib,json,datetime
base = Path(__file__).resolve().parent
home = Path(os.environ.get('CUBE_TOOLCHAIN', Path.home()/'ch-repro-1216'))
lean = Path(os.environ.get('CUBE_LEAN',home/'lean-4.34.0-windows/bin/lean.exe'))
math = Path(os.environ.get('CUBE_MATHLIB',home/'mathlib'))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def build(mods,dst,checked,record='checked.json'):
    libs = [dst, math/'.lake/build/lib/lean']
    libs += [p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()))
    log = dict(time=datetime.datetime.now().astimezone().isoformat(),files={},
               lean=subprocess.check_output([lean,'--version'],text=True).strip(),
               mathlib=str(math), options=['-j3','-DwarningAsError=true'])
    def run_one(mod):
        p = base/(mod+'.lean')
        code = p.read_text(encoding='utf-8')
        proc=subprocess.run([lean,*log['options'],'-o',dst/(mod+'.olean'),p.name],
             cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        print(p.name,proc.returncode,flush=True)
        if proc.returncode:
            print(proc.stdout,flush=True)
            sys.exit(proc.returncode)
        reports=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",proc.stdout,re.M)
        commands=re.findall(r'^#print axioms\s+(\S+)',code,re.M)
        if checked and (len(reports)!=len(commands) or not commands or
              any(name!=q and not name.endswith('.'+q) for (name,_),q in zip(reports,commands)) or
              {a.strip() for _,axs in reports for a in axs.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'} or
              re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b',code,re.M)):
            raise SystemExit('Review '+p.name+'\n'+proc.stdout)
        log['files'][p.name]=dict(sha256=sha(p),checks=len(commands),output=proc.stdout)
    if checked:
        from concurrent.futures import ThreadPoolExecutor
        jobs = {}
        def gated(mod, deps):
            for dep in deps:
                jobs[dep].result()
            run_one(mod)
        with ThreadPoolExecutor(max_workers=4) as pool:
            for mod in mods:
                p=base/(mod+'.lean')
                deps=[name for name in re.findall(r'^import (\w+)',p.read_text(encoding='utf-8'),re.M) if name in mods]
                if not all(dep in jobs for dep in deps):
                    raise ValueError('module order: '+mod)
                jobs[mod]=pool.submit(gated,mod,deps)
            for job in jobs.values():
                job.result()
        log['files']={mod+'.lean':log['files'][mod+'.lean'] for mod in mods}
    else:
        for mod in mods:
            run_one(mod)
    if checked:
        print(sum(t['checks'] for t in log['files'].values()),'axiom reports')
        (base/record).write_text(json.dumps(log,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')

def main():
    names=['Crossing','Multiplier','MinimumScore','OptimalFlow','Factor','Families',
           'BoundedFactor','Canonical','ProductFlow','LowTail','OrderedValues',
           'BandSum','LiftedFlow','Currents','Tiling','Leakage','Response','Clamp',
           'Regular','LocalBudget','BandMass','GlobalBudget','Assembly','CentralBands',
           'Counting','Compression']
    if set(names)!={p.stem for p in base.glob('*.lean')}:
        raise ValueError('review project module list')
    checker=Path(os.environ.get('CUBE_CHECKER',lean.with_name('leanchecker'+lean.suffix)))
    with tempfile.TemporaryDirectory() as tmp:
        dst=Path(tmp)
        before={mod+'.lean':sha(base/(mod+'.lean')) for mod in names}
        build(names,dst,True,record=dst/'checked.json')
        check=json.loads((dst/'checked.json').read_bytes())
        libs=[dst, math/'.lake/build/lib/lean']
        libs+=[p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()),LEAN_NUM_THREADS='3')
        result=subprocess.run([checker,'-v',*names],cwd=tmp,env=env,encoding='utf8',
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,flush=True)
        if result.returncode or sorted(re.findall(r'^replaying (\S+)',result.stdout,re.M))!=sorted(names):
            raise ValueError('kernel replay discrepancy')
        check['kernel']=dict(checker=sha(checker),lean=sha(lean),output=result.stdout,exit=result.returncode)
        import shutil
        shutil.copyfile(base/'stress.py',dst/'stress.py')
        v=subprocess.run([sys.executable,'-I','stress.py'],cwd=tmp,check=True,stdout=subprocess.PIPE,encoding='utf8')
        if json.loads((dst/'stress.json').read_bytes())!=json.loads((base/'stress.json').read_bytes()):
            raise ValueError('mismatched exact examples')
        print(v.stdout)
        check['tests']=dict(script=sha(dst/'stress.py'),data=sha(base/'stress.json'),output=v.stdout)
        if (sha(base/'stress.py')!=check['tests']['script'] or
            any(sha(base/p)!=r['sha256'] for p,r in check['files'].items())):
            raise ValueError('source changed')
        shutil.copyfile(base/'asymmetric.py',dst/'asymmetric.py')
        w=subprocess.run([sys.executable,'-I','asymmetric.py'],cwd=tmp,check=True,stdout=subprocess.PIPE,encoding='utf8')
        def compare_data(a,b):
            if isinstance(a,float) and isinstance(b,float):
                return abs(a-b)<1e-8
            if isinstance(a,dict) and isinstance(b,dict):
                return set(a)==set(b) and all(compare_data(a[k],b[k]) for k in a)
            if isinstance(a,list) and isinstance(b,list):
                return len(a)==len(b) and all(compare_data(x,y) for x,y in zip(a,b))
            return a==b
        if not compare_data(json.loads((dst/'asymmetric.json').read_bytes()),json.loads((base/'asymmetric.json').read_bytes())):
            raise ValueError('asymmetric cases differ')
        check['asymmetric']=dict(script=sha(dst/'asymmetric.py'),data=sha(base/'asymmetric.json'),
            regenerated=sha(dst/'asymmetric.json'),output=w.stdout[:1500])
        if sha(base/'asymmetric.py')!=check['asymmetric']['script'] or before!={p:sha(base/p) for p in before}:
            raise ValueError('input changed')
        check['runner']=sha(Path(__file__))
        (base/'checked.json').write_text(json.dumps(check,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
if __name__=='__main__': main()
