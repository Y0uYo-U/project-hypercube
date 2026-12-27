"""Verify inputs and check SixGate.lean in a fresh scratch directory.
With no --local-mathlib this downloads pinned public dependencies using Lake.
A local Mathlib tree must already contain the required compiled imports.
"""
from pathlib import Path
import argparse,os,sys,json,re,runpy,shutil,subprocess,platform

base=Path(__file__).resolve().parent
V=runpy.run_path(str(base/'VERIFY.py'))
ensure=V['require']
digest=V['digest']

def main(o):
    data=V['directory'](base)
    V['verify'](data)
    code=data['SixGate.lean'].decode('utf-8')
    imports=re.findall(r'^import (.*)$',code,re.M)
    ensure(len(imports)==20 and all(re.fullmatch(r'Mathlib\.[A-Za-z0-9_.]+',s) for s in imports),'Unexpected imports')
    pins=json.loads(data['DEPENDENCIES.json'])
    rows=data['SOURCES.tsv'].decode('utf-8').splitlines()[1:]
    ensure(len(rows)==18,'Unexpected extraction map')
    last=0
    for row in rows:
        mod,start,end,a,b,h=row.split('\t')
        a,b=int(a),int(b)
        ensure(last<a<=b and b-a==int(end)-int(start),'Bad range in '+mod)
        ensure(digest(('\n'.join(code.splitlines()[a-1:b])+'\n').encode())==h,'Extract changed '+mod)
        last=b
    dst=o.work.resolve()
    ensure(dst!=base and base not in dst.parents,'Choose a new sibling directory')
    dst.mkdir(parents=True,exist_ok=False)
    src=dst/'src'
    logs=dst/'evidence'
    tmp=dst/'tmp'
    for folder in [src,logs,tmp]:folder.mkdir()
    initial=V['lean_inputs'](data)
    for name,b in initial.items():(src/name).write_bytes(b)
    env=dict(os.environ)
    for k in list(env):
        if k.startswith(('LEAN_','LAKE_')) or k in {'ELAN_TOOLCHAIN','LEAN','LAKE'}:env.pop(k)
    env.update(NO_COLOR='1',TMP=str(tmp),TEMP=str(tmp),TMPDIR=str(tmp),
               LEAN_NUM_THREADS='4',MATHLIB_NO_CACHE_ON_UPDATE='1',
               GIT_TERMINAL_PROMPT='0',GCM_INTERACTIVE='never')
    if o.lean_bin:
        path=o.lean_bin.resolve(strict=True)
        env['LEAN_SYSROOT']=str(path.parent)
        env['PATH']=str(path)+os.pathsep+env['PATH']
    def exe(name):
        path=shutil.which(name,path=env['PATH'])
        ensure(path is not None,'Missing '+name)
        return str(Path(path).absolute())
    def run(cmd,log=None):
        p=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        b=p.stdout.replace(b'\r\n',b'\n')
        if log:(logs/log).write_bytes(b)
        if p.returncode:raise RuntimeError('Exit '+str(p.returncode)+'\n'+b[-1400:].decode('utf-8','replace'))
        return b
    lean=exe('lean')
    version=run([lean,'--version']).decode().strip()
    ensure('version 4.24.0,' in version and '797c613eb9b6d4ec95db23e3e00af9ac6657f24b' in version,'Wrong Lean commit')
    print(version,flush=True)
    prefix=Path(run([lean,'--print-prefix']).decode().strip()).resolve(strict=True)
    if o.local_mathlib:
        mode='preinstalled Mathlib'
        lib=o.local_mathlib.resolve(strict=True)
        deps=(o.packages or lib/'.lake/packages').resolve(strict=True)
        modules=json.loads((lib/'lake-manifest.json').read_bytes())['packages']
        ensure(len(modules)==len(pins)-1 and {e['name']:e['rev'] for e in modules}==
               {k:v for k,v in pins.items() if k!='mathlib'},'Dependency pins')
        ensure((lib/'lean-toolchain').read_bytes().strip()==initial['lean-toolchain'].strip(),'Incompatible Mathlib')
        packages={k:deps/k for k in pins}
        packages['mathlib']=lib
        cmd=[lean,'SixGate.lean']
    else:
        ensure(o.packages is None,'Use --packages only with --local-mathlib')
        mode='Lake update and selective Mathlib cache'
        lake=exe('lake')
        run([lake,'update'],'update.txt')
        fetch=runpy.run_path(str(base/'FETCH.py'))['fetch']
        packages=fetch(src,pins,imports,run,lake,exe('git'))
        ensure(run([lake,'env','lean','--version']).decode().strip()==version,'Different Lean inside Lake')
        cmd=[lake,'env','lean','SixGate.lean']
    lookup=[(p/'.lake/build/lib/lean').resolve() for p in packages.values()]+[prefix/'lib/lean']
    for d in lookup:
        ensure(not any((d/v).exists() for v in ['SixGate.olean','Hypercube','Hypercube.olean']),'Unexpected project artifacts')
    if o.local_mathlib:env['LEAN_PATH']=os.pathsep.join(map(str,lookup))
    else:
        paths=run([lake,'env',sys.executable,'-IBS','-X','utf8','-c','import os;print(os.environ["LEAN_PATH"])']).decode().strip()
        parts=paths.split(os.pathsep)
        ensure(all(p.strip() for p in parts),'Empty search path component')
        actual=[(src/p).resolve() for p in parts]
        ensure(set(actual)==set(lookup)|{src/'.lake/build/lib/lean'} and len(actual)==len(lookup)+1,'Unexpected lookup paths')
        ensure(not (src/'.lake/build/lib/lean').exists() or
               not any((src/'.lake/build/lib/lean').rglob('*.olean')),'Unexpected compiled proof')
    print('Checking the single source file',flush=True)
    out=run(cmd,'lean.txt')
    ensure(out==data['lean.txt'],'Lean output changed. Review evidence/lean.txt')
    result=run([sys.executable,'-IBS','-X','utf8',str(base/'six.py')],'six.txt')
    ensure(result==data['six.txt'],'Python output changed')
    ensure(all((src/k).read_bytes()==v for k,v in initial.items()),'Scratch input changed')
    ensure(data==V['directory'](base),'Source package changed')
    report={'toolchain':version,'python':platform.python_version(),'os':platform.system(),
            'mode':mode,'source_manifest_sha256':digest(data['SOURCES.sha256']),
            'lean_output_sha256':digest(out),'six_output_sha256':digest(result),
            'checks':4,'exits_zero':True}
    (logs/'result.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print('PASS SixGate.lean and six.py. Exact comparison after CRLF normalization.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--lean-bin',type=Path)
    parser.add_argument('--local-mathlib',type=Path)
    parser.add_argument('--packages',type=Path)
    main(parser.parse_args())
