"""Replay finite checks from an unbuilt R1 source package, using fresh processes."""
from pathlib import Path
import argparse,os,shutil,subprocess,sys,tempfile,json

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import VERIFY as V

PY='constants six seven renew cyclic words four local_gap one_bit self boundary boundary_alt tickets probe previews switch_previews interleave'.split()
C='probe3 self5'.split()
FLAGS=['-IBS','-X','utf8','-u']
CHECKS='CHECKS.sha256'
def inputs(files):
    return {k:v for k,v in files.items() if k.startswith(('checks/','expected/')) or k in
            {'Hypercube/SevenTable.lean','RUN.py','VERIFY.py'}}

def validate():
    t=V.directory(ROOT)
    V.verify(t)
    batch=inputs(t)
    wanted={f'checks/{x}.py' for x in PY}|{f'checks/{x}.c' for x in C}|{
        f'expected/{x}.txt' for x in PY+C}|{'checks/four.json','Hypercube/SevenTable.lean','RUN.py','VERIFY.py'}
    V.require(wanted==set(batch),'Check set changed')
    V.compare(V.inventory(t[CHECKS]),batch,'Replay inputs')
    return t

def replay(opt):
    data=validate()
    dst=opt.evidence.resolve()
    V.require(ROOT!=dst and ROOT not in dst.parents,'Use an evidence directory outside the package')
    dst.mkdir(parents=True,exist_ok=False)
    report={'schema':1,'python':sys.version.split()[0],'system':sys.platform,'flags':FLAGS,
            'checks_sha256':V.digest(data[CHECKS]),'package_verified':V.TOP in data,'results':{}}
    env=dict(os.environ)
    env.pop('PYTHONOPTIMIZE',None)
    env.pop('PYTHONPATH',None)
    def run(cmd,cwd):
        r=subprocess.run(cmd,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if r.returncode or r.stderr:
            sys.stderr.buffer.write(r.stdout+r.stderr)
            raise RuntimeError(f'Exit {r.returncode} or diagnostic for {Path(cmd[0]).name}')
        return r.stdout.replace(b'\r\n',b'\n')
    with tempfile.TemporaryDirectory(dir=dst.parent,prefix='hc-') as temp:
        temp=Path(temp)
        env.update(TMPDIR=str(temp),TEMP=str(temp),TMP=str(temp))
        if opt.c:
            cc=shutil.which(opt.cc)
            V.require(cc is not None,'C compiler missing')
            cc=str(Path(cc).absolute())
            flags=(['-DNO_HEADERS'] if opt.no_headers else [])+['-std=c99','-O3','-Wall','-Wextra']
            report['compiler']=run([cc,'--version'],temp).decode('utf-8').splitlines()[0]
            report['cflags']=flags
        for name in ((C if opt.c else [])+PY):
            src='checks/'+name+('.c' if name in C else '.py')
            if name in C:
                exe=temp/(name+('.exe' if os.name=='nt' else ''))
                V.require(not run([cc,*flags,str(ROOT/src),'-o',str(exe)],temp),'Compiler output')
                cmd=[str(exe)]
            else:cmd=[sys.executable,*FLAGS,str(ROOT/src)]
            out=run(cmd,temp)
            path=name+'.txt'
            (dst/path).write_bytes(out)
            V.require(out==data['expected/'+path],name+' output differs, see '+str(dst/path))
            report['results'][name]={'exit':0,'source':V.digest(data[src]),'stdout':V.digest(out)}
            print('PASS',name,'exit 0, exact transcript after CRLF normalization',flush=True)
    V.require(validate()==data,'Package changed during replay')
    (dst/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print('Completed',len(report['results']),'checks. C included' if opt.c else 'checks. C omitted')

if __name__=='__main__':
    V.require(__debug__ and sys.dont_write_bytecode,'Use python -IBS -X utf8')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--evidence',type=Path,required=True,help='New directory outside the source package')
    p.add_argument('--c',action='store_true',help='Include both C checks')
    p.add_argument('--cc',default='cc',help='GCC or Clang executable')
    p.add_argument('--no-headers',action='store_true',help='Lean bundled Windows Clang only')
    opt=p.parse_args()
    if opt.no_headers and (not opt.c or os.name!='nt'):p.error('--no-headers requires --c on Windows')
    replay(opt)
