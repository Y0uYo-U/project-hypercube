"""Fresh project rebuild for the full Phase I revision.
Use an unmodified extraction as input. The work directory must be new.
All environment and path checks also run on non-Windows systems.
"""
from pathlib import Path
import argparse,hashlib,json,os,platform,re,runpy,shutil,subprocess,sys,time

root=Path(__file__).resolve().parent
audit=runpy.run_path(str(root/'AUDIT.py'))
verify=runpy.run_path(str(root/'VERIFY.py'))
require=verify['require']
sha=verify['digest']
manifest=verify['manifest']
def jread(p):return json.loads(p.read_text(encoding='utf-8-sig'))
def jbytes(obj):return (json.dumps(obj,indent=2,sort_keys=True)+'\n').encode('utf-8')
def norm(p,base):
    path=Path(p)
    if not path.is_absolute():path=base/path
    return os.path.normcase(os.path.normpath(str(path.resolve())))

def check_paths(path,src,sysroot,packages):
    project=src/'.lake/build/lib/lean'
    expect={norm(project,src):'project',norm(sysroot/'lib/lean',src):'toolchain'}
    for name,p in packages.items():
        folder=norm(p/'.lake/build/lib/lean',src)
        require(folder not in expect,'Duplicate dependency library '+name)
        expect[folder]=name
    pieces=path.split(os.pathsep)
    require(all(v.strip() for v in pieces),'Empty search path component')
    got=[norm(v,src) for v in pieces]
    require(len(got)==len(set(got))==len(expect) and set(got)==set(expect),
            'Unexpected lookup path(s) '+repr(set(got)^set(expect)))
    for d in got:
        # A package may legitimately have no compiled library yet.
        p=Path(d)
        require(not any((p/v).exists() for v in ('Hypercube','Hypercube.olean','Audit.olean','SixGate.olean')),
                'Stale project objects in '+expect[d])
    return [expect[d] for d in got]

def offline_config(src,lib,pkgs,pin):
    # Recreate a local path manifest using only the dependency names in the
    # pinned Mathlib manifest, never a user's global Lake setup.
    m=jread(lib/'lake-manifest.json')
    pinned={p['name']:p['rev'] for p in m['packages']}
    require(len(m['packages'])==len(pinned) and pinned=={k:v for k,v in pin.items() if k!='mathlib'},
            'Transitive pins do not match the reviewed manifest')
    require((lib/'lean-toolchain').read_bytes().strip()==(src/'lean-toolchain').read_bytes().strip(),
            'Mathlib toolchain does not match')
    folders={'mathlib':lib}
    for p in m['packages']:
        name=p['name']
        folders[name]=pkgs/name
        for key in ['url','rev','inputRev','subDir']:p.pop(key,None)
        p.update(type='path',dir=(pkgs/name).as_posix(),inherited=True)
    m['packages'].append(dict(name='mathlib',scope='',dir=lib.as_posix(),
        type='path',configFile='lakefile.lean',manifestFile='lake-manifest.json',inherited=False))
    m['name']='hypercube'
    for entry in m['packages']:
        require((folders[entry['name']]/entry['configFile']).is_file(),'Missing '+entry['name'])
    (src/'lake-manifest.json').write_bytes(jbytes(m))
    cfg=src/'lakefile.toml'
    before=cfg.read_text(encoding='utf-8')
    require('rev = "'+pin['mathlib']+'"' in before,'Mathlib revision mismatch')
    after=before.partition('git = ')[0]+'path = '+json.dumps(lib.as_posix(),ensure_ascii=False)+'\n'
    cfg.write_bytes(after.encode('utf-8'))
    return folders

def main(args):
    table=verify['directory'](root)
    verify['verify'](table)
    inputs=verify['lean_inputs'](table)
    require(manifest(inputs)==table['SOURCES.sha256'],'Source inventory mismatch')
    info=audit['inspect'](root)
    pin=jread(root/'DEPENDENCIES.json')
    work=args.work.resolve()
    require(root not in work.parents and root!=work,'Use a directory outside the source package')
    work.mkdir(parents=True,exist_ok=False)
    src=work/'src'
    logs=work/'evidence'
    temp=work/'tmp'
    for d in [src,logs,temp]:d.mkdir()
    for k,data in inputs.items():
        p=src/k
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(data)
        require(p.read_bytes()==data,'Source copy mismatch '+k)
    require(not (src/'.lake').exists(),'Not a clean project')
    env=dict(os.environ)
    for key in list(env):
        if key.startswith(('LEAN_','LAKE_')) or key in {'ELAN_TOOLCHAIN','LEAN','LAKE'}:
            env.pop(key)
    env.update(TMP=str(temp),TEMP=str(temp),TMPDIR=str(temp),LEAN_NUM_THREADS=str(args.jobs),
               PYTHONDONTWRITEBYTECODE='1',NO_COLOR='1',MATHLIB_NO_CACHE_ON_UPDATE='1',
               GIT_TERMINAL_PROMPT='0',GCM_INTERACTIVE='never')
    if args.lean_bin:
        b=args.lean_bin.resolve(strict=True)
        env['LEAN_SYSROOT']=str(b.parent)
        env['PATH']=str(b)+os.pathsep+env['PATH']
    def which(name):
        value=shutil.which(name,path=env['PATH'])
        require(value,'Missing program '+name)
        return str(Path(value).absolute())
    def call(cmd,to=None):
        p=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=p.stdout.decode('utf-8-sig').replace('\r\n','\n')
        if to:(logs/to).write_bytes(out.encode('utf-8'))
        if p.returncode:raise RuntimeError(Path(cmd[0]).name+' exit '+str(p.returncode)+'\n'+out[-2400:])
        return out
    lake=which('lake')
    lean=which('lean')
    version=call([lean,'--version']).strip()
    lv=call([lake,'--version']).strip()
    require('version 4.24.0,' in version and
            '797c613eb9b6d4ec95db23e3e00af9ac6657f24b' in version,'Wrong Lean commit')
    sysroot=Path(call([lean,'--print-prefix']).strip()).resolve(strict=True)
    print(version,flush=True)
    print('Initial .lake absent. No inherited LEAN_PATH. Rebuild started.',flush=True)
    if args.local_mathlib:
        lib=args.local_mathlib.resolve(strict=True)
        pkgs=(args.packages or (lib/'.lake/packages')).resolve(strict=True)
        paths=offline_config(src,lib,pkgs,pin)
        mode='supplied Mathlib and dependency artifacts'
    else:
        require(not args.packages,'--packages also needs --local-mathlib')
        mode='network update and selective Mathlib cache'
        call([lake,'update'],'update.txt')
        fetch=runpy.run_path(str(root/'FETCH.py'))['fetch']
        paths=fetch(src,pin,info['external_imports'],call,lake,which('git'))
    require(call([lake,'env','lean','--version']).strip()==version,'Lake selects a different Lean')
    # In local mode only the scratch configuration was replaced. The
    # theorem sources, diagnostic file and toolchain marker must still match.
    lookup=call([lake,'env',sys.executable,'-IBS','-X','utf8','-c',
        'import os;print(os.environ["LEAN_PATH"])']).strip()
    order=check_paths(lookup,src,sysroot,paths)
    used={n:(src/n).read_bytes() for n in inputs}
    for n in inputs:
        if not args.local_mathlib or n!='lakefile.toml':
            require(used[n]==inputs[n],'Wrong compiled input '+n)
    data={'toolchain':version,'lake':lv,'os':platform.system(),'python':platform.python_version(),
          'dependency_mode':mode,'jobs':args.jobs,'initial_lake':False,'inherited_lean_path':False,
          'lookup_order':order,'old_project_objects':False,
          'pins':pin,'portable_inputs_sha256':sha(table['SOURCES.sha256']),
          'lean_and_toolchain_sha256':sha(manifest({n:v for n,v in used.items()
                  if n.endswith('.lean') or n=='lean-toolchain'}))}
    (logs/'environment.json').write_bytes(jbytes(data))
    begin=time.monotonic()
    build=call([lake,'build'],'build.txt')
    count=audit['build_log'](build,info['modules'])
    outputs={p.relative_to(src/'.lake/build/lib/lean').as_posix()[:-6].replace('/','.')
             for p in (src/'.lake/build/lib/lean').rglob('*.olean')}
    require(outputs==set(info['modules']),'Built object inventory differs')
    print('Built',len(info['modules']),'local modules.',flush=True)
    out=call([lake,'env','lean','Audit.lean'],'axioms.txt')
    result=audit['axioms_log'](out,info['names'])
    for n in inputs:
        require((src/n).read_bytes()==used[n] and (root/n).read_bytes()==inputs[n],
                'Changed during rebuild '+n)
    require(verify['directory'](root)==table,'Source package changed during run')
    if 'evidence/axioms.txt' in table:
        require(table['evidence/axioms.txt']==out.encode('utf-8'),'Different axiom transcript')
    summary={'local_modules':len(info['modules']),'jobs_reported_by_lake':count,
             'compiled_objects':len(outputs),'assembled_inputs':len(used),'audited_declarations':len(result),
             'axiom_union':sorted(audit['AX']),'elapsed_build_and_audit_seconds':round(time.monotonic()-begin,2),
             'commands_exited_zero':True,'warnings_or_errors':0,'unchanged':True,
             'axioms_sha256':sha(out.encode('utf-8')),'build_sha256':sha(build.encode('utf-8'))}
    (logs/'result.json').write_bytes(jbytes(summary))
    print('PASS',json.dumps(summary,sort_keys=True))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--local-mathlib',type=Path,help='preinstalled Mathlib v4.24.0 directory')
    p.add_argument('--packages',type=Path,help='parent of other preinstalled dependency directories')
    p.add_argument('--lean-bin',type=Path,help='bin directory of the pinned Lean installation')
    p.add_argument('--jobs',type=int,default=4)
    opts=p.parse_args()
    require(opts.jobs>0,'Use a positive thread count')
    main(opts)
