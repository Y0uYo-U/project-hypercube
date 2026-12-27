"""Check an unbuilt source release. Pure Python 3.10+. Reads only.

This checks consistency, not identity. Compare the archive SHA-256 with
an independent copy before executing software supplied with the archive.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import stat
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parent
TOP='PACKAGE.sha256'
SRC='SOURCES.sha256'
HASH=re.compile('[0-9a-f]{64}')
BAD=re.compile(r'(?i)(?:con|prn|aux|nul|(?:com|lpt)[0-9])(?:\..*)?')
def require(ok,why):
    if not ok:raise ValueError(why)

def digest(b):
    return sha256(b).hexdigest()

def safe(name):
    require(isinstance(name,str) and 0<len(name)<=230,'Invalid length')
    for part in name.split('/'):
        require(re.fullmatch(r'[a-zA-Z0-9_.+-]+',part) and
                not part.endswith('.') and not BAD.fullmatch(part),
                'Unsafe path '+repr(name))
    return name

def unique(names):
    seen=set()
    for name in names:
        safe(name)
        k=name.casefold()
        require(k not in seen,'Duplicate or case collision '+name)
        seen.add(k)

def paths(names):
    # Archives omit directory entries. Check implicit directories explicitly.
    names=list(names)
    unique(names)
    seen={n.casefold():n for n in names}
    prefixes={}
    for k in names:
        parts=k.split('/')
        for end in range(1,len(parts)):
            prefix='/'.join(parts[:end])
            key=prefix.casefold()
            require(key not in seen,'File used as directory '+prefix)
            require(prefixes.setdefault(key,prefix)==prefix,'Directory case collision '+prefix)

def manifest(items):
    paths(items)
    return ''.join(f'{digest(buf)}  {k}\n' for k,buf in sorted(items.items())).encode('ascii')

def inventory(data):
    rows=data.decode('ascii').splitlines()
    require(rows,'Empty manifest')
    out={}
    for line in rows:
        h,sep,n=line.partition('  ')
        require(sep and HASH.fullmatch(h) and n not in out,'Bad manifest line '+repr(line))
        out[safe(n)]=h
    paths(out)
    return out

def directory(root):
    root=root.resolve(strict=True)
    table={}
    dirs=set()
    def visit(d):
        for item in os.scandir(d):
            p=Path(item.path)
            name=safe(p.relative_to(root).as_posix())
            st=item.stat(follow_symlinks=False)
            require(not item.is_symlink() and not
                (getattr(st,'st_file_attributes',0)&getattr(stat,'FILE_ATTRIBUTE_REPARSE_POINT',0x400)),
                'Link or reparse point '+name)
            require(root in p.resolve(strict=True).parents,'Outside package '+name)
            if stat.S_ISDIR(st.st_mode):
                dirs.add(name)
                visit(p)
            else:
                require(stat.S_ISREG(st.st_mode),'Unexpected object '+name)
                table[name]=p.read_bytes()
    visit(root)
    unique(list(dirs)+list(table))
    require(dirs=={str(p).replace(os.sep,'/') for n in table for p in Path(n).parents
                   if str(p)!='.'},'Empty or extra directory')
    return table

def archive(path):
    with ZipFile(path) as z:
        entries=z.infolist()
        require(0<len(entries)<2000 and sum(x.file_size for x in entries)<64*1024**2,
                'Unexpected archive size or count')
        paths([x.filename for x in entries])
        for x in entries:
            require(x.orig_filename==x.filename and not x.is_dir()
                    and not x.flag_bits & 1 and
                    stat.S_IFMT(x.external_attr>>16) in (0,stat.S_IFREG),
                    'Invalid member '+x.filename)
        require(z.testzip() is None,'Bad archive CRC')
        return {x.filename:z.read(x) for x in entries}

def lean_inputs(items):
    return {k:v for k,v in items.items()
            if k.casefold().endswith('.lean') or
            k in {'lean-toolchain','lakefile.toml','lake-manifest.json'}}

def compare(want,actual,what):
    missing=set(want)-set(actual)
    extra=set(actual)-set(want)
    require(not missing and not extra,f'{what} missing {sorted(missing)}, extra {sorted(extra)}')
    for n,h in want.items():
        require(digest(actual[n])==h,what+' changed '+n)

def verify(table):
    paths(table)
    require(TOP in table and SRC in table,'Both manifests are required')
    names=inventory(table[TOP])
    compare(names,{n:v for n,v in table.items() if n!=TOP},'Package')
    require(not any(n.casefold().endswith(('.olean','.ilean','.pyc','.exe','.dll','.so','.o')) or
            any(s in n.casefold().split('/') for s in ('.git','.lake','__pycache__')) for n in table),
            'Build or repository artifact in source package')
    inputs=lean_inputs(table)
    compare(inventory(table[SRC]),inputs,'Lean inputs')
    require({k for k in inputs if not k.casefold().endswith('.lean')}=={'lean-toolchain','lakefile.toml'},
            'Missing or extra configuration')
    actual={k for k in inputs if k.casefold().endswith('.lean')}
    if 'SixGate.lean' in actual:
        require(actual=={'SixGate.lean'},'Unexpected standalone proof sources')
    else:
        require(len(actual)==149 and {'Hypercube.lean','Audit.lean',
            'Hypercube/RenewEnd.lean','Hypercube/Powers.lean'}<=actual,
            'Wrong R1 proof inventory')
    return len(names),len(inputs)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,help='Read this exact release ZIP without extracting it')
    opts=parser.parse_args()
    files=archive(opts.archive) if opts.archive else directory(ROOT)
    n,m=verify(files)
    print('PASS complete package,',n,'listed members plus manifest,',m,'Lean inputs')
    if opts.archive:
        print('Archive SHA-256',digest(opts.archive.read_bytes()))
