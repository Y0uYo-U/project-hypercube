"""Checks particular to the R1 Lean tree. No external packages.
Text checks are a review aid. They are not a Lean parser or a proof of trust.
"""
from pathlib import Path
from collections import Counter
import hashlib, json, re, sys

AX={'Classical.choice','propext','Quot.sound'}
SUBMODULES=147
CHECKS=202
FRONT={'Frontier','FrontierSum','ReportLaw'}
CORE=('Powers','Exponent','SmallMasks','LocalSet','SevenPower','RenewEnd',
      'MixBound','DiluteGap','Extremum','Counter','Criterion')
DENY=re.compile(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|extern|opaque|'
    r'implemented_by|ofReduceBool|ofReduceNat|run_tac|run_cmd|mkSorry|addDecl|unseal|partial|'
    r'trustCompiler|elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize|'
    r'declare_syntax_cat|unsafeCast|evalExpr|addAndCompile|compileDecl|command_elab|'
    r'set_option\b(?!\s+(?:maxRecDepth|maxHeartbeats|synthInstance\.maxSize)\b))\b')
BADLOG=re.compile(r'(?i)\b(?:warning|error|fatal|panic|failed|failure(?=:)|sorry|sorryAx|'
                  r'mkSorry|ofReduceBool|ofReduceNat|trustCompiler|native_decide)\b')
NAME=r'[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*'

def ensure(ok,why):
    if not ok:raise ValueError(why)

def plain(p):
    return p.read_text(encoding='utf-8-sig')

def code(src):
    # Retain line numbers. Remove line comments, nested block comments and
    # the simple string literals used in local notation in this tree.
    i=depth=0
    buf=[]
    while i<len(src):
        if src.startswith('/-',i):
            depth+=1
            buf.append(' ')
            i+=2
        elif depth:
            if src.startswith('-/',i):
                depth-=1
                i+=2
            else:
                if src[i]=='\n':buf.append('\n')
                i+=1
        elif src.startswith('--',i):
            k=src.find('\n',i)
            i=len(src) if k<0 else k
        elif src[i]=='"':
            end=i+1
            while end<len(src) and src[end]!='"':
                ensure(src[end]!='\n','Multiline literal outside the R1 grammar')
                end+=2 if src[end]=='\\' else 1
            ensure(end<len(src),'Unclosed string')
            buf.append(' STR ')
            i=end+1
        else:
            buf.append(src[i])
            i+=1
    ensure(not depth,'Unclosed comment')
    return ''.join(buf)

def scan(text,filename):
    links=[]
    opts=[]
    external=set()
    imports_done=False
    for nr,s in enumerate(code(text).splitlines(),1):
        s=s.strip()
        if not s:continue
        tag=f'{filename}:{nr}'
        reject=DENY.search(s)
        ensure(not reject and not s.startswith('#'),tag+' disallowed declaration or command: '+s[:95])
        if re.search(r'\bset_option\b',s):
            match=re.fullmatch(r'set_option\s+(maxRecDepth|maxHeartbeats|synthInstance\.maxSize)\s+([1-9]\d*)(?:\s+in)?',s)
            ensure(match,tag+' unexpected option')
            opts.append((match[1],int(match[2])))
        if re.search(r'\bimport\b',s):
            match=re.fullmatch(r'import\s+('+NAME+r')',s)
            ensure(match and not imports_done,tag+' unexpected import syntax')
            target=match[1]
            if re.fullmatch(r'Hypercube\.[A-Za-z0-9_]+',target):
                links.append(target.partition('.')[2])
            else:
                ensure(target.startswith('Mathlib.'),tag+' unexpected import '+target)
                external.add(target)
        else:imports_done=True
    ensure(len(links)==len(set(links)),filename+' duplicate imports')
    return set(links),opts,external

def declared(text):
    rows=[s.strip() for s in code(text).splitlines() if s.strip()]
    ensure(rows[:2]==['import Hypercube','open Hypercube'],'Wrong audit header')
    rows=rows[2:]
    ensure(len(rows)==2*CHECKS,'Unexpected statements in Audit.lean')
    names=[]
    for c,a in zip(rows[::2],rows[1::2]):
        k=re.fullmatch(r'#check ('+NAME+r')',c)
        ensure(k and a=='#print axioms '+k[1],'Mismatched audit pair '+c)
        names.append(k[1])
    ensure(len(set(names))==CHECKS,'Duplicate declaration')
    return names

def inspect(root):
    src={p.stem:p for p in sorted((root/'Hypercube').glob('*.lean'))}
    ensure(len(src)==SUBMODULES,'Unexpected module count')
    src['<root>']=root/'Hypercube.lean'
    ensure(set(root.rglob('*.lean'))==set(src.values())|{root/'Audit.lean'},'Extra Lean source in unbuilt project')
    graph={}
    opts=[]
    ext=set()
    for k,p in src.items():
        links,rules,imps=scan(plain(p),p.name)
        ensure(links<=src.keys(),k+' unknown imports')
        graph[k]=links
        opts.extend(rules)
        ext.update(imps)
    done={}
    def closure(k,path=()):
        ensure(k not in path,'Circular import '+k)
        if k not in done:
            done[k]={k}.union(*(closure(h,path+(k,)) for h in graph[k]))
        return done[k]
    ensure(closure('<root>')==src.keys(),'Unreachable modules')
    depend={k for k in graph if done[k]&FRONT}
    ensure(depend==set(),'Unexpected dependence on the conditional charge lemma')
    ensure(len(opts)==27,'Review resource settings')
    names=declared(plain(root/'Audit.lean'))
    return {'modules':sorted('Hypercube.'+k if k!='<root>' else 'Hypercube' for k in graph),
            'external_imports':sorted(ext),'options':dict(Counter(k for k,_ in opts)),
            'closure_sizes':{k:len(done[k]) for k in CORE},
            'imports_frontier_including_self':sorted(depend),'names':names}

def raw(text,kind):
    ensure(text.strip() and not any(ord(c)<32 and c not in '\n\r\t' for c in text),kind+' empty or control characters')
    problem=BADLOG.search(text)
    if problem:raise ValueError(kind+' contains '+repr(problem[0]))
    return text.strip().splitlines()

def build_log(text,modules):
    lines=raw(text,'build log')
    end=re.fullmatch(r'Build completed successfully \((\d+) jobs?\)\.',lines[-1])
    ensure(end,'Build has no exact success marker')
    total=int(end[1])
    ensure(total>=len(modules),'Implausible job total')
    built=[]
    for line in lines[:-1]:
        hit=re.fullmatch(r'✔ \[(\d+)/(\d+)\] Built ([^\s]+) \((?:\d+(?:\.\d+)?(?:ms|s|m|h) ?)+\)',line)
        ensure(hit and 0<int(hit[1])<=int(hit[2])<=total,
               'Unexpected build record '+line[:150])
        name=hit[3]
        if name=='Hypercube' or name.startswith('Hypercube.'):
            built.append(name)
    ensure(sorted(built)==sorted(modules),'Missing, extra or duplicate rebuilt project modules')
    return total

def axioms_log(text,names):
    lines=raw(text,'axiom log')
    # Require a type followed by the matching transitive dependency line
    # for every requested declaration, in order, with no extra reports.
    start=0
    found={}
    union=set()
    for i,line in enumerate(lines):
        q=re.fullmatch(r"'Hypercube\.([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
        if q is None: continue
        k=q[1]
        ensure(k not in found and i>start,'Missing type or duplicate declaration '+k)
        ensure(re.match(r'^Hypercube\.'+re.escape(k)+r'(?:\.\{[^}]+\})?(?=[: (\[])',lines[start]),
               'Type does not match axiom line for '+k+': '+lines[start][:92])
        ensure(all(not v or v[0].isspace() for v in lines[start+1:i]),'Unexpected type output '+k)
        ensure(':' in '\n'.join(lines[start:i]),'Missing declaration type')
        used=q[2].split(', ') if q[2] else []
        ensure(set(used)<=AX and len(set(used))==len(used),'Unexpected axiom '+k)
        union.update(used)
        found[k]=sorted(used)
        start=i+1
    ensure(start==len(lines) and list(found)==names,'Wrong names, order or trailing audit text')
    ensure(union==AX,'Unexpected axiom union')
    return found
