"""Check pinned checkouts and fetch just the requested compiled imports.
Called by the runner in network mode only, after lake update.
"""
import json,re

def fetch(src,pins,imports,call,lake,git):
    def text(b):return b.decode('utf-8','replace') if isinstance(b,bytes) else b
    records=json.loads((src/'lake-manifest.json').read_bytes())['packages']
    if len(records)!=len(pins) or {p['name']:p['rev'] for p in records}!=pins:
        raise ValueError('Unexpected Lake dependency revisions')
    paths={name:src/'.lake/packages'/name for name in pins}
    for name,p in paths.items():
        if text(call([git,'-C',str(p),'rev-parse','HEAD'])).strip()!=pins[name]:
            raise ValueError('Wrong checkout '+name)
        call([git,'-C',str(p),'diff','--exit-code','--quiet','HEAD','--'])
    # A corrupted archive can be removed by leantar with an overall zero
    # exit. Keep individual attempts and let the upstream tool refetch it.
    for attempt in range(1,4):
        log=f'cache-{attempt}.txt'
        try:
            output=text(call([lake,'exe','cache','get',*imports],log))
        except RuntimeError:
            if attempt==3:raise
            print('Cache request failed. Retrying, see',log,flush=True)
            continue
        if not re.search(r'(?i)corrupt|decompression failed|failed to download|curl: \(\d+\)',output):
            return paths
        print('Cache reported a damaged or missing download, see',log,flush=True)
    raise RuntimeError('No clean Mathlib cache pass in three attempts')
