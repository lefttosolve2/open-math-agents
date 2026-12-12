"""Pinned V0.4 occurrence identities and two exact local comparison protocols."""
from pathlib import Path
import hashlib, json, csv, io, re, zipfile
from collections import defaultdict

ROOT=Path(__file__).resolve().parent
PINS={
 'parser_v05.py':'9235c07d9d99ac2577fd528c614a2eea4d9c0a180af48172f072b8c28f722e9e',
 'parser_v051.py':'39e5ba519cea4ce173440d9b670d0d66bb2bd9f542471e382f457383b4ba9c7a',
 'baselines/v05.zip':'dba401ee4dd188294923922a8654d14bd8b5b63ef543925e1baf7227272f5aab',
 'baselines/v051.zip':'32f4f143ef4b56800ce3444af4665b62e65f1a721607fee54543d3c787d80d53',
}
V04='1038a0cfceacabce50b99f203952a86d2ea61174c0a578c1e3e334a238cb2e17'

def require(ok,message):
    if not ok: raise ValueError(message)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def wire(value): return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode()

def verify_pins():
    for name,pin in PINS.items():
        path=ROOT/name
        require(path.is_file() and not path.is_symlink() and sha(path.read_bytes())==pin,'pinned baseline differs: '+name)
verify_pins()
import parser_v05 as old
import parser_v051 as new
REPO,REF= new.REPO,new.REF

# Identical canonical serialization and identity contract as the V0.4 index.
def catalogue():
    verify_pins()
    with zipfile.ZipFile(ROOT/'baselines/v051.zip') as z:
        raw=z.read('lts-outcome-equivalence-v0.5.1/v04-baseline.zip')
    require(sha(raw)==V04,'embedded V0.4 archive differs')
    prefix='lts-valuation-rulebook-v0.4/'
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        manifest=json.loads(z.read(prefix+'evidence/source-examples.json'))
        require((manifest['repository'],manifest['ref'])==(REPO,REF),'wrong source corpus')
        sources={}
        for entry in manifest['files']:
            path=entry['path']; loc=entry['local']
            require(path in new.SOURCES and path not in sources and entry['git_blob']==new.SOURCES[path], 'unexpected source entry')
            require(re.fullmatch(r'source-examples/[a-zA-Z0-9_.-]+\.lean',loc),'unsafe source location')
            source=z.read(prefix+'evidence/'+loc)
            require(new.git_blob(source)==new.SOURCES[path],'source blob differs')
            sources[path]=source
        require(set(sources)==set(new.SOURCES),'incomplete source census')
        rows=list(csv.DictReader(io.StringIO(z.read(prefix+'results/real-candidates.csv').decode())))
    by_decl={x['declaration']:x for x in rows}
    require(len(rows)==len(by_decl)==16,'wrong occurrence census')
    out=[]
    for branch,(stem,oid) in new.BRANCHES.items():
        path='reductions/'+stem+'.lean'; raw=sources[path]; text=raw.decode()
        starts=list(re.finditer(r'^def (H[1-4]) : Prop :=\n',text,re.M))
        require([m[1] for m in starts]==['H1','H2','H3','H4'],'unexpected source declaration shape')
        for m in starts:
            h=m[1]; declaration=new.decl(branch,h)
            body=re.split(r'^/--|^theorem main :',text[m.end():],maxsplit=1,flags=re.M)[0].strip()
            require(bool(body),'empty proposition')
            blob=sha(raw); source_digest=sha(body.encode()); occurrence=sha(wire(['lts.outcome-index.prototype.v0.4',REPO,REF,path,blob,declaration]))
            row=by_decl[declaration]
            require((row['path'],row['branch'],row['hypothesis'],row['occurrence_id'],row['source_digest'])==(path,branch.upper(),h,occurrence,source_digest),'retained occurrence mismatch')
            out.append(dict(id=occurrence,repository=REPO,frozen_ref=REF,path=path,git_blob=oid,blob_sha256=blob,declaration=declaration,source_digest=source_digest,branch=branch.upper(),hypothesis=h))
    groups=defaultdict(list)
    for r in out: groups[r['source_digest']].append(r['id'])
    require(sorted(map(len,groups.values()))==[1,1,1,1,4,4,4],'candidate group census differs')
    return out
