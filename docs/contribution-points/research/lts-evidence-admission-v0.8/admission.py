"""Bounded V0.8 fixture-only signed admission and nonposting replay.
No production trust roots, external network, database or writer. Signatures prove
fixture-key provenance, not mathematical truth or real source completeness.
"""
from collections import defaultdict
from datetime import datetime
from hashlib import sha256
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.exceptions import InvalidSignature
from v05_scoring import canonical,digest,strict_json,require,ident,integer,exact,curve,replacement_gate,equal_shares
from replay import credit_reconcile,FLAGS,CAT
import re

ROLES=('registry','ingress','checker','preservation','ownership','credit_inventory','pg','kv','policy')
MODE='synthetic-signed-v08'
OPEN='2026-12-04T00:00:00Z'; CLOSE='2026-12-07T00:00:00Z'
# Public-only fixture trust roots; produced by fixtures.py. No caller-supplied trust.
from trust import PUBLIC
MAX_BYTES=4_000_000; MAX_ROWS=4000

def timestamp(s):
    require(type(s) is str and re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ',s),'invalid UTC time')
    return datetime.fromisoformat(s.replace('Z','+00:00'))

def sha(s):
    require(type(s) is str and re.fullmatch(r'[0-9a-f]{64}',s),'invalid sha256');return s

def sorted_ids(xs,empty=True):
    require(type(xs) is list and (empty or xs) and all(type(x) is str for x in xs),'invalid IDs')
    for x in xs:ident(x)
    require(xs==sorted(set(xs)),'noncanonical or duplicate IDs');return xs

def verify(envelope, role):
    exact(envelope,'payload signature'); sig=envelope['signature'];require(type(sig) is str and re.fullmatch(r'[0-9a-f]{128}',sig),'invalid signature encoding')
    try:Ed25519PublicKey.from_public_bytes(bytes.fromhex(PUBLIC[role])).verify(bytes.fromhex(sig),b'LTS-V08:'+role.encode()+b':'+canonical(envelope['payload']))
    except InvalidSignature:raise ValueError('signature/role binding failure: '+role) from None
    return envelope['payload']

def parse(raw):
    require(type(raw) is bytes and len(raw)<=MAX_BYTES,'invalid or oversized input')
    try:return strict_json(raw)
    except (RecursionError,UnicodeDecodeError) as e:raise ValueError('invalid JSON') from e

def admit(raw,previous=None):
    """Return verified snapshot or raise; missing signed partitions are pending.
    Caller cannot supply a trusted previous projection: previous is raw signed
    snapshot bytes, revalidated. Only initial + one successor qualified.
    """
    doc=parse(raw);exact(doc,'root partitions'); r=verify(doc['root'],'coordinator')
    exact(r,'mode snapshot sequence previous opening closing extracted scopes commitments')
    require(r['mode']==MODE,'nonfixture mode prohibited');ident(r['snapshot']);integer(r['sequence'],1)
    require(r['sequence'] in (1,2),'only bounded two-cut replay supported')
    require(r['opening']==OPEN and timestamp(r['closing'])>timestamp(r['opening']) and timestamp(r['extracted'])>=timestamp(r['closing']),'invalid cut')
    scopes=sorted_ids(r['scopes'],False);require(len(scopes)<=MAX_ROWS,'scope bound')
    exact(r['commitments'],' '.join(ROLES))
    for h in r['commitments'].values():
        if h is not None:sha(h)
    if r['sequence']==1:require(r['previous'] is None and previous is None,'unexpected predecessor')
    else:
        require(previous is not None,'missing predecessor')
        old=admit(previous); require(old['root']['sequence']==1,'unsupported predecessor sequence')
        require(r['previous']==old['digest'] and r['snapshot']!=old['root']['snapshot'] and r['scopes']==old['root']['scopes'] and timestamp(r['closing'])>timestamp(old['root']['closing']) and timestamp(r['extracted'])>=timestamp(old['root']['extracted']),'predecessor/cut mismatch')
        require(all(old['coverage'][p]==set(scopes) for p in ROLES),'predecessor incomplete')
    require(type(doc['partitions']) is dict and set(doc['partitions'])<=set(ROLES),'unknown source partition')
    coverage={}; rows={}; missing=[]
    for role in ROLES:
        env=doc['partitions'].get(role)
        if env is None:
            coverage[role]=set();rows[role]=[];missing.append(role);continue
        require(r['commitments'][role]==digest(env),'manifest commitment mismatch: '+role)
        p=verify(env,role);exact(p,'mode snapshot opening closing extracted complete_scopes row_count rows')
        require(all(p[k]==r[k] for k in ('mode','snapshot','opening','closing','extracted')),'mixed source cuts')
        complete=sorted_ids(p['complete_scopes']);require(set(complete)<=set(scopes),'unknown coverage scope');coverage[role]=set(complete)
        require(type(p['rows']) is list and type(p['row_count']) is int and p['row_count']==len(p['rows'])<=MAX_ROWS,'row census mismatch')
        rows[role]=p['rows']
        for row in rows[role]:require(type(row) is dict and row.get('scope') in scopes,'out-of-scope record')
    if r['sequence']==2:
        # Bounded correction pilot: all non-checker records unchanged; checker
        # rows append only. No silent rewrites, scope expansion, credit mutation.
        require(all(coverage[p]==set(scopes) for p in ROLES),'successor incomplete')
        for role in ROLES:
            before={canonical(x) for x in old['rows'][role]};after={canonical(x) for x in rows[role]}
            require(before<=after if role=='checker' else before==after,'immutable predecessor history changed: '+role)
        old_checker=before_checker(old)
        for x in rows['checker']:
            if canonical(x) not in old_checker:
                require(x['revision']>1 and timestamp(x['recorded_at'])>=timestamp(old['root']['closing']),'retroactive or unsupported correction')
    return dict(root=r,digest=digest(doc['root']),coverage=coverage,rows=rows,missing=missing)

def before_checker(old):return {canonical(x) for x in old['rows']['checker']}

def index(rows,key):
    out={}
    for x in rows:
        k=key(x);require(k not in out or out[k]==x,'conflicting immutable row');out[k]=x
    return out

def preservation(row,ingress):
    exact(row,'scope work old_blob new_blob old_declarations new_declarations removed_evidence independent_benefit comparable_context context old_chars new_chars')
    require(row['old_blob']==ingress['old_blob'] and row['new_blob']==ingress['artifact'] and all(row[k]==ingress[k] for k in ('context','old_chars','new_chars')),'preservation rebound')
    require(type(row['independent_benefit']) is bool and type(row['comparable_context']) is bool,'invalid preservation facts')
    old=set(sorted_ids(row['old_declarations']));new=set(sorted_ids(row['new_declarations']))
    require(type(row['removed_evidence']) is list,'invalid removal list')
    rs=index(row['removed_evidence'],lambda x:x['declaration'])
    require(set(rs)<=old-new,'unbound removal evidence')
    for name,x in rs.items():
        exact(x,'declaration disposition evidence');require(x['disposition'] in ('retained_equivalent','verified_nonmaterial','lost','unknown'),'invalid removal status');sha(x['evidence'])
    reasons=[]
    if not row['independent_benefit']:reasons.append('benefit_unestablished')
    if not row['comparable_context']:reasons.append('noncomparable_context')
    if set(rs)!=old-new or any(x['disposition'] in ('lost','unknown') for x in rs.values()):reasons.append('functional_preservation_unresolved')
    return reasons

def replay(raw,previous=None):
    a=admit(raw,previous);r=a['root'];
    if previous is not None:replay(previous) # validate predecessor semantics, not just signatures
    rows=a['rows'];scopes=r['scopes']; cut=timestamp(r['closing']);opening=timestamp(r['opening'])
    reg=index(rows['registry'],lambda x:x['scope']);ing=index(rows['ingress'],lambda x:x['work']);by=defaultdict(list);mat=defaultdict(set);price=defaultdict(set)
    for s in scopes:
        for role in ('registry','ingress','checker','preservation'):
            if s not in a['coverage'][role]:mat[s].add('incomplete_'+role)
        for role in ('ownership','credit_inventory','pg','kv','policy'):
            if s not in a['coverage'][role]:price[s].add('incomplete_'+role)
        if s not in reg:mat[s].add('missing_registry')
    benefits=set()
    for s,x in reg.items():
        exact(x,'scope problem benefit kind category overlap_resolved opening_covered opening_polarity anchor best incumbent incumbent_blob context')
        ident(x['problem']);ident(x['benefit']);require(x['benefit'] not in benefits,'duplicate canonical benefit');benefits.add(x['benefit'])
        require(x['kind'] in CAT and x['category'] in CAT[x['kind']],'wrong category')
        require(type(x['overlap_resolved']) is bool and type(x['opening_covered']) is bool,'invalid registry state')
        sha(x['context'])
        require(x['opening_polarity'] in (('proof','disproof') if x['category']=='A01' else ('effect',)) if x['opening_covered'] else x['opening_polarity'] is None,'invalid opening polarity')
        if not x['overlap_resolved']:mat[s].add('overlap_unresolved')
        if x['kind']=='length':
            for k in ('anchor','best','incumbent'):integer(x[k],1)
            require(x['best']<=min(x['anchor'],x['incumbent']) and not x['opening_covered'],'inconsistent opening frontier');sha(x['incumbent_blob'])
        else:require(all(x[k] is None for k in ('anchor','best','incumbent','incumbent_blob')),'unexpected measurement')
    # Authenticated global admission order, not file or merge order.
    ordinal={}; receipt_ids=set(); origins=set()
    for w,x in ing.items():
        exact(x,'scope work origin_work receipt ordinal admitted_at artifact old_blob old_chars new_chars sources context polarity')
        ident(w);ident(x['origin_work']);origin=(x['scope'],x['origin_work']);require(origin not in origins,'duplicate origin within canonical benefit');origins.add(origin);ident(x['receipt']);require(x['receipt'] not in receipt_ids,'receipt rebound');receipt_ids.add(x['receipt']);integer(x['ordinal'],1)
        require(x['ordinal'] not in ordinal,'ambiguous common order');ordinal[x['ordinal']]=x
        require(opening<=timestamp(x['admitted_at'])<cut,'ingress outside interval');sha(x['artifact']);sha(x['context']);sorted_ids(x['sources']);require(w not in x['sources'],'self dependency')
        if x['old_blob'] is not None:sha(x['old_blob']);integer(x['old_chars'],1);integer(x['new_chars'],1)
        else:require(x['old_chars'] is None and x['new_chars'] is None,'unbound measurements')
        if x['scope'] in reg:
            g=reg[x['scope']];require((x['old_blob'] is not None)==(g['kind']=='length'),'measurement type mismatch');require(x['context']==g['context'],'ingress context mismatch');require(x['polarity'] in (('proof','disproof') if g['category']=='A01' else ('effect',)) if g['kind']=='outcome' else x['polarity'] is None,'invalid outcome polarity')
        by[x['scope']].append(x)
    ordered=sorted(ing.values(),key=lambda x:x['ordinal']);require(all(timestamp(x['admitted_at'])<=timestamp(y['admitted_at']) for x,y in zip(ordered,ordered[1:])),'contradictory admission order')
    checks=defaultdict(list); history={}; own=index(rows['ownership'],lambda x:x['work']); pres=index(rows['preservation'],lambda x:x['work']); effective={}
    for x in rows['checker']:
        exact(x,'scope work receipt artifact revision supersedes verdict verified_at recorded_at context landing_ordinal landed_at')
        integer(x['revision'],1);sha(x['context']);sha(x['artifact'])
        if x['work'] not in ing:
            require(x['scope'] not in a['coverage']['ingress'],'orphan checker receipt');continue
        i=ing[x['work']];require(all(x[k]==i[k] for k in ('scope','receipt','artifact','context')),'checker rebound')
        require(x['verdict'] in ('accepted','withdrawn','excluded'),'invalid verdict')
        require(timestamp(i['admitted_at'])<=timestamp(x['verified_at'])<=timestamp(x['recorded_at'])<cut,'invalid verification chronology')
        if x['verdict']=='excluded':require(x['landed_at'] is None and x['landing_ordinal'] is None,'excluded work cannot claim landing')
        else:
            integer(x['landing_ordinal'],1);require(timestamp(x['verified_at'])<=timestamp(x['landed_at'])<=timestamp(x['recorded_at']),'invalid landing chronology')
        checks[x['work']].append(x)
    for w,rs in checks.items():
        rr=sorted(index(rs,lambda x:x['revision']).values(),key=lambda x:x['revision']);prev=None
        for i,x in enumerate(rr,1):
            require(x['revision']==i and x['supersedes']==(None if prev is None else digest(prev)),'correction chain broken')
            if prev:require(timestamp(x['recorded_at'])>timestamp(prev['recorded_at']) and x['verified_at']==prev['verified_at'] and all(x[k]==prev[k] for k in ('context','landed_at','landing_ordinal')),'correction rebind or chronology')
            prev=x
        effective[w]=prev;history[w]=rr
    landed=[c for c in effective.values() if c['landing_ordinal'] is not None]
    require(len({c['landing_ordinal'] for c in landed})==len(landed),'ambiguous landing order')
    landed.sort(key=lambda c:c['landing_ordinal']);require(all(timestamp(a['landed_at'])<=timestamp(b['landed_at']) for a,b in zip(landed,landed[1:])),'contradictory landing order')
    for w,x in own.items():
        exact(x,'scope work beneficiaries artifact');sorted_ids(x['beneficiaries'],False);sha(x['artifact'])
        if w not in ing:require(x['scope'] not in a['coverage']['ingress'],'ownership orphan');continue
        require(x['scope']==ing[w]['scope'] and x['artifact']==ing[w]['artifact'],'ownership rebound')
    for w,x in pres.items():
        if w not in ing:require(x['scope'] not in a['coverage']['ingress'],'preservation orphan');continue
        require(x['scope']==ing[w]['scope'],'preservation scope rebound');preservation(x,ing[w])
    # Verify measured accepted chain independently of price. Opening low-water
    # truth is a signed fixture registry fact; actual historical completeness
    # must come from the production source adapter, not this assertion.
    for s,g in reg.items():
        ws=sorted(by[s],key=lambda i:i['ordinal'])
        if g['kind']=='length':
            inc=g['incumbent'];blob=g['incumbent_blob']
            if any(effective.get(i['work'],{}).get('verdict')!='accepted' for i in ws):mat[s].add('unresolved_incumbent_chain');continue
            landing_ws=sorted(ws,key=lambda i:effective[i['work']]['landing_ordinal'])
            if landing_ws!=ws:price[s].add('admission_landing_priority_unresolved')
            for i in landing_ws:
                if i['old_chars']!=inc or i['old_blob']!=blob or not replacement_gate(inc,i['new_chars']):mat[s].add('incumbent_chain_or_gate_mismatch');break
                inc=i['new_chars'];blob=i['artifact']
        else:
            polarities={i['polarity'] for i in ws if effective.get(i['work'],{}).get('verdict')=='accepted'}
            if g['opening_covered']:polarities.add(g['opening_polarity'])
            if len(polarities)>1:mat[s].add('contradictory_outcome')
    # Evidence status does not depend on rates, ownership or credit completeness.
    work_status={}; verified_times={}
    for i in ordered:
        w=i['work'];s=i['scope'];reason=set(mat[s]);c=effective.get(w)
        if c is None:reason.add('missing_checker_receipt')
        elif c['verdict']!='accepted':reason.add('checker_'+c['verdict'])
        p=pres.get(w)
        if p is None:reason.add('missing_benefit_evidence')
        else:reason.update(preservation(p,i))
        for parent in i['sources']:
            if parent not in ing or parent not in work_status or work_status[parent]['state']!='verified_fixture':reason.add('unverified_or_nonprior_source')
            else:
                available=[v for v in history[parent] if timestamp(v['recorded_at'])<=timestamp(i['admitted_at'])]
                if not available or available[-1]['verdict']!='accepted' or verified_times[parent]>timestamp(i['admitted_at']):reason.add('source_not_verified_before_use')
        work_status[w]=dict(scope=s,state='pending' if reason else 'verified_fixture',reasons=sorted(reason),checker_revision=None if c is None else c['revision'])
        if not reason:verified_times[w]=timestamp(c['verified_at'])
    # Global rule per category, not per work or beneficiary. E01 uses frozen curve.
    policy=index(rows['policy'],lambda x:x['scope']);rates={}
    for s,x in policy.items():
        exact(x,'scope version category rate');require(x['version']=='experimental-fixture-v08','unknown fixture policy');
        if s not in reg:require(s not in a['coverage']['registry'],'orphan policy');continue
        require(x['category']==reg[s]['category'],'policy category mismatch');v=x['rate'];require(v is None or type(v) is int and v in (50,300,1000,2000),'invalid rate');require(x['category']!='E01' or v is None,'E01 rate override')
        # Distinguish missing/unpriced category from a numeric one, reject disagreement.
        require(x['category'] not in rates or rates[x['category']]==v,'per-scope rate override');rates[x['category']]=v
    stores=[]
    for st in ('pg','kv'):
        stores.append(dict(store=st,cut=r['closing'],complete=True,rows=rows[st]))
    credit_reasons,legacy,observed=credit_reconcile({s:{} for s in scopes},r['closing'],stores,rows['credit_inventory'])
    for s in scopes:price[s].update(credit_reasons[s])
    # Preserved credit is only reconciled where all credit source scopes covered.
    legacy=[x for x in legacy if all(x['scope'] in a['coverage'][z] for z in ('pg','kv','credit_inventory'))]
    result=[];totals={};scope_reasons={}
    for s in scopes:
        q=set(mat[s])|price[s];x=reg.get(s);ws=sorted(by[s],key=lambda i:i['ordinal']);staged=[]
        if any(work_status[i['work']]['state']!='verified_fixture' for i in ws):q.add('unresolved_work_history')
        if any(i['work'] not in own for i in ws):q.add('missing_ownership')
        if s not in policy:q.add('missing_policy')
        if x is not None and not q:
            if x['kind']=='outcome':
                covered=x['opening_covered'];rate=rates.get(x['category'])
                for i in ws:
                    if not covered and rate is None:q.add('unpriced_outcome');break
                    staged.append((i,0 if covered else rate));covered=True
            else:
                anchor,best,inc=(x[z] for z in ('anchor','best','incumbent'));v=curve(anchor,best,family='E01')
                if v is None:q.add('unpriced_opening_exceptional')
                for i in ws:
                    if q:break
                    if i['old_chars']!=inc or not replacement_gate(inc,i['new_chars']):q.add('incumbent_chain_or_gate_mismatch');break
                    inc=i['new_chars'];best=min(best,inc);nv=curve(anchor,best,family='E01')
                    if nv is None:q.add('unpriced_exceptional');break
                    staged.append((i,nv-v));v=nv
            if any(0<amt<len(own[i['work']]['beneficiaries']) for i,amt in staged):q.add('ownership_granularity')
        scope_reasons[s]=sorted(q);totals[s]=None if q else sum(amt for _,amt in staged)
        amounts={i['work']:amt for i,amt in staged}
        for i in ws:
            w=i['work'];amount=None if q else amounts[w]
            result.append(dict(work=w,scope=s,evidence=work_status[w],hypothetical_minor=amount,allocation=None if amount is None else equal_shares(amount,own[w]['beneficiaries']),pricing_reasons=sorted(q),**FLAGS))
    return dict(mode=MODE,snapshot_digest=a['digest'],missing_partitions=a['missing'],scope_totals_minor=totals,scope_reasons=scope_reasons,works=sorted(result,key=lambda x:x['work']),preserved_legacy=legacy,retained_credit_observations=observed,complete_hypothetical_total_minor=None if any(v is None for v in totals.values()) else sum(totals.values()),**FLAGS)
