"""Nonposting arithmetic research. Not an evidence verifier or award writer.
Only the bundled, digest-pinned synthetic fixtures are evaluated as scenarios by
run.py. All historical quotes are conditional; no real entitlement is decided.
"""
from dataclasses import dataclass
from collections import defaultdict
from hashlib import sha256
import json
import re

BANDS = (50, 300, 1000, 2000)
# Existing candidate E01 curve; E02 thresholds from frozen automated policy.
E01 = ((20,500),(20,1500),(20,3500),(20,6000))
E02 = ((60,500),(600,1000),(3600,2000),(14400,3000))
CANDIDATE_MATH = frozenset(('A01','A03','A04','A06','C02','C07'))
ID = re.compile(r'[a-zA-Z0-9_.:-]{1,160}\Z')

def require(ok, msg):
    if not ok: raise ValueError(msg)

def integer(x, minimum=0):
    require(type(x) is int and x >= minimum, 'invalid integer')
    return x

def ident(x):
    require(type(x) is str and ID.fullmatch(x) is not None, 'invalid ID')
    return x

def exact(x, fields):
    require(type(x) is dict and set(x)==set(fields.split()), 'unexpected fields')

def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()

def digest(x): return sha256(canonical(x)).hexdigest()

def strict_json(raw):
    def pairs(xs):
        d={}
        for k,v in xs:
            require(k not in d,'duplicate JSON key')
            d[k]=v
        return d
    def bad(x): raise ValueError('nonfinite JSON value')
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad)

def replacement_gate(old, new):
    integer(old,1); integer(new,1)
    return old-new >= 20 and new*100 <= old*95

def curve(anchor, best, *, family, exceptional_rate=None):
    """Cumulative value of ONE fixed comparison scope, not per-submission price.
    E02 uses the prior research cumulative variant, NOT current last-released
    production rule. Exceptional rates are only synthetic sensitivity parameters.
    """
    integer(anchor,1); integer(best,0)
    require(family in ('E01','E02'),'unknown curve family')
    if family=='E01': integer(best,1)
    if exceptional_rate is not None: integer(exceptional_rate,1)
    saved=max(anchor-best,0)
    thresholds=E01 if family=='E01' else E02
    abs_boundary,bps,step=(20,8000,1) if family=='E01' else (72000,5000,14400)
    boundary=max(abs_boundary,(anchor*bps+9999)//10000)
    if saved>=boundary:
        return None if exceptional_rate is None else 2000+(1+(saved-boundary)//step)*exceptional_rate
    return max((amount for (n,p),amount in zip(thresholds,BANDS) if saved>=n and saved*10000>=anchor*p),default=0)

def equal_shares(amount, beneficiaries):
    integer(amount);require(type(beneficiaries) is list and beneficiaries,'empty ownership')
    ids=[ident(x) for x in beneficiaries]
    require(len(ids)==len(set(ids)),'duplicate owner')
    # Use canonical IDs, not usernames or mutable display names. Hold when
    # positive award would produce zero shares, per previous accounting pilot.
    require(amount==0 or amount>=len(ids),'below allocation granularity')
    q,r=divmod(amount,len(ids))
    return {x:q+(i<r) for i,x in enumerate(sorted(ids))}

FLAGS={'earned':False,'issuance_enabled':False,'posting_authorized':False,'actual_awards':0}

def result(event, status, amount=None, **extra):
    return {'event':event['id'],'scope':event['scope'],'category':event['category'],'ordinal':event['ordinal'],
            'status':status,'hypothetical_minor':amount,'entitlement_minor':None,**FLAGS,**extra}

def simulate(registry,events,categories,*,experimental_exceptional=False):
    """Only synthetic predeclared facts. All scope conflicts fail closed.
    This function assumes its registry/event sources are externally established;
    it does not verify real signatures, mathematical independence, chronology,
    policy authority or ownership. CLI binds its fixture inputs to exact hashes.
    """
    require(type(experimental_exceptional) is bool,'invalid scenario switch')
    require(type(registry) is list and type(events) is list,'invalid inputs')
    scopes={}; aliases=set()
    for s in registry:
        exact(s,'id problem family categories effect_key opening opening_polarity band anchor best workload')
        k=ident(s['id']);ident(s['problem']);e=ident(s['effect_key'])
        require(k not in scopes and e not in aliases,'duplicate canonical effect')
        aliases.add(e); scopes[k]=s
        cats=s['categories'];require(type(cats) is list and cats and len(cats)==len(set(cats)) and all(c in categories for c in cats),'unregistered category')
        require(type(s['opening']) is bool,'unknown prior coverage')
        f=s['family']
        if f=='OUTCOME':
            require(all(categories[c]=='OUTCOME' for c in cats),'wrong template')
            require(s['band'] is None or (type(s['band']) is int and s['band'] in BANDS),'invalid fixture class rate')
            require(s['opening_polarity'] in (('proof','disproof') if 'A01' in cats else ('effect',)) if s['opening'] else s['opening_polarity'] is None,'unresolved opening polarity')
            require(all(s[x] is None for x in ('anchor','best','workload')),'unexpected measurement')
        else:
            require(f in ('E01','E02') and cats==[f] and s['band'] is None and not s['opening'] and s['opening_polarity'] is None,'wrong measured contract')
            a=integer(s['anchor'],1); b=integer(s['best'],1 if f=='E01' else 0)
            require(b<=a,'invalid historical best')
            require(s['workload'] is None if f=='E01' else bool(ident(s['workload'])),'wrong workload')
    byscope=defaultdict(list); seen={}; ordinals={}
    for ev in events:
        exact(ev,'id scope ordinal category polarity measurement workload status beneficiaries')
        k=ident(ev['id']); ident(ev['scope']);integer(ev['ordinal'],1)
        require(ev['scope'] in scopes,'unregistered scope');s=scopes[ev['scope']]
        require(ev['category'] in s['categories'],'unregistered category alias')
        require(ev['status'] in ('verified-fixture','unresolved-fixture'),'invalid fixture status')
        if s['family']=='OUTCOME':
            require(ev['polarity'] in ('proof','disproof','effect') and ev['measurement'] is None and ev['workload'] is None,'invalid outcome')
            # Non-resolution outcomes cannot mint extra proof/disproof events.
            require(ev['polarity'] in ('proof','disproof') if 'A01' in s['categories'] else ev['polarity']=='effect','invalid polarity for route')
        else:
            require(ev['polarity'] is None,'unexpected polarity')
            if s['family']=='E01':
                integer(ev['measurement'],1);require(ev['workload'] is None,'unexpected workload')
            else:
                require(ev['workload']==s['workload'],'noncomparable workload')
                m=ev['measurement'];require(type(m) is list and len(m)==3,'need 3 repeats')
                for pair in m:
                    require(type(pair) is list and len(pair)==2,'need matched pair')
                    require(integer(pair[0],1)==s['anchor'],'changed anchor workload')
                    integer(pair[1])
        equal_shares(0,ev['beneficiaries'])
        if k in seen:
            require(seen[k]==ev,'conflicting event replay');continue
        require(ev['ordinal'] not in ordinals,'ambiguous chronology')
        seen[k]=ev;ordinals[ev['ordinal']]=k;byscope[ev['scope']].append(ev)
    out=[]
    for key,rows in sorted(byscope.items()):
        s=scopes[key];rows=sorted(rows,key=lambda x:x['ordinal']);f=s['family']
        # A missing earlier fact can change marginal attribution. Hold entire
        # affected scope. No guessed ordering, no partial settlement.
        if any(e['status']!='verified-fixture' for e in rows) or (f=='OUTCOME' and len({e['polarity'] for e in rows}|({s['opening_polarity']} if s['opening'] else set()))>1):
            out.extend(result(e,'pending_scope_evidence') for e in rows);continue
        if f=='OUTCOME':
            if s['band'] is None:
                out.extend(result(e,'pending_calibrated_class_rate') for e in rows);continue
            covered=s['opening']
            for e in rows:
                amt=0 if covered else s['band']
                try: shares=equal_shares(amt,e['beneficiaries'])
                except ValueError:
                    out.extend(result(x,'pending_ownership_granularity') for x in rows);break
                out.append(result(e,'no_new_same_effect' if covered else 'hypothetical_fixture',amt,allocation=shares));covered=True
            continue
        rate=(1 if f=='E01' else 500) if experimental_exceptional else None
        best=s['best'];current=curve(s['anchor'],best,family=f,exceptional_rate=rate)
        staged=[];hold=None
        if current is None: hold='pending_opening_exceptional_rule'
        else:
            for e in rows:
                # E02 proposed conservative research screen uses the worst of
                # three matched candidate observations; no negative regressions.
                # This is NOT a claimed port of the repository evaluator.
                m=e['measurement'] if f=='E01' else max(p[1] for p in e['measurement'])
                if f=='E01' and not replacement_gate(best,m):
                    staged.append(result(e,'no_qualifying_length_replacement',0,previous_best=best,best=best));continue
                if f=='E02' and m>=best:
                    staged.append(result(e,'no_new_measured_improvement',0,previous_best=best,best=best));continue
                new=min(best,m);v=curve(s['anchor'],new,family=f,exceptional_rate=rate)
                if v is None:hold='pending_exceptional_rate';break
                require(v>=current,'nonmonotone curve')
                delta=v-current
                try: shares=equal_shares(delta,e['beneficiaries'])
                except ValueError:hold='pending_ownership_granularity';break
                staged.append(result(e,'hypothetical_fixture' if delta else 'no_new_threshold',delta,previous_best=best,best=new,cumulative_minor=v,allocation=shares))
                best=new;current=v
        out.extend([result(e,hold) for e in rows] if hold else staged)
    out.sort(key=lambda x:x['ordinal'])
    return out
