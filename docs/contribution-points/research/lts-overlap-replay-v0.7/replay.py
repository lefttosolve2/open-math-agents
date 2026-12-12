"""V0.7 deterministic NONPOSTING fixture replay. No production trust or writer.
Registry, evidence gates, order and credit expectations are synthetic oracle facts.
A real authority adapter is intentionally absent. Do not treat caller claims as facts.
"""
from collections import defaultdict, Counter, deque
from copy import deepcopy
from v05_scoring import require, integer, ident, exact, canonical, digest, equal_shares, replacement_gate, curve

FLAGS=dict(entitlement_minor=None, earned=False, issuance_enabled=False, posting_authorized=False, actual_awards=0)
GATES=frozenset(('checked_artifact','comparison_complete','effect_registry_complete','order_complete','history_complete','ownership_complete','legacy_coverage_complete','benefit_verified'))
STORES=('pg','kv')
CAT={'outcome':{'A01','A03','A04','A05','A06','C02','C07'}, 'length':{'E01'}}


def unique(rows, key):
    out={}
    for r in rows:
        k=key(r)
        require(k not in out or out[k]==r, 'conflicting immutable identity')
        out[k]=r
    return out


def credit_reconcile(registry, cut, sources, expected):
    """Two-store logical commitment census: compare, never mutate or net.
    Synthetic authoritative inventory gives expected stores for each obligation.
    A real export MUST independently establish that inventory and completeness.
    """
    require(type(sources) is list and type(expected) is list, 'invalid credit census')
    observed={}; reasons=defaultdict(set); preserved=[]; conflicts=set(); common_cut=True; observations={}
    for s in sources:
        exact(s,'store cut complete rows')
        st=s['store'];require(st in STORES and st not in observed,'duplicate or unknown store')
        require(type(s['complete']) is bool and type(s['rows']) is list,'invalid store envelope')
        observed[st]={}
        if s['cut']!=cut or not s['complete']:
            common_cut=False
            for k in registry: reasons[k].add('credit_cut_or_partition_incomplete')
        for r in s['rows']:
            exact(r,'id scope owner amount state purpose')
            ident(r['id']);ident(r['owner']);integer(r['amount'],1)
            require(r['scope'] in registry and r['state'] in ('settled','held','outstanding','reversed') and r['purpose'] in ('distinct','same','unknown'),'invalid obligation row')
            k=r['id'];observations[(st,canonical(r))]=dict(store=st,cut=s['cut'],complete=s['complete'],record=deepcopy(r));prev=observed[st].get(k)
            if prev is not None and prev!=r:
                reasons[r['scope']].add('conflicting_store_row');reasons[prev['scope']].add('conflicting_store_row');conflicts.add(k)
                # Canonical representative for deterministic diagnostics only.
                observed[st][k]=min((prev,r),key=canonical)
            else: observed[st][k]=r
    if set(observed)!=set(STORES):
        common_cut=False
        for k in registry:reasons[k].add('missing_credit_store')
    inventory=unique(expected,lambda r:r['id'])
    for oid,r in sorted(inventory.items()):
        exact(r,'id scope stores');ident(oid);require(r['scope'] in registry,'unknown credit scope')
        stores=r['stores'];require(type(stores) is list and stores and set(stores)<=set(STORES) and len(set(stores))==len(stores),'invalid expected store set')
        found={st:rr[oid] for st,rr in observed.items() if oid in rr}
        if set(found)!=set(stores):reasons[r['scope']].add('credit_inventory_mismatch')
        vals=list(found.values())
        if oid in conflicts or not vals or any(x!=vals[0] or x['scope']!=r['scope'] for x in vals):
            reasons[r['scope']].add('credit_payload_mismatch')
            for x in vals:reasons[x['scope']].add('credit_payload_mismatch')
        elif set(found)==set(stores):
            if common_cut:preserved.append(deepcopy(vals[0]))
            # Even a settled same-purpose obligation requires a policy mapping,
            # not subtraction of a legacy amount from a new economic curve.
            if vals[0]['purpose']!='distinct':reasons[r['scope']].add('prior_purpose_unreconciled')
    for st,rows in observed.items():
        for oid,r in rows.items():
            if oid not in inventory:reasons[r['scope']].add('unexpected_credit_obligation')
            elif st not in inventory[oid]['stores'] or r['scope']!=inventory[oid]['scope']:
                reasons[r['scope']].add('credit_inventory_mismatch')
                reasons[inventory[oid]['scope']].add('credit_inventory_mismatch')
    return reasons,preserved,[observations[k] for k in sorted(observations)]


def fixture_replay(doc):
    """Synthetic scenarios only. Amounts are cents-of-a-point (minor units).
    Predeclared scope IDs are aliases of independently established BENEFITS,
    not of filenames, categories, or mathematical statements alone.
    Possible-overlap edges with unknown resolution hold both affected scopes;
    they are not equivalence relations. No transitive equality heuristic.
    """
    exact(doc,'mode cut scopes events possible_overlap credit_sources credit_inventory')
    require(doc['mode']=='synthetic-fixture-v07','historical/production admission unavailable')
    cut=ident(doc['cut'])
    for f in ('scopes','events','possible_overlap'):require(type(doc[f]) is list,'invalid sequence')
    scopes=unique(doc['scopes'],lambda s:s['id']); aliases={}; benefit_keys=set(); reasons=defaultdict(set); deps=defaultdict(set)
    for k,s in sorted(scopes.items()):
        exact(s,'id problem benefit_key kind aliases categories gates deps opening')
        ident(k);ident(s['problem']);b=ident(s['benefit_key']);require(b not in benefit_keys,'duplicate canonical benefit');benefit_keys.add(b)
        kind=s['kind'];require(kind in CAT,'invalid scope kind')
        cats=s['categories'];require(type(cats) is list and cats and set(cats)<=CAT[kind] and len(set(cats))==len(cats),'invalid category aliases')
        require(type(s['aliases']) is list and s['aliases'],'no alias')
        for a in s['aliases']:
            ident(a);require(a not in aliases,'ambiguous alias');aliases[a]=k
        gs=s['gates'];require(type(gs) is dict and set(gs)<=GATES and all(type(v) is bool for v in gs.values()),'invalid evidence gates')
        for g in GATES:
            if gs.get(g) is not True: reasons[k].add('unresolved_'+g)
        require(type(s['deps']) is list,'invalid dependency list')
        parents=set()
        for d in s['deps']:
            exact(d,'scope work');p=d['scope'];ident(d['work'])
            require(p in scopes and p!=k and p not in parents,'unknown/self/duplicate dependency');parents.add(p);deps[p].add(k)
        op=s['opening']
        if kind=='outcome':
            exact(op,'covered rate polarity')
            require(type(op['covered']) is bool or op['covered'] is None,'invalid opening coverage')
            require(op['rate'] in (None,50,300,1000,2000) and (op['rate'] is None or type(op['rate']) is int),'invalid fixture policy band')
            require(op['polarity'] in (None,'proof','disproof','effect'),'invalid opening polarity')
            require(op['covered'] is not False or op['polarity'] is None,'uncovered opening with polarity')
            require(op['covered'] is not True or op['polarity'] is not None,'covered opening without polarity')
            require(op['polarity'] is None or (op['polarity'] in ('proof','disproof') if 'A01' in cats else op['polarity']=='effect'),'wrong opening polarity')
            if op['covered'] is None:reasons[k].add('unknown_opening_coverage')
        else:
            exact(op,'anchor best incumbent')
            if any(v is None for v in op.values()):reasons[k].add('unknown_opening_frontier')
            else:
                a,b,i=(integer(op[z],1) for z in ('anchor','best','incumbent'));require(b<=min(a,i),'inconsistent opening frontier')
    # Reject cycles, then propagate only explicit evidence dependencies.
    indeg={k:len(s['deps']) for k,s in scopes.items()}; ready=deque(sorted(k for k in scopes if indeg[k]==0)); top=[]
    while ready:
        k=ready.popleft();top.append(k)
        for d in sorted(deps[k]):
            indeg[d]-=1
            if indeg[d]==0:ready.append(d)
    require(len(top)==len(scopes),'cyclic evidence dependency')
    cr,preserved,credit_observations=credit_reconcile(scopes,cut,doc['credit_sources'],doc['credit_inventory'])
    for k,v in cr.items():reasons[k]|=v
    edges=set()
    for e in doc['possible_overlap']:
        exact(e,'left right evidence');l,r=e['left'],e['right'];ident(e['evidence']);require(l in scopes and r in scopes and l!=r,'bad overlap reference')
        edges.add(tuple(sorted((l,r))))
        reasons[l].add('unresolved_possible_overlap');reasons[r].add('unresolved_possible_overlap')
    groups=defaultdict(list); receipts={}; effect_work={}; ordinals=defaultdict(dict)
    for e in doc['events']:
        exact(e,'id receipt work alias ordinal category disposition beneficiaries polarity old new')
        ident(e['id']);ident(e['receipt']);ident(e['work']);require(e['work']!='opening','reserved work ID');integer(e['ordinal'],1)
        a=e['alias'];require(a in aliases,'unknown event alias');k=aliases[a];s=scopes[k];require(e['category'] in s['categories'],'wrong category')
        require(e['disposition'] in ('verified','unresolved','excluded'),'invalid fixture disposition')
        ids=e['beneficiaries'];require(type(ids) is list and ids==sorted(set(ids)) and ids,'ownership must use canonical sorted unique IDs');equal_shares(0,ids)
        if s['kind']=='outcome':
            require(e['old'] is None and e['new'] is None,'measurement on outcome')
            require(e['polarity'] in (('proof','disproof') if 'A01' in s['categories'] else ('effect',)),'wrong polarity')
        else:
            require(e['polarity'] is None,'unexpected polarity');integer(e['old'],1);integer(e['new'],1)
        # One observation ID can retry byte-identically, never mutate.
        if e['id'] in receipts:
            require(receipts[e['id']]==e,'conflicting event retry');continue
        receipts[e['id']]=e
        # Work identity is canonical within effect; alias or category changes
        # alone cannot mint another marginal contribution. Receipt keys must
        # bind to the same canonical work/scope and semantic event contents.
        core={x:v for x,v in e.items() if x not in ('id','alias','category','receipt')}
        wkey=(k,e['work'])
        if wkey in effect_work:
            old=effect_work[wkey]
            if old['core']!=core:reasons[k].add('conflicting_work_observations')
            old['events'].append(e)
        else:
            effect_work[wkey]={'core':core,'events':[e]}
    # Distinct effects can originate from one work only if predeclared as distinct.
    # An exact per-effect receipt may not bind two different work/scope pairs.
    bound={}
    for (k,w),obj in sorted(effect_work.items()):
        for e in obj['events']:
            rid=e['receipt'];old=bound.get(rid)
            if old is not None and old!=(k,w):
                reasons[k].add('receipt_binding_conflict');reasons[old[0]].add('receipt_binding_conflict')
            bound[rid]=(k,w)
        rep=min(obj['events'],key=lambda x:x['id']) # only reporting; never priority
        groups[k].append((rep,obj['events']))
        o=rep['ordinal']
        if o in ordinals[k] and ordinals[k][o]!=w:reasons[k].add('ambiguous_priority')
        ordinals[k][o]=w
        if rep['disposition']=='unresolved':reasons[k].add('unresolved_earlier_or_competing_work')
    results=[]; totals={}; state={}; source_orders={}
    for k in top:
        s=scopes[k]; op=s['opening']; rows=sorted(groups[k],key=lambda pair:(pair[0]['ordinal'],pair[0]['work']))
        # Dependency here refers to a certified usable effect, not payment.
        # Conservative pilot: unresolved upstream replay may require separate
        # evidence certification to avoid overblocking, deferred in V0.7.
        for d in s['deps']:
            p,w=d['scope'],d['work']
            if state.get(p)!='complete':reasons[k].add('upstream_evidence_pending')
            t=source_orders.get((p,w))
            if t is None:reasons[k].add('upstream_exact_work_not_verified')
            elif any(e['disposition']=='verified' and e['ordinal']<=t for e,_ in rows):reasons[k].add('upstream_work_not_prior')
        staged=[]; total=0
        if not reasons[k]:
            if s['kind']=='outcome':
                covered=op['covered'];pol=op['polarity'];rate=op['rate']
                if rate is None and any(e['disposition']=='verified' for e,_ in rows) and not covered:reasons[k].add('unpriced_outcome')
                for e,obs in rows:
                    if reasons[k]:break
                    if e['disposition']=='excluded':amt=0;status='fixture_excluded'
                    elif covered and e['polarity']!=pol:reasons[k].add('contradictory_outcome');break
                    elif covered:amt=0;status='fixture_same_effect_already_covered'
                    else:amt=rate;status='fixture_increment';covered=True;pol=e['polarity']
                    staged.append((e,obs,amt,status,None,None))
                # Presence of excluded work alone is not evidence that the effect exists.
                supported=covered is True
            else:
                a,b,i=(op[z] for z in ('anchor','best','incumbent'));start=curve(a,b,family='E01');v=start;supported=True
                if start is None:reasons[k].add('unpriced_opening_exceptional')
                for e,obs in rows:
                    if reasons[k]:break
                    if e['disposition']=='excluded':staged.append((e,obs,0,'fixture_excluded',b,b));continue
                    if e['old']!=i or not replacement_gate(i,e['new']):reasons[k].add('incumbent_chain_or_gate_mismatch');break
                    i=e['new'];nb=min(b,i);nv=curve(a,nb,family='E01')
                    if nv is None:reasons[k].add('unpriced_exceptional');break
                    amt=nv-v;require(amt>=0,'nonmonotone valuation')
                    staged.append((e,obs,amt,'fixture_increment' if amt else 'fixture_no_new_priced_frontier',b,nb));b,v=nb,nv
                if not reasons[k]:require(sum(x[2] for x in staged)==v-start,'nonconserved frontier')
            if not reasons[k]:
                for e,obs,amt,status,b,nb in staged:
                    if 0<amt<len(e['beneficiaries']):reasons[k].add('ownership_granularity');break
        if reasons[k]:
            state[k]='pending';totals[k]=None
            for e,obs in rows:results.append(dict(scope=k,work=e['work'],observation_ids=sorted(x['id'] for x in obs),status='pending_fixture',reasons=sorted(reasons[k]),hypothetical_minor=None,allocation=None,**FLAGS))
        else:
            state[k]='complete' if supported else 'no_supported_effect'
            if s['kind']=='outcome' and op['covered'] is True:source_orders[k,'opening']=0
            for e,obs,amt,status,b,nb in staged:
                if e['disposition']=='verified':source_orders[k,e['work']]=e['ordinal']
                allocation=equal_shares(amt,e['beneficiaries']);require(sum(allocation.values())==amt,'nonconserved ownership');total+=amt
                results.append(dict(scope=k,work=e['work'],observation_ids=sorted(x['id'] for x in obs),status=status,reasons=[],hypothetical_minor=amt,allocation=allocation,previous_best=b,new_best=nb,**FLAGS))
            totals[k]=total
    return dict(mode='synthetic-only',scope_totals_minor=totals,scope_states=state,scope_reasons={k:sorted(reasons[k]) for k in sorted(scopes)},results=sorted(results,key=lambda r:(r['scope'],r['work'])),preserved_legacy=preserved,retained_credit_observations=credit_observations,
                # Do not publish a partial sum as a total potential award.
                complete_hypothetical_total_minor=None if any(v is None for v in totals.values()) else sum(totals.values()),
                pending_scope_count=sum(v is None for v in totals.values()),**FLAGS)
