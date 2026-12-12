"""Public synthetic fixtures. They do not assert anything about real LTS problems."""
from impact import digest, Registry, sign_test_receipt
KEY = b'public-research-fixture-key-never-production'
ISSUER = 'fixture-verifier'


def pin(x): return digest(['fixture', x])


def scope(sid, target, milestones=0, root=False, *, opening=0, closed=None, root_implies=True, aliases=True):
    us = [pin(f'{sid}:milestone:{i}') for i in range(milestones)]
    rt = pin(f'{sid}:root') if root else None
    prior = us[:opening] + ([rt] if closed else [])
    claims = [{'claim': pin(f'{sid}:m{i}'), 'coverage': [u], 'polarity': None} for i,u in enumerate(us)]
    if aliases and us:
        claims.append({'claim': pin(f'{sid}:alias-m0'), 'coverage': [us[0]], 'polarity': None})
    if root:
        claims.append({'claim': pin(f'{sid}:proof'), 'coverage': ([*us,rt] if root_implies else [rt]), 'polarity':'proof'})
        claims.append({'claim': pin(f'{sid}:proof-alias'), 'coverage': ([*us,rt] if root_implies else [rt]), 'polarity':'proof'})
        claims.append({'claim': pin(f'{sid}:disproof'), 'coverage': [rt], 'polarity':'disproof'})
    return {'id':sid,'target':target,'sourceAnchor':pin(f'{sid}:effect-anchor'),
            'kind':'open-labelled' if root else 'ordinary', 'units':us+([rt] if root else []),
            'opening':prior, 'root':rt, 'openingPolarity':closed, 'claims':claims}


def doc(*scopes, rate=500):
    return {'version':'impact-research-v0.2','registered':10,'rateMinor':rate,'rootFloorMinor':2000,'scopes':list(scopes)}


def reg(*scopes, rate=500):
    d=doc(*scopes,rate=rate)
    return Registry.load(d,digest(d))


def receipt(reg, claim, event=None, **changes):
    body={'registry':reg.seal,'event':event or claim,'ordinal':11,'claim':pin(claim),
          'artifact':pin('artifact:'+claim),'verdict':pin('verdict:'+claim),'landing':pin('landing:'+claim),
          'accepted':True,'overlapClear':True,'issuer':ISSUER}
    body.update(changes)
    return sign_test_receipt(body, KEY)
