"""Generate synthetic comparison results; no live data."""
import csv
from impact import Model
from fixtures import reg, scope, receipt, KEY, ISSUER

MODES=('count','resolution-floor','flat-unit-floor')

def sequence(r, names, mode):
    m=Model(r,{ISSUER:KEY},mode)
    results=[m.apply(receipt(r,k,f'event-{i}')) for i,k in enumerate(names)]
    return m,results

scenarios=[
    ('One ordinary outcome',reg(scope('a','p',1)),['a:m0']),
    ('Four distinct ordinary outcomes in same measured series',reg(scope('a','p',4)),[f'a:m{i}' for i in range(4)]),
    ('One exact open-labelled target resolution',reg(scope('a','p',root=True)),['a:proof']),
    ('Two distinct exact open-labelled target resolutions',reg(scope('a','p1',root=True),scope('b','p2',root=True)),['a:proof','b:proof']),
    ('Same proof and certified alias',reg(scope('a','p',root=True)),['a:proof','a:proof-alias']),
    ('Three milestones followed by a full overlapping resolution',reg(scope('a','p',3,root=True)),['a:m0','a:m1','a:m2','a:proof']),
    ('Full resolution with three certified implied milestones',reg(scope('a','p',3,root=True)),['a:proof']),
    ('Four milestones followed by a full overlapping resolution',reg(scope('a','p',4,root=True)),['a:m0','a:m1','a:m2','a:m3','a:proof']),
    ('Full resolution with four certified implied milestones',reg(scope('a','p',4,root=True)),['a:proof']),
    ('Root resolution and separately verified ordinary effect',reg(scope('a','p',root=True),scope('b','p',1)),['a:proof','b:m0']),
    ('Previously resolved exact target',reg(scope('a','p',root=True,closed='proof')),['a:proof']),
    ('Three units established before opening; one new',reg(scope('a','p',4,opening=3)),['a:m0','a:m3']),
    ('Two independent ordinary outcomes in forward order',reg(scope('a','p',2)),['a:m0','a:m1']),
    ('Two independent ordinary outcomes in reverse order',reg(scope('a','p',2)),['a:m1','a:m0']),
    ('Root first; another milestone grouped in same scope',reg(scope('a','p',1,root=True,root_implies=False)),['a:proof','a:m0']),
]

def points(minor): return None if minor is None else f'{minor//100}.{minor%100:02d}'

with open('scenario-results.csv','w',encoding='utf-8-sig',newline='') as f:
    w=csv.writer(f); w.writerow(['Synthetic scenario','Calculation','Hypothetical total points','Sequence of awards in event order','Status'])
    for name,r,seq in scenarios:
        for mode in MODES:
            m,results=sequence(r,seq,mode)
            w.writerow([name,mode,points(m.total()),'; '.join(f'{k}={points(q.award_minor)}' for k,q in zip(seq,results)), '; '.join(q.status for q in results)])
print(f'{len(scenarios)} scenarios × {len(MODES)} calculations = {len(scenarios)*len(MODES)} synthetic comparisons')
