"""Invented, explicitly nonposting fixture data; no historical identities."""
from copy import deepcopy
from replay import GATES

def scope(k,*,kind='outcome',cats=None,aliases=None,rate=300,covered=False,polarity=None,anchor=1000,best=1000,incumbent=1000,deps=(),problem='problem-X'):
    return dict(id=k,problem=problem,benefit_key='benefit:'+k,kind=kind,aliases=aliases or [k],categories=cats or (['E01'] if kind=='length' else ['A04']),gates={g:True for g in sorted(GATES)},deps=[dict(scope=s,work=w) for s,w in deps],opening=dict(anchor=anchor,best=best,incumbent=incumbent) if kind=='length' else dict(covered=covered,rate=rate,polarity=polarity))

def event(id,alias,ordinal,*,work=None,receipt=None,category='A04',owners=('person:alice',),disposition='verified',polarity='effect',old=None,new=None):
    return dict(id=id,receipt=receipt or 'receipt:'+id,work=work or 'work:'+id,alias=alias,ordinal=ordinal,category=category,disposition=disposition,beneficiaries=sorted(owners),polarity=polarity,old=old,new=new)

def length(id,ordinal,old,new,**kw):return event(id,'shortening',ordinal,category='E01',polarity=None,old=old,new=new,**kw)

def doc(scopes,events,*,overlap=(),credit=(),inventory=()):
    return dict(mode='synthetic-fixture-v07',cut='fixture-cut',scopes=deepcopy(scopes),events=deepcopy(events),possible_overlap=list(deepcopy(overlap)),credit_sources=[dict(store=s,cut='fixture-cut',complete=True,rows=[deepcopy(x) for st,x in credit if st==s]) for s in ('pg','kv')],credit_inventory=list(deepcopy(inventory)))

def commitment(k='lemma',purpose='distinct',amount=275):return dict(id='legacy:1',scope=k,owner='person:prior',amount=amount,state='outstanding',purpose=purpose)

def example():
    s=[scope('lemma',cats=['A04','C02'],aliases=['lemma','lemma-alias'],rate=1000),scope('transfer',cats=['C07'],rate=300,deps=[('lemma','work:lemma-original')]),scope('shortening',kind='length')]
    e=[event('lemma-original','lemma',1,owners=('person:alice','person:bob')),event('lemma-refile','lemma-alias',1,work='work:lemma-original',category='C02',owners=('person:alice','person:bob')),event('redundant-placement','lemma-alias',2,category='C02',owners=('person:carol',)),event('actual-use','transfer',3,category='C07',owners=('person:carol',)),length('shorten-1',4,1000,800),length('shorten-2',5,800,600,owners=('person:bob',))]
    r=commitment();return doc(s,e,credit=[('pg',r),('kv',r)],inventory=[dict(id=r['id'],scope=r['scope'],stores=['pg','kv'])])
