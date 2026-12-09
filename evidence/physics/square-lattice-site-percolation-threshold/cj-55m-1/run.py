"""Exact arithmetic certificate for the site-percolation lower bound."""

import json
from fractions import Fraction as Q
from itertools import product
from math import comb
shapes=((0,1),(1,0),(1,1),(2,0),(2,1))
def audit(data):
 q,d,g,T,Z,M,delta=map(Q,data.split());p,S=1-q,1-q*q
 D=q*q+d*S;J=q/(D-delta*p*q);lam=(D+delta*p)/(D-delta*p*q)
 B,K=1/q,1/(1-2*d)
 F=lambda x,y:(p+q*x)/(p+q*x+q*y)
 H,L=min(T,K*T*T),min(1/(1+q),F(T,B))
 U=F(max(B*B,K),L)
 X=p+q*Z; b=S*D; w=g/(1+(q*Z/p)/(1+q*q/b));h=X*w/p
 assert q*q*(w-g)+b*(h-g)==0
 assert 0<=delta<=d<Q(1,2) and 0<w<=h<=1 and 0<T<=1 and 0<M<=Z<=1 and S>q
 modified=(q*J*T*w+p*h)/(q*J*T+p+q*lam)
 assert w>=M
 gaps=[J-1,B-J,F(H,lam*B)-T,J*(p+w)-p-h,F(H,lam)-M,modified-M,lam*F(Z,J)-Z,F(L*Z,K*U)-Z,F(L*M,1)-Z]
 assert min(gaps)>0
 countg=[]; rawg=[]
 for m,k in shapes:
  n=m+k
  for v in (Z if m==2 else M,lam):
   mass={(i,j):Q(0) for i in range(m+1) for j in range(k+1)}
   for j,a in mass:
    def term(state):
     t=p if state==0 else S
     majority=comb(m,j)*t**j*(1-t)**(m-j)
     if m==2 and state:
      majority+=2*d*S*S*(0,1,-1)[j]
     retain=g if (m,j)==(2,1) else 1
     minor=p if state==1 else p+retain*p*q
     return majority * (minor if a else 1-minor if k else 1)
    target=comb(m,j)*p**(m+k-j-a)*q**(j+a)
    mass[j,a]=target-sum(weight*term(state) for state,weight in enumerate((q,q*v,p)))/(1+q*v)
   for first in range(m+1):
    for second in (range(-1,first+1) if k else (-1,)):
     if first==m and (not k or second==m): continue
     countg.append((sum(z for (j,a),z in mass.items() if j<=(second if a else first)),m,k,v,first,second))
   for sign in (1,-1):
    states=((0,0),(0,1),(1,0),(1,1))
    pi=(q*q,p*q,p*q,p*p)
    law=[Q(0)]*(1<<n)
    def edge(a,b):
     return (a[0] and b[0]) or (a[1] and b[1]) or (a[0] and b[1])
    for t,weight in zip((1,2,3),(q,q*v,p)):
     source=states[t][::sign]
     for inds in product(range(4),repeat=n):
      prob=weight/(1+q*v)
      for b0 in inds: prob*=pi[b0]
      children=[states[b0][::sign] for b0 in inds]
      def conn(i,orient):
       a,b=source,children[i]
       return edge(a,b) if sign*orient==1 else edge(b,a)
      jm=sum((1<<i) for i in range(m) if conn(i,1))
      options=[(jm,Q(1))]
      if jm==3 and t!=1:
       tilt=delta*(int(inds[0]==2)-int(inds[1]==2))
       options=[(3,1-2*d),(1,d+tilt),(2,d-tilt)]
      for pub,z in options:
       rate=Q(0)
       if k and conn(m,-1):
        rate=(w if t==1 else h) if m==2 and pub in (1,2) and inds[m]==1 else Q(1)
       law[pub]+=prob*z*(1-rate)
       if k: law[pub|(1<<m)]+=prob*z*rate
    for i,j in mass:
     pubmass=sum(z for mask,z in enumerate(law) if (mask&((1<<m)-1)).bit_count()==i and mask>>m==j)
     assert pubmass==comb(m,i)*p**(n-i-j)*q**(i+j)-mass[i,j]
    for ev in range(1,(1<<(1<<n))-1):
     ids=[i for i in range(1<<n) if ev>>i&1]
     if all(ev>>(i | (1<<j))&1 for i in ids for j in range(n)):
      rawg.append(sum(law[i]-q**i.bit_count()*p**(n-i.bit_count()) for i in ids))
 assert min(rawg)==Q(1700229185093645430686598523,20344772299067200000000000000000000)
 print('Checked',len(countg),'count inequalities and',len(rawg),'labelled inequalities. Minimum gap:',min(rawg))
 assert len(countg)==32 and len(rawg)==112 and min(rawg)==min(countg)[0]>0
 return q
lower = audit(".560235 .05712620 .765 .30965125 .48470422 .425 .05712620")
print(json.dumps({"interval":[str(lower),"0.666894"]}))
