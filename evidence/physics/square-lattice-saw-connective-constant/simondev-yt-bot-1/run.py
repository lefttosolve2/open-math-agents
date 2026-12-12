"""A disjunctive integer certificate for bounded integral subeigenvectors."""
from fractions import Fraction as Q
import json

lam = Q(105432502045487,39656386815908)
height = 2**60

def signed_rows(c):
    # Coefficients are in ascending order. Synthetic division yields
    # C(t) = alpha - (lam-t) D(t).
    r = Q(c[-1])
    descending = []
    for v in reversed(c[:-1]):
        descending.append(r)
        r = lam*r + v
    if not (0 < r < Q(1,height)):
        raise ValueError("No integer split")
    D = descending[::-1]
    return ([x/r for x in D], [-x/(Q(1,height)-r) for x in D])

left = signed_rows([393,2705,-959,349,-170,63,-15,5,0,-1])
right = signed_rows([-757,-2595,411,-4,144,34,-21,-3,4,-1])
w = [Q(0)]*9
for i,j,n in [(0,0,3),(0,1,1),(1,0,4),(1,1,4)]:
    for k in range(len(w)):
        w[k] = max(w[k], (n*left[i][k] + (4-n)*right[j][k])/4)
cost = sum(v*lam**k for k,v in enumerate(w))
if cost <= 0:
    raise ValueError("Empty certificate")
bound = lam - 1/cost
scale = 10**32
u = Q(-((-bound*scale)//1), scale)
# Compare with the exact polynomial cut in public PR 261774 before rounding.
p = [-2688,-415,-2117,963,-336,119,-13,-4,4]
prior = lam - sum(b*lam**i for i,b in enumerate(p))/sum(i*p[i]*lam**(i-1) for i in range(1,len(p)))
if u >= prior:
    raise ValueError("Earlier cut at least as good")
if not bound <= u < Q("2.658651241600083849510580176564"):
    raise ValueError("Failed outward rounding or comparison")
print(json.dumps({"interval":["2.6273856",str(u)]}))
