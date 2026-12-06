"""Polynomial matrices for the oriented face-blocking inequalities."""
import itertools
from collections import defaultdict
from math import comb, lcm

class Poly(dict):
    def __init__(self, value=0):
        terms = value if isinstance(value,dict) else {(0,0,0):value}
        super().__init__((k,v) for k,v in terms.items() if v)

    def __add__(self, other):
        result = defaultdict(int,self)
        for k,v in Poly(other).items():
            result[k] += v
        return Poly(result)

    __radd__=__add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        result = defaultdict(int)
        for (i,j,k),a in self.items():
            for (p,q,r),b in Poly(other).items():
                result[i+p,j+q,k+r] += a*b
        return Poly(result)

    __rmul__=__mul__

    def divide_variable(self, axis):
        result={}
        for key,value in self.items():
            p=list(key)
            assert p[axis]>0
            p[axis]-=1
            result[tuple(p)]=value
        return Poly(result)

X,Y,Z=[Poly({tuple(int(i==j) for j in range(3)):1}) for i in range(3)]

def planes(kind):
    if kind=='tetra':
        normals=[[-1,0,0],[0,-1,0],[0,0,-1],[1,1,1]]
        offsets=[1]*4
    elif kind=='pyramid':
        x,y=X,Y
        normals=[[4-2*x*y,4-2*x,(2-x)*(2-x*y)],
                 [2*x*y-4,2*x,x*(2-x*y)],[-2*y,-2,x*y],
                 [2*x*y,2*x-4,(2-x)*x*y],[0,0,-1]]
        offsets=[4-x*x*y,4-(2-x)*x*y,2+2*y-x*y,4-x*(2-x*y),1]
    elif kind=='thick':
        a,b,c=X,Y,Z
        r=[a,a*b,a*b*c]
        R=r[0]*r[1]*r[2]
        G=[1-R*ri for ri in r]
        T=4*(1-R)
        q=[b*c,c,1]
        normals=[[-1,0,0],[0,-1,0],[0,0,-1],[1,1,1],[-v for v in q]]
        offsets=G+[T-sum(G),sum(qi*gi for qi,gi in zip(q,G))-T*r[2]]
    elif kind=='thin':
        # h=x/2. Work throughout with integer multiples of each quantity.
        x,b,c=X,Y,Z
        u1,u2=b*c,b
        e1=1+u1+u2
        e2=u1+u2+u1*u2
        e3=u1*u2
        r1,r2,r3=2-x*u1,2-x*u2,2-x
        R=r1*r2*r3                    # 8 times the inner/outer volume ratio
        L=4*e1-2*x*e2+x*x*e3         # 4 times (1-R_actual)/h
        T=8*L                         # 8 times 4*(1-R_actual)/h
        G=[2*L+R*u for u in (u1,u2,1)]
        Gz=2*L*e1-8*e2+4*x*e3
        inner=[2*(1-u1)*r2,2*(1-u2)*r1,r1*r2]
        normals=[[-1,0,0],[0,-1,0],[2,2,x],[0,0,-1],inner]
        offsets=[G[0],G[1],2*G[2],Gz,
                 r1*r2*T-sum(a*b for a,b in zip(inner,[G[0],G[1],Gz]))]
    else:
        raise ValueError(kind)
    normals=[[Poly(v) for v in n] for n in normals]
    offsets=[Poly(d) for d in offsets]
    return normals,offsets

def geometry(kind):
    normals,offsets=planes(kind)
    adj=[[j for j in range(len(normals)) if i!=j
          and not (kind=='pyramid' and i<4 and j<4 and (i-j)%4==2)
          and not (kind in ('thin','thick') and i>=3 and j>=3)]
         for i in range(len(normals))]
    matrices={}
    for i,neighbors in enumerate(adj):
        for j in neighbors:
            diff=[offsets[i]*a-offsets[j]*b for a,b in zip(normals[j],normals[i])]
            if kind=='pyramid' and {i,j}=={2,3}:
                diff=[v.divide_variable(1) for v in diff]
            if kind=='thick' and {i,j}=={2,4}:
                diff=[v.divide_variable(2) for v in diff]
            n=normals[i]
            matrices[i,j]=[-n[k]*diff[l]-n[l]*diff[k]
                           for k,l in [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]]
    return adj,matrices

def trees(adj):
    for root in range(len(adj)):
        for parents in itertools.product(*(ns if i!=root else [i] for i,ns in enumerate(adj))):
            for i in range(len(adj)):
                j=i
                for _ in range(len(adj)-1):
                    j=parents[j]
                if j!=root:
                    break
            else:
                yield parents

def bernstein_table(matrices):
    import numpy as np
    keys=[key for polys in matrices.values() for p in polys for key in p]
    deg=[max(k[i] for k in keys) for i in range(3)]
    factors=[lcm(*(comb(d,k) for k in range(d+1))) for d in deg]
    shape=tuple(d+1 for d in deg)
    table={}
    for edge,polys in matrices.items():
        data=np.zeros((*shape,6),dtype=object)
        for k,p in enumerate(polys):
            for (u,v,w),coeff in p.items():
                axes=[[comb(i,j)*(f//comb(d,j)) for i in range(j,d+1)]
                      for j,d,f in zip((u,v,w),deg,factors)]
                i,j,l=[np.array(ax,dtype=object) for ax in axes]
                data[u:,v:,w:,k]+=coeff*i[:,None,None]*j[None,:,None]*l[None,None,:]
        table[edge]=data
    return table


"""Reconstruct Reshetov's example from the plane data in his Appendix A."""
from itertools import combinations
from fractions import Fraction

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def surface_hull(points,n):
    axes=[k for k in range(3) if k!=max(range(3),key=lambda j:abs(n[j]))]
    a,b=axes
    ordered=sorted(points,key=lambda p:(p[a],p[b]))
    def chain(vertices):
        out=[]
        for r in vertices:
            while len(out)>=2:
                p,q=out[-2:]
                if (q[a]-p[a])*(r[b]-p[b])>(q[b]-p[b])*(r[a]-p[a]):
                    break
                out.pop()
            out.append(r)
        return out
    return chain(ordered)[:-1]+chain(ordered[::-1])[:-1]

def upper():
    normals=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),
             (13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),
             (-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),
             (32,-394,-134),(0,18,244)]
    offsets=[dot(n,n) for n in normals]
    # A full-dimensional positive spanning subset guarantees boundedness.
    def det(a,b,c):
        return dot(a,cross(b,c))
    for a,b,c,d in combinations(normals,4):
        minors=[det(b,c,d),-det(a,c,d),det(a,b,d),-det(a,b,c)]
        if min(minors)>0 or max(minors)<0:
            break
    else:
        raise AssertionError('boundedness')
    verts=set()
    for i,j,k in combinations(range(len(normals)),3):
        a,b,c=[normals[t] for t in (i,j,k)]
        v,w,u=cross(b,c),cross(c,a),cross(a,b)
        div=dot(a,v)
        if div:
            p=tuple(Fraction(offsets[i]*v[t]+offsets[j]*w[t]+offsets[k]*u[t],div)
                    for t in range(3))
            if all(dot(n,p)<=h for n,h in zip(normals,offsets)):
                verts.add(p)
    assert len(verts)==24
    volume=0
    moment=[0,0,0]
    for n,h in zip(normals,offsets):
        face=surface_hull([p for p in verts if dot(n,p)==h],n)
        assert len(face)>=3
        a=face[0]
        for b,c in zip(face[1:-1],face[2:]):
            weight=abs(det(a,b,c))
            assert weight>0
            volume+=weight
            for k in range(3):
                moment[k]+=weight*(a[k]+b[k]+c[k])
    center=[v/(4*volume) for v in moment]
    stable=[]
    for i,(n,h) in enumerate(zip(normals,offsets)):
        distance=(h-dot(n,center))/dot(n,n)
        foot=[x+distance*y for x,y in zip(center,n)]
        violation=max(dot(q,foot)-k for j,(q,k) in enumerate(zip(normals,offsets)) if j!=i)
        assert violation!=0
        if violation<0:
            stable.append(i+1)
    assert len(stable)==1
    print('Reshetov example:',len(normals),'faces,',len(verts),'vertices, stable face',stable[0])


"""Independently derive relative face offsets from the solid vertices."""
def check_plane_identities(kind):
    if kind=='pyramid':
        # Coordinates scaled by two to keep every polynomial integral.
        verts=[(2-X,0,0),(0,2-X*Y,0),(-X,0,0),(0,-X*Y,0),(0,0,2)]
        facets=[[i,(i+1)%4,4] for i in range(4)]+[[0,1,2,3]]
        cells=[(0,1,2,4),(0,2,3,4)]
    elif kind=='tetra':
        verts=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
        facets=[[0,2,3],[0,1,3],[0,1,2],[1,2,3]]
        cells=[(0,1,2,3)]
    else:
        if kind=='thick':
            r=[X,X*Y,X*Y*Z]
            verts=[tuple(ri*int(i==j) for j in range(3))
                   for scales in [(1,1,1),r] for i,ri in enumerate(scales)]
        else:
            verts=[(2,0,0),(0,2,0),(0,0,0),
                   (2-X*Y*Z,0,2*Y*Z),(0,2-X*Y,2*Y),(0,0,2)]
        facets=[[1,2,5,4],[0,2,5,3],[0,1,4,3],[0,1,2],[3,4,5]]
        cells=[(0,1,2,5),(0,1,4,5),(0,3,4,5)]
    def subtract(a,b):
        return [v-w for v,w in zip(a,b)]
    mass=0
    moment=[0,0,0]
    for cell in cells:
        a,b,c,d=[verts[i] for i in cell]
        signed=Poly(dot(subtract(b,a),cross(subtract(c,a),subtract(d,a))))
        # This tetrahedron has fixed orientation throughout the open chart.
        sign_sample=sum(Fraction(v,2**sum(k)) for k,v in signed.items())
        assert sign_sample
        weight=signed if sign_sample>0 else -signed
        mass+=weight
        for k in range(3):
            moment[k]+=weight*sum(verts[i][k] for i in cell)
    normals,offsets=planes(kind)
    distances=[]
    for n,face in zip(normals,facets):
        height=dot(n,verts[face[0]])
        assert all(Poly(dot(n,verts[j])-height)=={} for j in face)
        distances.append(height*4*mass-dot(n,moment))
    assert all(distances[i]*offsets[0]==distances[0]*offsets[i]
               for i in range(len(normals)))


"""Check the supplied tree certificates using exact integer arithmetic."""
import numpy as np
from fractions import Fraction
from math import prod
from collections import Counter
import json

def split_bernstein(table, axis):
    # All coefficients on either child acquire the same positive denominator 2**degree.
    a=table.swapaxes(1,axis+1)
    degree=a.shape[1]-1
    left,right=[],[]
    for k in range(degree+1):
        left.append(a[:,0]*(1<<(degree-k)))
        right.append(a[:,-1]*(1<<(degree-k)))
        a=a[:,1:]+a[:,:-1]
    return [np.stack(items,axis=1).swapaxes(1,axis+1) for items in (left,right[::-1])]

def positive_definite(coefficients):
    a,b,c,d,e,f=np.moveaxis(coefficients,-1,0)
    return (np.all(a>0) and np.all(a*d-b*b>0)
            and np.all(a*(d*f-e*e)+b*(2*c*e-b*f)-d*c*c>0))

def verify(kind,certificates):
    adj,matrices=geometry(kind)
    table=bernstein_table(matrices)
    edges=list(table)
    indices={edge:i for i,edge in enumerate(edges)}
    items=[]
    for p in trees(adj):
        key=''.join(map(str,p))
        es=[indices[i,j] for i,j in enumerate(p) if i!=j]
        items.append((es,certificates[key]))
    assert len(items)==len(certificates)
    dimensions={'thin':3,'thick':3,'pyramid':2,'tetra':0}[kind]
    counts=Counter()
    def visit(data,items,limits,depth):
        children=[[],[]]
        for es,cert in items:
            if cert=='outside':
                assert kind=='thick' and prod(lo for lo,hi in limits)>=Fraction(1,2)
                counts['outside']+=1
            elif len(cert)==2 and len(es)>2:
                for i in range(2):
                    children[i].append((es,cert[i]))
            else:
                assert len(cert)==len(es) and all(type(w) is int and w>=0 for w in cert)
                combined=sum(w*data[e] for w,e in zip(cert,es) if w)
                assert positive_definite(combined), (kind,es,limits)
                counts['verified']+=1
        if children[0]:
            axis=depth%dimensions
            lo,hi=limits[axis]
            mid=(lo+hi)/2
            for part,child,span in zip(split_bernstein(data,axis),children,[(lo,mid),(mid,hi)]):
                visit(part,child,limits[:axis]+[span]+limits[axis+1:],depth+1)
    visit(np.stack(list(table.values())),items,[(Fraction(0),Fraction(1))]*3,0)
    print(kind,len(items),'rooted trees,',counts['verified'],'verified boxes,',counts['outside'],'exterior boxes')

# Only the integer multiplier lists and their binary subdivision trees are packed.
# Decode as UTF-8 JSON. No source code or computational output is stored here.
import base64
import lzma

CERTIFICATES = (
    b"/Td6WFoAAATm1rRGAgAhARwAAAAQz1jM4WEaLIBdAD2IioaUZQoZhzljk0xY8mxrlIdMNH7QPkeXLGu/7ku6sFAfN7Rm2pHfWtJr"
    b"v4HC712u5GnoHps+YlpF7vw0mYYiI6QJhd7iZzO18cZKcDLYa3f+yEozpalieXSFhmrSrzfKxBj2zvNj6wRxSbD3ztlVgqZIXVMT"
    b"JATPjB6E0fqcmqimaBbhLL8dBGv84kPv5hNFAcH77v1FXID8sd+TQsnVPNYvP9WA9P0RPtU7cWfKjKzTOG2uBBRGdHuHEIBWxauv"
    b"AlH5abqYgO1HwW/72oSphPw/vKew1QHobfkO53O/rBvMn/5wH9i6cPsCcNn831XlWH4q2XMFhePefxNUCHSFGKlSGiig40bgSG2p"
    b"m9LZqFqabQDeLLNu/pUSvvRptVHT2Xm5Y2D3dYwpKaqjS2q56V83N4zGRvNXtn4XIV0NjGsG19NQXhXrou4fO9wxgMdGyaJBZbZX"
    b"9uBv02sMnGKugYx77xrXwMg3t68bWCFHkAau8vm3jxJKMndKHLCtrDFgbrcoOwMUWHQAv5wsHk5hV7NCfPGMy0WHOz6jeMoV2L9y"
    b"UzLJtrnX/9+T5l8sjdPTIB/eQVQxcXXsypQJwEWpoPC9LMTEdTpoHiPjPfhz1eG4nhKJnOQQ6q04JyaE0YMI/UMK/8Oko5IWxqpM"
    b"bQqQV9SYdtE/caSFF3DJpDiPfW/lq0d9RPilRyfFYzzF5hz/05ZMn4GBGN0ozi7oPUiIhuBTRh9lw+C0Dyvifpnc8mLOxZQDk3i/"
    b"cQmWdkLQWJHMy3W1W05nrdisnxd2NyUjUKbIN7a03Y0e19n3yZ/G1NQMFB55GdMJN4Fzvqz2TBVS5KyEjwTE32MEVtrJmWiqi4aT"
    b"wUOs44fii86BGVgMppSPc6jhZy9CFCRm0G9bwuaS7THMBQr/z+C3QTxtp1KjUwUGG9FJfEmiLcw2zigLrLPtfUlPuxLlEm08809i"
    b"+0+5YFHmUn2FTe8OubrIlWoRxQo8CZoji3yLM9ufY+gNkTkBD3BHoXJs0n0O3Qby5ZGpoW75iBy7ckWG3wwgXG9NAYzvZgwuUUap"
    b"6tyxRr6Y9F82dJ/tGg+RflOxaevzKCeVDZMBJp3GPDkeIGT96aBm7UCGcwASE/PqDRtysqkUPle3iSY0dLkw7BK0JUCrVmrNHB4o"
    b"ZBIWxxP348aR5TYxuHAQswDngbC07PphqcGK/7+VL+CVyidEZ5gR4ZWH1vfPYJSkZWJzDRPZwnC90Y0OnxwRafrhCUDDBGgHHRh4"
    b"YYM0EiI9g7dS/SaSlmrQR2z64b81Oy9QRvQxsoy9xM6pltfC6vR5tUXZ4lU4kUgWroduj83YUZJNc+NzAoFY6ulCzp3VIe+dVKLm"
    b"CS6Fhb0QY3iJt/fEpMIqkLsmfP02xxSNcc7JE+KE0pmb0jpGqoSaFJI3OasKcuHNNm5JmkDJdUXAQWreDzZJN8N6KFDa3sGnCmkv"
    b"kHYaE3aBgm2GcOVFOsadKUFP8kiZMO+JFb29Am91gf/vvx1ix65jkhbvT0v/BaBTZbPlR8KuLF9q9g2gEBgMowjVSff/iDtYvcZU"
    b"GomnMo9r1yTScBR2Chdpt9UsVxZZAfLcWXjfVaW6HtBu5zR7NFek1pdHe/YL3aVUGF+fIkocrMmf/dFOYt1c//Hinhdp6/67FKmM"
    b"c+OTwAOkciuML/f3FfFMXR2zkxOArm5Vp/EZTBtzxJo75Uo6MtCiZ9l3zMQh+lCjb+l0YOcPSn4CytSIWjMq0S8wVXYhFxXF+wVg"
    b"MfX6tYpED1MHW1aQIB8/MYHAH5x62jegILHU1cD8LcoDWakjG4aDY6CYN7tzZdGfKqqZ3MclmkMBKlTAkTk0YEcW593A+7/z5KVT"
    b"Jr2lgma+TpRp5gJi8zC5wHlyFespOHE9ocLIFZwuXgpJeJmEKe1B9X0ncM3ciCXr9SX3GnyIqn9fyZMSt4IXV43veAsoSBOhr18c"
    b"d7JJZiVXGAKLpz7c7b02ZKVinriR3tPSRlsMKQ0nHiFcksBJWD8rAbginrAw2pTQK41X+3KN+U2zNDmsxS2uRoIrbbu42Ro4pkb9"
    b"YjNE524sosDJauxSJaZu7/l5AFX0ffqPlO/w8W/zkyTRQ6juKOqmyBv9FPLRWTrEQ7PJNr4/1oomtPTluxO1ZO985Ic8rZvOrorZ"
    b"Bzf08yr7n3TQ/Y4iirLyv3lvlUDU/9MdZtnlLwuCye4untZyU8y7jio2dECqhpCIFE9ix0g0lEBUJ1E1seERVZOFYwmXPIGT8nEb"
    b"Tdetg9XYQA1Y82Ou6s/FdFRfrtwq/oi0WLXUag1+41rd+oiw/Q1Yk8cKL+0cb1jrpMp37GAm6NaIQEdFR5J3veCRZ2u2dWzlMzRN"
    b"uZfu04AslVkPSZ+pHaSRq1PDPeF8mEBDEbDqLxB87iHf/l1Du+bHwTJe7LCZkDcQI0HOt58XI8pOlOL3JsRPIlWVDjG9Ar6qSR9G"
    b"YkmWXsyX8IqHbM+UkJSb5oV5X3zZJhjzU4OSgHAo+b0zzCrFju0tHrYJ1jTK53PEIvBvbkr9jdJq8Ge2+TzK4TiIyJGrgPaKhuUT"
    b"PUij7Pl8tVVGoh7k7oP9iRipUPbKAxqV/azEFzL/NpyrxQsrjjJWX/iZT3IFCTzGHsI6NO6ybk3WInf/9x6b3A9B6jU+NZl2dm4K"
    b"rky4Jn867ZyFzKTWYGkeul2q5DvrvN7RcPFq0m3Ve0yjc0bmXkME3csPfX1tHeIM3YfomOmSffiQWsUhvwhxm7NkiGLk07KBfm8B"
    b"heo+xrzixMBdG97J6YekfqsSnfg7zgLuZPcF4J6ZxDjhL+DdYCm7v4DEN4X9ikFxkGMrY2h6h46t+kjrI6iqzWz0XBjKO7we8bXD"
    b"Vdfg9+GxfgIbs//78b72o3is+F/+EWzXgkMVOE9gIrf2WI+HoBdDvSO+HWaFFsiYcbooxjtlZMTZlHbEtt0VZlqQ9rf0HmZ83XIL"
    b"dXzZn1iYQduREeqKpXp6ISv5U8k0pofubWaPrC5Hw5YDIWO3m2sc06Pjn+xt+zQy0qjr6gEO/HJzLFjUXL174yweaZ21oRUh0XYa"
    b"Mbm9bwolFwcf2hi5oSUZac645KaA/0DsufOzmM5RikCMqHC4GubGGPkCNVKuavp06eVErsbQak5P9dUJKZWCKn2H3CR097cLHImQ"
    b"/VsYIM8C8SwWmgV/8qO+Vj5KZr93rHNLMyiII52+6yBDvi559seoQJMFUN7S9tyXIuP9J3D/7iN2LuAiVR0NvUmY4AWdYXXWuj9A"
    b"kSEk36L+OHQuF2LQS5LRgm0uevFnU4igfcr9dhNapCCuDQIG1XqYmxVzRCsFXYBbIG8ZhoBVSL07WQqGj5V0hPXEbf3VjfIPbYSx"
    b"pnr6N6Xbosi8RRAoQN3bAoWBXzOCV/9omY9ro3z2jW9t1s6gOv1zrNtzCmFc9Jd82SC7c23tiRmxzgT+t/BbniUPGPuDJG6hFbwP"
    b"BGgJwLmGrqT9rkfIymVwGHq/MFiKU8O5OE//TUZds4AEzZCZDDonp1NdC+/J4E891CJWULEUS7KHt6qxXv9EhNpRwhBJDycjXCzf"
    b"pc7p9eWw3EX1yNm9vghXhZmWFihzPDQmCO2GOqSnguf/22Oum445R9IdeUavgxExyH5ekbZWoaXL6/kl7pHk8275CxqHK4hvvxoC"
    b"0ZnCU/LliLNDhIXdvFGxK14f/Nu4ud/dHu332/F/RsroEZobfaI6tSgi4mMywA5dOFu9mnm8bdc627/XswEr/VfjlLqLQsKsVSe+"
    b"yHUm0Xm7dgX2o5WhOBFqugYihir6kNu4eLev+TnZGhT/RCmr7arvIYdteiR7fnaWD1bnzu8gpulBiQP9q8/Lm2MlnSi92WdpFiLe"
    b"akfOTdSziqvEJZcfFWno2+D1aMdp9m9WHevJQYfzgZ5PFBzVpTLZbMlnTzhqc2wqj86nJ0sD0JKNIVwtRSNRzKkvfZfqZGGp7H6j"
    b"QBmETmkO26ZfPYtitx4aJ73eZnzpr8L4AakzkPytmT10GbVvOWIn2altXbted1vlkJW0hqo7qjgrnd0Qd88P9e5PANODDS34ITST"
    b"K26bQPLnR3Mz/GA2B+7mctT+G3e7Jqjc4ZPER3EWC+wi7N4NDj5rDJjK0n9qKWyGsW9H5a/vg0rN78WS+uWPkeqoSbz7bLfH009f"
    b"eU+jSnY4aZsUrSCX4GWMQ9jDULVG5IhPBVF955cnN2fPplcuPlF1QyTVbVnZq7zOyxwM0YD1jKxq2UnFFi1QOsRhQf3lRWNhLCAR"
    b"s8KHGJIOZ3JcFuMa/sHjwLWaQg8ZCSbqwgM0eKRfmZy6krjc+LmcMMA7CkEokPUaUzTfaA3m22TT6o2cbdANXX9q8fhYcjwoLuiW"
    b"X0mGajNxlIjE9/55sQ1zlawobZPZLHvZfRo4S2PKu6+jqK/sQ92OcmcAkCta1i+ulYVK9vBzkEupImgXXjhHZceMqAjCYAaQkWmX"
    b"1sT8sJ79OyrHAP99/eINor6rbEZo8L/5KcRui2mmJJ9hY4YmYD2SvmZHBVtKfIexxlqtsEDqWaBJFWNcv8SOfaI9HNFLQls9vYF/"
    b"LNUyAseLOGLDQGaJjL9GY0gEfiFqGe2jwRVHvyk/q5vBhcTt8Fff4LEStr2NumfXuxfqrcBfKS7JZEkHVkleEpFVPfCDtmpWulKr"
    b"N3qWuFe1Uz8ibHw4y3KX/n+A3aY2mmpCGC/e9SS0ujxc7oMCbvt9rLlB557qk81MUJlZ4qvuHEG1javAgn6cHsrpFM9e4KBDUdgC"
    b"kRNFLbfpuBdfuMz+MrNOTrZMnGjTSqk/E8NEDkY6bN1ZkrGedBGdouytvAQf+Oi8MDB2MiuSmYQY2/jHt6Eb9FqzkcpdGayfPA86"
    b"Lx1rscupqfCWChb7b7HBiKySi/vBSJaFYg3Ac/2uY+jYXVcWBFP09dnRUCCtCYCXlwqcjJF5J8n7NNpllqeHXujnFm0qjIR+oKa5"
    b"+S+m7Lkq9I4rqNlSybUaLN+9dKbnDpvaKKfgXHv8LifSsyMcKy/ihDbW9LNwXV8zWM0Mec2nD3VwZLyRfbp/Q1M7hCiOTsco034F"
    b"T8XNE9GAMjrncH3fv67iXm/Nv/O4LB0cjh1Nru1Vthw059nB/pqUTeoe28duh8tZ9uan+3ZzSNd8Vx94hoX7rLI5G4h2TJsLBo6k"
    b"zEumDhcuunb7FpFoL7zo5Tq0IKqUe5w5vdLj2smnUAmsd/xVsQVRPPwjzbxlw2tX8GW9s/zKloHnaN1zPJ8CDVlccLGyu7bIoJe2"
    b"2MxrxaCRxdAUalQ/LEcXVd7ftSd1hr8IV6aA02EwAQehqbiTbrwND3e/RVNRIz0XI5BZjfvQ7T4JBt77SdpQKgnSHmI7yI7c4nhT"
    b"D+3y6vmti0S+LVFqDVmiPxgBUeCn9chlkgYpAC1fBKKdrFkOxUQFpGxca8b1OE+kxk/2ECPAxqjf8VOWTyZ64rsyxJkihK8KGDex"
    b"CQfWpylIZa0xDXncD1KLjIxq6LOjp5VIXvrft2kgmubMcr6+OPj260xbIHd6NMpZhx2SXq78aiJkKnEk3pxGKEdi77ZlF1oOYy59"
    b"hXJsOSAY7C/13cm4cjLV4oK/iobmP81ZhOk770GspqW70Vnn9FXS/hTmQFz+hVjuV6MLA2u2X5UGZXLF4ayrl3oHJvic93/n4X8S"
    b"b70Eifhl0k/HOWi82t/nsF0J2SLHKHrHR4XcrKa2PtQ9kESI0aoZtxL3tY1+dXbxRUcHautpvXcR6alPwijgB7iX/lyh9F70+BfK"
    b"zX0x5jmWI/hUmNt/qAOqPT+81FdUx1zNHmwOPq7IP/Z3u4TibYhekG7cmw87P7uqrMfsh6mgl4UwMDzYcfBiswjuwaaGdXVSjcaw"
    b"IACGi3AsHMEJ8YKaHe2K6j9K1iPmQPb51zLybvVlm7PGl2/2xYaWo0/D1M2HeTfl2/+3hHcVG1S6U7z0+nV4DQlQz8CPxjKJrz3m"
    b"8t9/l49ySd12ZecmdcN7aVnkOwqLS7hkMhosKsXvVrFu1JhY37G66Az4nlrTP8erQy4Le7Al/cgtPk4lcVFU7tZEMvv3kGRU7Y5B"
    b"nf39gZrmpvgn3VPWfdIKkrV79RxKCv24aPb0AGIg68fEP5sdI1SZC9Cd3e2z3IWj0IsCsERNDIQqCjSfIURfWtm/btNdMeXeeH59"
    b"h3IWVwHoSLz0j4zi+1RXAgDGYq9ISjAMwTC5LUC7LKGkPAuwb9gtUal3nxGETjFhgc4R+dZlAb3+0ipCDv8wx60Avn2/DQxRgC1h"
    b"Z9w7vcTrUcbawnZBBMjQqW73S2PlR+ea/9ydRzlbQQTfnpNZN3n4CZ09O+1vvc/zdXz1iMlsmHF5Dd5s00Uu8jWCO0A585JwuRT+"
    b"PWFKM0eDAdJSsdGNKbY+5QgYHynbINenxgTj8yys/DbGtfW16YJ1GK/8XFKCNX3PcbBxDDw3l0MSed17lIr1+sYeqGRarTIiSqNl"
    b"V7ILp4gv+pSSLW7KhMHqylfPxsKg3RaLCwjEvVwuvFDhkh3lTJ8o+PBal0TY7V4SPE3eWVPR7pHuWIzM1NZie0rYOGwTQGfhj8Xn"
    b"3oMe+H8fClvogVcb/YjGJftDq8SEZGXq+hWnrUVbYNFN0VNaBsZszZHgrXYeurDF0hKk7jR8IrWbLgJjsBO7N2kw8oGalHiMrtrK"
    b"7YB+aKxy4Bm57IS+rocaS7VzmeJGEz/pq+PGXPoB49RNjhDMvKC7pAfFpYXhC+YacLUav/J3o/dm7zi5TZSFXX+lnjwKzKtOdd2d"
    b"KqCPt5e2ElgC3HQL4FEwZESL+id4Mj+At1sJuzsWl1X9G0TCzDoArVBbNx/ChUE1zlb50dQXC5MOXu1SrvcsHChXEKOpZ+1iFmR6"
    b"f0cPNtnNxvUl9KMhqy1Rv1Pe2ZE8FLLyFrUlQejE4YmVY6uvtS7T2Blve92lRgizNWPMHZk1b9EKB9GQW5UwNRlepX/J+euiuPRE"
    b"6/mNSKGlKMWpeXJ96AReYOl3a7Uk3AX9D9S31RrTozC58l4yhQH4jYE+QGZfhHKJcZwICxe+tLMTLFOvjoAbqdL0QezvRY6LZ6wD"
    b"sLTPZkx48SfkKppLydr25AWRlTBYLydqX3SxdHZc8cjLsgCt7ByeFTqQoUnGHXxTxa8JlAy3VoxqVkDxDqD2u3jTjw8qbYoR06m/"
    b"w/QUw9qhBHbN+OT574BtQXCH1tZK1PG9Rmt3OUYgwnIRIvzMHyDhMNAaIGvJF5Y5ZOYnfEcasNKB7mvSH3D4WzROzosX07gF+d73"
    b"g0PYOEwiGgZXaVJtAuGxsG8ZXaRIs7az7ibGqv+SHjBU8OdmP0736t6gAHqDfIgAAGbXZNOy9+tYXM6udDXjLD7hU40b3M28Oh2v"
    b"y2KfrvnJM3ixf6tBU654sMSPBLfnCiQ4o4jUe4ohjwoOdpj5agbhZdv91ylztfX8szA2smGUQHsdy9F3hKnD9hFRj0p1rKDOPu+Z"
    b"NKRH5memKbIb6E651plqLqSxQ6TjNRngqRvG0GoSt3tBGbchXQAL+hhop44AtAXdqt4wN8S4cQ0w1f7c44J+0z3xMBmhRXdKM9CP"
    b"JcQHOPPcQ4Sbz5eFwj4aXA2GVgML8jRTsZoTykhXaqEZTt0B3cLzYbr+PGloV8KloZD+KmgIMB2EiyYp5Pr/OvwOhNy88GbN7HL4"
    b"WZKQ2X8iJtPc1V8MZ34awo+qn+u/dCNoYJsm2xKKPCjClX2D9iDfqyW0QQ6MnDOBxZBrKvsBGXTT2ZIZoMzxHxRDl0NBbaA5fjPK"
    b"qg1+13cRBQviVhuhnliTjBtSjdFD8WAEwoMjrtqMGfx5Qnjyc8DO2wVi4vJcm2VqLKA1q5G4737vL/+RYILuCMo7h9j9RNedeaUu"
    b"78kYYrpAdsFAWcFdzHPeVXdRdrHq1Hq/YOpyHRznr8NTBHT2nXpZFQ/GPS0V/qdAS9nDmENRFAYtb9ootuYo9nnJqnMAzodh89w5"
    b"EAhuhYET5B+JPKTaEyF3EXbSFRHoYr9LJlQjCD2qYQsBNHKQF+BgKauKafPO2FY+wGI39WyO3j8xMgXbCa4mEHPJOJjiIpkqTVl1"
    b"95X6sJvteGo7DHN1oMRTGmFGD0gbU+UAsCY8Ej6NoO9zLrtgX5zF+dCyq3sgNeZKbxwARQaFbLfStDBqgmEvNmT2dlVKYj5cRHRT"
    b"puF1c6ubr54QrMQ4pxwp90ScK2qDZFLlt6Gpx8QbhjaIBm3SaRuPXhJSEwjGCOyArIZNs8Aj8yCwE/r70whIfBzakhrVT+gAXHk1"
    b"Di4l91DDotZJyZsBsEGMQ2/HzVnP933Zi+v5J2r0mVp9KTnNRcJDf/4EnUqEieQK2rRP8trzfLfMsKa2VnegDgnRfK0vvih+yZan"
    b"HcdDDm2TbvwoPp6pcZd1gWwzzNMX4sA2B/XRCy7a64HDlxVcuDCxdvuQO25WhaiwDqqJ16mVMGofmamkSBhFeBZqhWi6xYZA+Kqg"
    b"xf2SsTzf6X6v+W70RN9UHd3miqVWIfbA3XxONEdsSQd5Ot93f9RHrFHmx83QX0W+KbdUC7ircwyCi9uevGHgZR3IMNo/2y+YkUGt"
    b"QFihlZHiTWSWKN8YeKFKlv2uKEAgSumAjR2HbE6KBeFIeew9bnKCjY7ew9NTD/sC671LnynS831eCVBihJKCfJaVGbzKFLQPQnke"
    b"RKXO9nbKCaufVt/8QIY2bToJex4eT8uQk4q59tdhWzDQFbR4nNToLn8Q7wlinw3KKeSVZiUy3TqsWZ3sTnR1HMu0ciucOs2LKl5t"
    b"Jf0a5QHLiRy2vwOr1o9H2ViFwX0W6yxkh8YCoP1NP/2ikJjzKQ0KTdCNDEOOyxYYzukd/c+s9EQA6g6D5RpiyvGpL3ATT1k5ZHvi"
    b"Z0Jz/hqK6yJ7JO8+P51eomabyC3S9r4h6hSROHo5wCTyfu/ebq0GR51XX3uWVWSdIEn77Xnd/gdMinQ7N6myuWDD4bqqX2bWXcZ7"
    b"fsUIA2/lsh0+x6KZugx8Z6wlR0fi7XGeGHUnRDeUEpJUPtatN8I/AEQ7sxtqfq69R1heFPRSyAN7nlBgMiOtYsB+ImNJfBUQsUxM"
    b"+P7IW3v2Aj311M4KYj5d38n63lrXmnQQvh0OILOwHNZWw00VTHRcNYCLMoEBKqerQOR2wWR0NcVqPwOVTLO5KCBOYFJHAWmc47he"
    b"dduBJRPU6xEuLEPpAoKljr2oSnyqNkUShFTtqoQznwLiQbFfZxp2y6Qo7nC+OIea6Za8aXPyJ1guUJP/1rOXOSeZZOCOW8M0FIeK"
    b"Q8S3Vk6QDOg40W7NTAMnDnK/h/+odtHnRnFJMX8E+1RNDBwnSOlAzjQiSWHgZV6OlN/UtA12qcOpOVA8TXlDVf7Exi7MLnPNSu8w"
    b"+SDzrACwHCElCt+7iT/OFUC45yKiOqQOEY+AK9H63zi+jmgIZesVD7TfbLZ8HRzInjIcK/QbSgv+JUKUy3eTVlPtlP+lIyhg7d03"
    b"QfdwA/mLe6YRTAqF71H9TVR0FU3DUD8HlsG3kNLDIwq5pbW8ArMUzuP47LJl/lWaDhbJIvuruykTzs2BJvcv4HzrVOprwa4YUZrF"
    b"ytC94UCKa8RVH9OjmSIxhBsGoFzEel5aKuh50KQjn9Got721m9QktU+PovTXjMauIdYFauj/PDvVL6gA2qN7Pl6dG/KqKpWivJMV"
    b"J3/YcLDF0N4z1GoygvVLwC1gGvajmQAGIvD/dk3xryt/zMdbDwY1h7VpALeYPT69KDxBYRHUqmkBWzAk1J6y5vyHx+N+e787qtmm"
    b"XINyij+jKT/+ib7Ol+sv+c7OE+5KBUVvNrb2uhxrGvA7lxItgYHEml8oQnC9mKtyudAZ3H9INUxXvzjq39NXz83Rc6ijPs6V1ee7"
    b"5MsbZaSUGdY5HMTumWiaSvIKa0SDIpUykyz/OrELDWdSDSkojcqXIaWsHmXmZypEOtz4HEqVQ8LzQYXhitfcsdxLN2wjLFqN4VKN"
    b"1vUkETwNPVCpgnK07HkzXoE0+IYg/jeI9lfXVIFmi+S5raK8TTIE5RwvW8XwcpqgZJ8AAx49Q0lsmLQpFZQ8EqOBQv+MmH/vLCAW"
    b"V1CYS/+c/NigOA+e0x2QUzDRsJLi3C6nnuthVNDl3BLv1RQ5WHuI8djN+DoRrruPhKYiM7C+uTIJl+JjWwfMHfMQ+rVu5c7+hzGp"
    b"pPjvP+paOLuN9DXK8lGsiO1Y5rZejOChsDTpfbE/ramxLWhNRt7KDyboHbWmjtZ1a5q34PCYD2zVB7PopGpW+B0I6+uWG/0qopEd"
    b"YK6atgo09VbCXMDFKcy9Zf86bfqqavMivKfHQ+YUtoweJWtQ4Jbli3ONUzrzJWgXJu321oslSQN4/b16V4hbQwrkzxII6ISe4jji"
    b"DaQsfVmRvDzYZeE+2gJK0YvkEpbPvbmwf1Biz4K2mt74Ob2uqyonKqB4ryJDFQX/lVsxKG7JjjzkvxznPV+3+D3rfv9s81PIq7wK"
    b"su/iQbBu66gidNtPvW2RjqtQHcjnD4PobdrVJrfS9FSB3eOAnuiy9oUrmpbq+ADxfuo2XX8Vvn4n9PjCYbotNEpk2FiEu0OIXD29"
    b"MEKR/kMMeEjmwb284uevDtT+ezPfy2pIp783HmdSSbWcl4aqRuXGt+re3AvBhmW4WQOHyDEPC9dMo4BVckIiRwxceWu8zn/oHAFY"
    b"WazjZMXhCYDS7XwijTVll058RQzHUiNiB1ytq3BHdUGQnTiPlqQlS91sSLwfJ1xjAHvG5CFeGueMFiSfS54V65joGHmVRtq1oBCu"
    b"o3oyP7uQ2KXbehUrq2n+5leJcqiQ/MFNrZgAm98NXgH5qiQBGSWFQAkodlUQmblE7NHbQzjp7MRI5q9MwcSJv8aeXnf9S1hBHSKT"
    b"BQWmo1wSTS58+EM3HMpTfDl4XMO1WLDnVlJI1o7d4LEDhfMqVTiBDLQ4algQgevS3wS2fmW9g/rwckiIFs/bRZwOz7a88gv4dM4a"
    b"kpALvddj3erL0Ur8LvDgCCjbGPzEom8Ck0E43vKzdJQuCxbL//rYxgObrFOz4h7N79fzwRI5l2fE4JfUfOSjOUvrpKeL0VRUM7nX"
    b"FLfi0UoTabiMo9pYy0JgLw1714syYznXgw2HLOJ8Su9eUJIzFkkBPkAZECbfh9Jn6dRMRbkvzuu2EYHJwP4gsmc71dAFzpwkkF+X"
    b"wz0sb7t74sHFwxl2gO9un5oGiAgCE2PdtOezYmoh8lEc/V8kA3s3v4NPz1wKIfyhhzjW3W5TAdbJb3dstScLpc3o7sR2PQWbr7O6"
    b"Dz7koO1EF2XfdoLDs2YPR46WVlrpIbA43uW4csmXTjkzBc5/gQYWcW3XEJpC6mDvSeS24ZrVOHoSnDtxtdNUUoR68SqV+xS5ubR0"
    b"qLQQ0ZCUtTobL3HX5GWxTVjQG2qcjnULiqGqruNkS7tXZr4NVgZ1LoP8Qcmt10oQ8RgW+uVxslgNBVuiRd5ZlJPvr41XfZcvohYF"
    b"YYsKCIQTVFJ/pKaSOzCfuMxddXNydwfV231ypPvSj2TAhp2rbyxrV1VXDEdVace7SIRmJFeZHG4o7npOYrvym9V2gIedS1axE80u"
    b"BOHozLIwpDg6IHVQ68hJpWQ1Wk6nO+01LIjqHZkOGf0IAOxH7W6F+mGRptkGE0lrq6JA5fJbwPTkJdW4y533FqzHyhfkmCs1JDK1"
    b"nn3f5gjtK8SiL2lMcVVwPQUoVxBjWkdtANbA7TWETFd3lTg/ApXJzk2oV/VCKiiEe3N7LbCS9+rKNesR9XkOD1YwkPdJdcMcFKw5"
    b"GqHbcGbLVVqWEU3d65AARX9X0PVeEQXh6wGfysNQ0DAzNXpTLTDXnCA+ov6uGupTcWVMjKzPqN18usxbfWV5FK4N740yFRFTFIro"
    b"/ispxMQxPFk/VRmlBjtnZ+mW+1Vb3pYVmJllhlFfwHj25m3Ju8Kd2p19yCVvu1FGkC8LAJLrWZjp411QE0xGJv2AHsNIew5UPvOF"
    b"DosxfCJlPZgtmjcfyf2pvnE99md6rP8XHXRs3Jlx1wlU+860UR0IIZ0Rws/rkU2CoR1KII1oZrRZrHqeT/5zHrXve62bP7cG7hF4"
    b"QNKk7i+l4tk3Qls/KPYMXjff6WazSdOEOf3MERnO8OoYUQ5Yns+QaMCwH4nC2urhchj0CQM9aCXPMJYjVAXKP5VApTLGRdRvwQ4K"
    b"F/lmh0Cwaqy4ScgMiU7V6n7usJELzPNumS4aY3bAexQnMYbHoBev7ha73OBmpKzGTubP0gLnl+6hU6gFD0hSv22G0EiKSo7MtM4f"
    b"c+Ksl60zYrCZNwxGQJPahFWwL6MA3n0SXmrMxIBD8yZWcHvypyOdz9TRumzUSn5p7OKzGonnNPHhZ/LOX7hyz60Ga77l7HnYYZQa"
    b"v3TmyHMkTYb60c44ordcpbFdrD9qQZguUE8PPYz/q287u5oNNYb53RjfkmDANQhNStCcBh3ssSxyy2Mr12ElqN0IlRuB88Af33qI"
    b"difMj6Se+p3fHzuV0nztmBP6jJ2RKOSxxq8daPOI/zoWmNm1lgkUPRiTq9WzS/+6cE91mRF9Q4Baa2fQ3JXrmCXpGB+TLWxUWaPN"
    b"n1Gk+4DBGHXWtSLdRE2cso0tLJyEm3bWOL5DPgd/iWxYSlN6KTP5oDqDivmOakubJELfMCRBiOm29WrU+Jo72lQUI1CYCiLWDXOK"
    b"800SPiQ+vctZdqalrG5VnNa2QsDGxdfLy8XzaWfTTvpp3mGZttfYw9cN9CQJxBMLOT++boFsTprnJ737WAuXxo876xnD97RDy9jK"
    b"etf5I4U+wOzTPLhsvvi1kv5y/99yWQnfKusv1XAxRsf/uXxPrXfAWJ5uCBxjjqk6EuCO+NmQPFMvkDmb09qG2/t6G8USgczJpTc1"
    b"H/18tcc4IgFHj6aLfumQRBgzeUPpv5m5eT0xLA3FLjbDdzEb/azUWYQfI7CzAxwvOKk6B5PKB0rKr0LWDQwi0rNluLF2u3T6uLS1"
    b"4J2oswr6HpNN9A/bxozPOi4EyjkZGy47mzrRNY1EG0oiTAKtV//cnHEuJjvlufRmXmhn+MLq8G82XIcpXlwGvNjo4jckwfMH7mTm"
    b"qhpc5WjxQEcQcqsJ5W92hqr//qR7AeuDEsxKLKyOQKIV9OXMxv2Eh39ALpK3cQemIjdLhh6HF6UouIZWadP1nqe1Oi+6RXqHQKFL"
    b"F1KvJbN8mhiitguXNcHK1OrHLfik94LMkPv+Yt5o+f4Y/D9AIn8vim/7y2ZmxZyzCabBMAhkxmgHFAs0NIUgbkernTbFWsxbCAp4"
    b"uGEjSsUIrb6/a6wNHGge2Rm8RRTpPWVDL4M8ZwIypsZyBjP3cnmNTbmMQfR8i7r0UD3njpP3pb1BItL6ehSAKrcH3T4oBdDSzq/e"
    b"yXleYIO3eVXYWf1vfQbwHEEwu511NfZu9jGr/2aZ5+ien0cEbt0X1ZxGx1ljgEf+IcC7kiLQ+/LkePb3PBfK+urvqUdSmg7uqFfl"
    b"6lFtLMiYrCXn5bzQ3bC0No7ODSofF5n19PX7qj75KqGqIuXJJ29LWBXrWsvabUHDSr8NGCHNWAS2mdpd0pKGSX1PCP27W/05VMix"
    b"gvNg/2uR0XRxQWtDvwfBDVojt40eBQWLdlActnvoz6RKznrggMzgqcu/NuFs9MzqWErE+LfB+rsMG0hBNv+irBvsixednCRUKsvP"
    b"yLQBQuxymA3UKdAuIIFp4bTGe+qD0gHngAvCqBd8glYVCRyU57MwI4OOrE/bXG2xxNYspXiWatzOw62xhxEwOWLXIrnVYQQlI8x8"
    b"MIb06cpVdXP7gSEvU/QgG+moEECxFwY8/rwt4MrZlr4fEc8VluV11Na4J3tewQWvqcG4QHPXNqGg1ewIfyAU0SzJteQNKyZYQJ2C"
    b"VuVSq4KTFc0iESNFeqCY6kJhGuWWhKO3XUOn7Sa24H1eBSg0jhQ7GeDc7Ex8Vy+YJsBocXwbeoqvGupVZE4v3/JFnpkwoDLio7fy"
    b"xdoygCFo3gw74H3WDyzy6162ub12aO1uoCchSLx9cpr0PTkey+NNuh8z23qKVAStah5/GJl5npLY9awuhkvefy4oncFWJP/fW/z6"
    b"tCamFIP1lYdW0TylyJeYk6Pkhf1tq8KGRw3Uas7on418Gsdp14H+WpLrOTGXX8WH2iMglEtUurUTv1gL08pjrgNZbOoBMJ2bHDhR"
    b"3lBKI/4AwqkWVJnXlffkrQgBZhA4lAwzudhkVNK0XXHDQAS8/JMZoaaeUFHSwFhknhpIsyyvqzPHeHT7EG7CCuky7OOYDJV9285e"
    b"WyGKBVjxHn3VwZoSqWDWzK8US92eGr2KcaNZOcAHf+xKBqwtFQGe98oSw7T7w+x74X+pjMRaE1wuTUY10MulTC+EI/VJWA0nZIV/"
    b"uG7Lx5//UlzyV7sYtHZ3wRaZxWk6Y4fAzQIU8Wn/U0MmkwBqgUTqGvFr+OC+gDWAJhJCnGucPTbXsGoeVlwtihnrHT+MsGgp8wqz"
    b"orXjtglPyd/y/F8tRSYJN7fc3JYZpvTQwOdJjus1TEYYoL5UpBzl5e7aycjDWZmd8k43QlqiOFuX8a8A/AG1Gf4iYlApOfvwJx4b"
    b"9NDtehrV+hD/Ujjz4hTEBSp9640wPce9BW7e5TP2frSAPM7fbBfT8T5iD+/zZQwn+Cx1wWRrHlQq/hW8hpm07haWd2LNwBQITu9r"
    b"XSARX2/Kkp94abSFbQM52xvW8dD8BjVyIxYpbK5ksrRUbBh/EJoQtlnv3bhgryTxiKTlRvk+SQfDYef8huiprK2XSLWTRHHPDivo"
    b"ZoqcUqHzTNbuOFRL9aAIMwQFvgmh7GTf51QPDmEZc3a21zlI0YwWNFpYxyukQCbTk1q+be5hWQDnlJFoOT8RALJm2QTtWOQZWcjV"
    b"eDgH7EL3BGzQOdfsjIY4mPEr58v04EiTHaPnc5NiUuU/9THq6W8z9Au3+HK3/9KrjO1EnOcT2uAa2AbAB0dMV8zZqM03G4IT7iDl"
    b"MH7Qui8Iyg3fXIbcZ+5r0ZDeyKFbEeFfdJkR6D733gwmsjMJOeX4HozD9z+D4OvloQiXtc2Bw0h1zjfsncgms/RIHk41a+6Pp7N+"
    b"zS+4TEkrOWQrbqPLwjt8ZIavIRLAQ3rGVdmCgrVuGexng76+Sm3crnRRXFMpML3JJKEBIbCHFt2q2HO0nfrMRBDAwOiwF56I7+HQ"
    b"rKM3sSGNMfGrjyyzWBDhf2iJRyjk6aIAskx8B2AkYH4AAZxZm8IFAJF/7xmxxGf7AgAAAAAEWVo="
)

if __name__ == '__main__':
    certificates=json.loads(lzma.decompress(base64.b64decode(CERTIFICATES)))
    for chart in ('tetra','pyramid','thin','thick'):
        check_plane_identities(chart)
        verify(chart,certificates[chart])
    upper()
    print(json.dumps({'interval':['6','14']}))
