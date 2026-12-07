#!/usr/bin/env python3
"""Exact certificate for a homogeneous mono-monostatic polyhedron."""
import base64
import json
import sys
import zlib
from math import gcd, prod

DATA = "c-m!{O^zkG4TSH~Ydt`J6eVA!(F-qTXBdWUcw_kP{(@39N}9m{&B~{wL^2o*<$r(t<8Occ`yc=M@t2=Jy|p@LP9Jk$rR3yZ+bScKy#M=^etufZrLCGiqgm^2sm#9ex)v3$Ij@<_y5~C5XRhX}&dX74t<N!Wv_>&@vze{t?`vAO-g-}^SnWewtY#zE%a8RkSeHJ{`s!9w&%=tBYf&k))?#V#)5;~`mk@79qm;4YHJdm}pPpyw`F1p?jkP?nr;paOsB`*jjpLwI9FQl=M22h6eb~LqY`RwUHrnikwCA>X^nKOnxs8m6UPwk+i9?t1dh))=I1a|t;%XGH`<*4DlBH|6+?8#zk1u;txr*xjDQo7IE#bG%b=A$r;E=4T(`uQVXt9~ysVwBi+f+!yOLdT7)%xYA`Xo0ijpb`8L<cQ%T#mq&k2%w@tULpx%5m=SOLH4_C4%<s?73=nzspt!fb6OHBxJT)bN12hsu4`35=qg_N~TIKtB;xA$h_d9^kq%Em0X((f7hz!tfRKW%sW`>bVz#|0CcROjrst>?g=2QHt&)QqqI{cDVYS~sZ4x6EwDIwuW2;mtjRLnlJEKt0x4v$QV;{>oi(c7_cZ{S{}+3CUaO~pKfkk7Z5X~&Rk0$+vy42h?x)ZAm26W^(8f=LFxPr8o4xjyYN7mD;9u<C??rQzIhPI%XgLVYCiKmxZNVrI`v6!UBY=c2zvAcbEGGHTXrv04WPGiMBwC)e&>2-!q|&MhYI_#(q>=w+!bbq0gRh$<S6iZ&3WYRWY7vCk9{^aMvxz6X4kH3mLAdvRoB*;?UKXcg4U0y;;bue4Yy?%U4)HDdh6?WLHn;`m`V@MI4#8E+6zZXOU~PjRXA}5Y1b|z4TvY}`tx9>JW<zvZ;jnvA@3k()?vt&>?*zB*{?0J2citzR^bkbQdd~MOaf%LLi!m)M+S9vVKmpj0Hq1XWktxYlB>vF*T2#VeBp{qP64kxy0b{LBxmzBzTu;>5RG07UN4Mv|hBw+a*n%R~Yf*<Jz=puaY*a(dOf{Y%0g0OM!<wlafC32MhV6%jhP63np%<IVPgAygN`9&>MgvTmd*8TaVE&2QN1jI7SX~J{3nZ}9GfW3D31*evWjxbM^rx>IlB5{~MG|NuJTTwavU)c!(_wUa6=KCx7Ni)yvt4IbC7A(6ZEB<b8m?tMh@>kDX@TTK1~34#d*1cW8LXl;s^;#Tg}Pn178v!e0S{<+Rpw*6kxzpaWI{q>EXa*B!6tWMgV%dJg9e!BP<AU%H`b-0NygT!7IT3CS;uo6rVslA%BDst8OAlc#m@pqkb0%LgQ%xlYp)nXA0%~i%m@a9ZTx>rFtM&gtwR!g#-yT8Jqt(mU{#2uimsp!C)NiV{K#(5)*4h>z8VR;xgSas5YRvq*nknJqBAk?u4hr+!xLD#6egiP;_qW{3i%^4XXXX0(J<|XHM~JVkg7{!Q2_$FC)*5Iv;i%Kz6)CZEGe}7=uuPQ6`wRGwZ+rO?_kFh6I5;Qts;ZS7nE_U-@!4d81r$sC{$<5{`8PjP#ANP%PAenEMYc10||lT5pYncCIxh3H~ERri^hnA7;_F5gpi&IQ5?+>o?KaE?t-`0)~ju3RRu?rWDQ3nWA+FjR0twMi(qYp2u&eXb%$43GgTEt5|O(E$~}*W3Dro`0?3$IXyMwQ+1`;+knC(wC2&MaAvemc{zwSaiUb4w8vX#vpF0asCd+y@TtpDr1`?0df_!I5(_tJG0@o7IdDA0j<tS;vHqy}C0XXy{ebHAf&PXGecosRj9)*<YO8SgO;uc_H#-gse^Hav`IrZT<VmyEk_@q3F4dnr40p^(KDAzxUdcx$-I1mM=2(+afU!end<`@i8S7Xqk?`C<Xqg+eout^<I4#WiCjz_H&&P&peb0X`RnizjR*l!*;y$>@HbwmCH>xXWn>h>sL<Iqyjz?e^iFo0G_3T7MBlOU1jTE`v?m4KI`q#Rk3?YU(^=16O%hh#K5ESLFo5U)=){D+cF*B~vCtEV97u+W*H5Ugq3!kLd=Cr5><Poz~Ap)x?M-}6eh5e2ehSJOp`ER3hAxj(NM4QR|s2Q~pXua~j92aI6}+DBr<)^n>tQh`}rGfg?h6Soe(g;>}1bR=$Q5-OY;d1%jxpdl2L^p};U`(Kmehq770m4S-%mFuMHBAxHj_*eSzpFjTj@AxL6t2Q~BF%h}i)HJs>e?KFZRxlA$$OLaP8Hyaflx;_}=Q$7en^XXx$8vq^D1O$&ADXJpA5a*tY)dQ3wkZ18@>RdL9)lL}9e0SZb!<x5w>8BZduz=3bv#L0{H@@Hn%dZ_p=NoW+qC1u6d%XlCL|S4$#|Q;O%`-Hwi0XWHsgZc&*Ssnl4X&j6gci-lG2?|{$Yh;3$I_MeT9bNw4EGDKSwujv+BaWP1Ii1X*E?iux(QsP_Io94T#dyC3CcGlAXCNptN%a($uuR&8WqBto8LgrgnYF^C^0byI&McZ^nypHtB2tkdHZbX=Q5cZIkHY@Vc7sw-|a<dndKT4SVeB>kq46<&P@yn~In89Zc)FSmX^GT`^8UF<BZwj+fdv=GX55z-HSNu=W;#j%C|C`+A^`HQUzWnzzln?K~Dpd)(3k9>=W52Xg^n1;AwL6JA6laD0WG)`5z?*@2bw6xb;9Xc@t!Y*SdN=V{rn;y%PE9`%@W*B`SVFj;_U#u-3TJpjQh`?aojfXg-o8~H`C0ldJVgt;H!4WX@Ttv)0iztT3oQG+Sb5x5e<0zN~a3NWHlV|vwX3y!e@Tj&f7BIBT`c}!uq9h0c%HigV!6m0p~;HBApgAh|f%eGlgD!9i9Dr+7aEVW}Q^ZjedDUH_FI5h#(O#?FNa^I#{BX1Lw1==vhU1xzGc<42-XYs{PrX7<??lKM)x3z7$ZNFOZ#jiuD2oH!3iW;?xZ%54XV~$-V%u#klW!7C$OfX^Vn1?^~+B_B2C$Ie)CVp2rPj~UKRNlHxiW}Rio87miE<X>&Puo%fg4LAG)3Ule?6<gR>*?<FB72ud5^HB)rYhBsO;sXe;&bY<O)>R2PuC`TQ$O<8Hl+{yF$wO=0~tFWRKu7;5<Kl}Eun<nk1ay`{rrT@oYnEpQL)!o1UaHvaY5CqyMuHEOQmnK94DqN!>VG*T~R5|zTeW*)1#QS-><r)>;u(s5acp7BI~v&!s^@9EyuU1uWjddh%fkk#qY<|cX8XM^n{<M{(G&a@mT;;XB1z}e74ZH0}*Cyq6lq6xVK1P-=^(&_0gyAlao{1F_s!*=sfhz5k)FxcV;M;b$%!L>-;V-g)5RV4h_XUVC@6T_H#0qde}n2^)EvHnC(cH5%KSqi%3g3kHvO=%yJYBico9DJhpytJAaIMUiR%LI3caES46igm0W_n^h16nI{uh`-kQO+eyn^p*MhCee*N$N&U~Op"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1] + p[2]*q[2]


def cross(p, q):
    return (p[1]*q[2] - p[2]*q[1], p[2]*q[0] - p[0]*q[2], p[0]*q[1] - p[1]*q[0])


def verify(data):
    check(isinstance(data, dict), "expected an object containing planes and verts")
    planes, triples = data.get("planes"), data.get("verts")
    check(isinstance(planes, list) and len(planes) >= 4, "expected at least four planes")
    check(isinstance(triples, list) and len(triples) >= 4, "expected at least four vertices")
    nf, nv = len(planes), len(triples)
    check(all(isinstance(p, list) and len(p) == 4 and all(type(x) is int for x in p)
              for p in planes), "each plane needs four integers")
    check(all(isinstance(v, list) and len(v) == 3 and all(type(i) is int and 0 <= i < nf for i in v)
              for v in triples), "invalid vertex defining triple")
    normals = [p[:3] for p in planes]
    offsets = [p[3] for p in planes]
    plane_keys = {tuple(c // gcd(*row) for c in row) for row in planes if any(row[:3])}
    check(len(plane_keys) == nf, "zero normal or repeated supporting plane")
    hv = []
    for v, (i, j, k) in enumerate(triples):
        a, b, c = normals[i], normals[j], normals[k]
        ab, bc, ca = cross(a, b), cross(b, c), cross(c, a)
        w = dot(a, bc)
        check(w != 0, f"dependent planes at vertex {v}")
        x = tuple(offsets[i]*bc[t] + offsets[j]*ca[t] + offsets[k]*ab[t] for t in range(3))
        if w < 0:
            x, w = tuple(-z for z in x), -w
        common = gcd(w, *x)
        hv.append((tuple(z // common for z in x), w // common))
    check(len(set(hv)) == nv, "repeated vertex")

    def edge(p, q):
        # Positive multiple Wp Wq of the Cartesian vector from p to q.
        (xp, wp), (xq, wq) = hv[p], hv[q]
        return tuple(xq[t]*wp - xp[t]*wq for t in range(3))

    tight = [set() for _ in hv]
    on = [[] for _ in planes]
    for v, (x, w) in enumerate(hv):
        for m, (a, b) in enumerate(zip(normals, offsets)):
            gap = b*w - dot(a, x)
            if gap < 0:
                raise ValueError(f"vertex {v} violates half-space {m}")
            if gap == 0:
                tight[v].add(m)
                on[m].append(v)
        check(set(triples[v]) <= tight[v], f"incorrect defining triple at vertex {v}")

    cycles, triangles, half = [], [], {}
    for m, vs in enumerate(on):
        check(3 <= len(vs) < nv, f"invalid supporting face on plane {m}")
        nb = {v: [w for w in vs if w != v and len(tight[v] & tight[w]) >= 2] for v in vs}
        check(all(len(x) == 2 for x in nb.values()), f"facet {m} has invalid incidence")
        cycle = [vs[0], nb[vs[0]][0]]
        while True:
            a, b = nb[cycle[-1]]
            nxt = a if a != cycle[-2] else b
            if nxt == cycle[0]:
                break
            cycle.append(nxt)
            check(len(cycle) <= len(vs), f"nonclosing cycle on facet {m}")
        check(len(cycle) == len(vs), f"multiple cycles on facet {m}")
        p, q, r = cycle[:3]
        if dot(cross(edge(p, q), edge(p, r)), normals[m]) < 0:
            cycle.reverse()
        for j in range(1, len(cycle)-1):
            p, q, r = cycle[0], cycle[j], cycle[j+1]
            check(dot(cross(edge(p, q), edge(p, r)), normals[m]) > 0, f"invalid fan on facet {m}")
            triangles.append((p, q, r))
            for e in ((p, q), (q, r), (r, p)):
                check(e not in half, f"repeated oriented triangle edge {e}")
                half[e] = m
        cycles.append(cycle)
    check(all((q, p) in half for p, q in half), "triangulated boundary is open")
    check(all(tight), "vertex absent from boundary")
    edges = {(p, q) for c in cycles for p, q in zip(c, c[1:]+c[:1])}
    check(all((q, p) in edges and half[p, q] != half[q, p] for p, q in edges), "unpaired facet edge")
    ne = len(edges)//2
    check(nv-ne+nf == 2, "Euler characteristic differs from two")

    # Signed tetrahedral fan. D clears every vertex denominator.
    D = prod(w for _, w in hv)
    weight = 0
    moment = [0, 0, 0]
    for p, q, r in triangles:
        (x, a), (y, b), (z, c) = hv[p], hv[q], hv[r]
        factor, remainder = divmod(D, a*b*c)
        check(remainder == 0, "inexact tetrahedral denominator")
        determinant = dot(x, cross(y, z))
        weight += determinant * factor
        for k in range(3):
            moment[k] += determinant * factor**2 * (x[k]*b*c + y[k]*a*c + z[k]*a*b)
    check(weight > 0, "nonpositive signed volume")
    gd = 4 * D * weight
    common = gcd(gd, *moment)
    gn, gd = tuple(z // common for z in moment), gd // common
    # gp[p] = gd * Wp * (G - p).
    gp = [tuple(gn[k]*w - x[k]*gd for k in range(3)) for x, w in hv]

    stable = []
    for m, cycle in enumerate(cycles):
        signs = [dot(normals[m], cross(edge(p, q), gp[p]))
                 for p, q in zip(cycle, cycle[1:] + cycle[:1])]
        check(min(signs) != 0, f"projection on boundary of face {m}")
        if min(signs) > 0:
            stable.append(m)

    signs = [[] for _ in hv]
    for p, q in edges:
        signs[p].append(-dot(gp[p], edge(p, q)))
    unstable = []
    for p, values in enumerate(signs):
        check(values and max(values) != 0, f"missing edges or degenerate vertex {p}")
        if max(values) < 0:
            unstable.append(p)

    saddles = []
    for p, q in edges:
        if p > q:
            continue
        e = edge(p, q)
        ee, ge = dot(e, e), dot(gp[p], e)
        tn, td = ge * hv[q][1], gd * ee
        check(tn != 0 and tn != td, f"line projection at endpoint of edge {(p,q)}")
        if 0 < tn < td:
            radial = tuple(ge*e[k] - ee*gp[p][k] for k in range(3))
            sides = []
            for m in (half[p,q], half[q,p]):
                w = next(w for w in cycles[m] if w != p and w != q)
                sides.append(dot(radial, edge(p, w)))
            check(max(sides) != 0, f"degenerate normal-cone test on edge {(p,q)}")
            if max(sides) < 0:
                saddles.append((p,q))

    counts = len(stable), len(saddles), len(unstable)
    print(f"vertices={nv} edges={ne} faces={nf}", file=sys.stderr)
    print(f"stable={counts[0]} saddle={counts[1]} unstable={counts[2]}", file=sys.stderr)
    check(counts == (1, 0, 1), "required equilibrium counts failed")
    print(f"stable_face={stable[0]} unstable_vertex={unstable[0]}", file=sys.stderr)
    return nf


def main():
    try:
        data = json.loads(zlib.decompress(base64.b85decode(DATA)))
        faces = verify(data)
    except (ValueError, TypeError, KeyError, ArithmeticError, IndexError, StopIteration, zlib.error) as exc:
        sys.exit(f"Certificate failed: {exc}")
    print(json.dumps({"interval": ["6", str(faces)]}))


if __name__ == "__main__":
    main()
