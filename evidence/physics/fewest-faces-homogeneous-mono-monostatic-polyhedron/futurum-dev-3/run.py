#!/usr/bin/env python3
"""Exact certificate for a homogeneous mono-monostatic polyhedron."""
import base64
import json
import sys
import zlib
from math import gcd, prod

DATA = "c-m!|O|Big4TSgNu`VD{e^j<&c<=^q76d^OWD;cW`HIqUEcs5%?q;hgvREt~|L5D^|N6(@{`}{+zkL7x<<@hx^fg9V!&_>#<Zd;Uy#Icr?_VwB(rPkq<}1xSOPhAPv}JkJ^wqns+<U4vt<-!wjao*}>8tj!JkP|3dK><$Q+1n_b>>`^Sd!H-W_#jcX?Fq`rPbCFYZBtTeR>_OYh$%^&pnmiX36Vv>XUdziGXafrDm&IzM~#2#8T<Y8!`3NR`%ZSg_?7(lvKNqGIHv(wz1mfQwlNF!Pc6$VkNOkeb({3inXCMc6XoY%jWXA#;;x^zpUvj)O#k`IF(vR`?b`Z(-)z9wbe0Ms*Q}-6%<A4q>`mdo!Y>ctw}b2%XhQ70wkrVfSu1i-y`B)GnFfZK6*{$yRW;rUu6~VLpfjvd8#ViNX8xcnyoKl>8%Va!b>Zw%{!=K=H_?}pLNVk?u!q*wg*5ai+@e$JGrEhon8Lw(K?t`K;DR%%2Or-FmKpIt?aY`gnY122k+&^Ny}h}F3AN{dt&M8_4b*ifJIXRjVh9Oysh1-T)B}#qF$rbs;>gP7jI*X-guql37l%E=C@O2BR2GnLGsp2W32Tet_Zh_h$`S-EvMl%dw!rhsP^D<69gHZW`kVUJ4xgZ#JZZP<O6j2d)_c9bph7J3f)Kn`Oei_v)jw6E1Fb!HYZE11rWx=Iq-}v;6HM+LUb#Nc=15#Py}>FCP$O6&sOG(O4cswkZv?Cb?$Cd`6d)-iPEjKV4jsDZU}1J*#wh{6j;}3)C@0}X=HnH-ndN;vQV(S3c&0)RxGHf(jd@_oJg2^d1_4VW)k#xDyK~QtZOCU!(XBSJc})spwllG=MhPvNk}MQAo*nS?xn(x$Vpds3YE~{YGd5t46^`=S3-(#K&IUrgR5*p5X9B`-dI`v?o0Ta!7zhr8Z1IviP7)f7f6@NmsnzImZT*rxWU^%oSS-%98Vgn(V(L}c?996`9*`mUY#MA+3_<|2DC+0)gXcN#bE4Di_<GiP^D!tauoO+m9VbBy~4;wuYo1XN4n^frw68h+dxMH!*B^3pm6o>IyT~pmIV!vIL{w+mr0c<J0nZ5<52-_<C)BKzKL=hASV`TQz5tuw%~`_>k*8hJ$tGA-D!l)X3Vd~)QWYebh!({6anvm1bSZsezxfpvOees0aYN;c&N**<$B|>OmM{3ncZs0N!g0uokn_#@<NYfXdCLHG2dazdo9u3d_>62kk6wNR2_s;q8tod^#{5GzJFLG4<bsi+pyEH@a1|(i87t22^3B<c1BaZ5j)_>Dmnr`=AmoQ1P>=`+Lj^C%E|zb2885SNT`}xGuw7aF=dbN=fk3qG}B$T=pe#p+JkAoOJ)wQ5$+<_EGbM5D)O`}smTmLCThtdZGd9sW(W{Z!pU}xqB$}!KXZiL<{ZPGOy-D)jh6O!F_0zQif(pOy6J9o;q5iKshuNRl#S#C!E<vK7-R+tju09HGGva~qg@LvL&#~;7Ay+fDs{~Lp?~<HCj?1EGCR!u!Y$W9NzpY!IijKJyhmge@8H51m5APr_Glz>LxXx6a{(xW_Gpl&7a4P0#@^w3MG9ieBY=f3kvZ5!1qlA|zgX+?8t5vM&LpIwp$+2ZJ0O{IGh~~sCgFxxY5Md_kI00jx-rZ03c*D$T-!siIGLnv8{iho5aFzPO|^<-rJ&Pb<B);5`Ex3v9%wNtYPF!qbJBDlHy5KwFapX@sLj}b&+>{5h%CfZ5xXx*5+=rPLJ8iiq2^pX8ee7y>uD64AOsSGYVZ?lk+Ys(><$Si)sGrUXh1phZYL6>WG-B4D4~in8+S~rikXrabkf#{bAj(UnsnzZ#61`Xy&?_g64(#HO;LjylgOY`rauR!XDRA2rNWEOX4)I49R~gLJ?awhk>w00jyZT;1jmS;2{B50uB74uoreO@YoU3k<elgl9WgJ2kEs#GK@j*T&(65*@2PYw4jHH>a=0V{X{9?BM2%}x8k1Yh(MivE<iHi833-v(I-w&MU#=y=l{l&)4gnLDu`>H}CWVXu4A{ys*U$#^(}f_HsH7d}OlAki_bIL4=TiwfTAd7`y5MH|+A|>8km?hs<EeRMj1i5>dlrj-nORPvI3YlVexHygnejN;OI*Th?ws3ikugXRgGis~I%}oHaU|#Z+rb8n!5IP7l%>KD%1<;<7QoRj1GHL>6FvvQdmS|}#LC1sJ|<y<z<tJ}C?jS*!jF#7j}8E3y?U+<>r1Os8A(~FlrLYOgRch(0<4@{fDl;Wcr)&UX3@k?g#&hrw{;Z0kE@yuk{PBs9qob6Sij=qNBZ{fKmYNs_~{1NC-GgeP(z3u{h)H}t_SU0=+TzTd|oMtD~(E~%G4`JeclK!@_<?6-7FmpbA;Z|ZQs&^e^b}KYgk%Ay4urL9fI8XJQp(0{r=Mf-|l;mDIUeO&lr14>s%<vX+JOEfgTeQLAav@snEyAlvjArE@Z=Y0uqbt1OS?r#<{79>XCK%*0oJqdpk1`n*HBYHCl`v+0C|DKhB&m>nCYhd+>Vfn58v(giMl8g{nf-oj7a~+aqcig=OYCHdH3FM{!2o<~;9V4lR9b`G1`8+183G(eiy)&MjWwmgns!z@2TFpyFYuKoLhz<0LZtOmE9QDk<VfWtR>|QtrnN6tr`}7^wZ&+&vpmMf<ibJ{UfjweNK}V#Qo;+ZNSZIrn+tW7b^`=3k8e*a*9fbYN&6_%_FeZT!56c-j**jxx}H#J8WUW3PGMMK!1zQ3KhdeqI>iR6Y;Zsh$R`7EnW33L^Av2il`&<HAqG!!{zzw)@)Q#qC{*>Vea_%~}rfq87Ct^Yj92&jk9I0&Ju|eCOPz2Dr>c!s|~Hht*=l$c$!kQUB?&rgq!?sUt#J+Z$S+=X?6~!}dpP_l=*s0=+(6)2H=h#-=|Peo_;Hsc+`dnV*XJrVEXh(=7|M+BRCCF}Mvx9<y(-V%kZIMXR@C9pECy_d8gJ9j0Cm@PbBBsnyTL;n*SVE&OgffIPQtdK3aiRg8AR1m0%bR5u*UHqe=H`dvLRUs4<g`mqoH$!wcEFvTP7m}O^4NAmdDC+fHk(fhdwn3c~(J#-sxg-?GTl+$2bNL7x{eJT;SECPEpflgkz>?RoT+W7z%G)Fr=)6a_7^l9u+LT!QH_(>rNo_(7FZ_ErLZyQ0FqV>;R(fio;oCh{>UloX)*LYyt6twCwHAs#}pe}M9ll4Q-&_~(HMr*fqiaypxU)eTbY|-HIh?_<CHaJs=qCim6ybME-4ZOA?psj7`7tmvsz+4NoMEhgfZh6j|W5adnjj^q^SJBUY`W<zfbtB32+ibvV>3<=J-L@@M`Zo1L-#m8@V`FNqb5|RVU55REKgi!J$H&IL!-SC)XSBM99(JhC^0_}xhIJ7-R-e(axRm{d&cXe>A?;WX=7$J<MT?D%!nN&nz$tSaRE@L`Fvq6cQL-i?tmBv@Id7Ad_j^pEd^859(bhJX$`&Nsv0=#d@mcMoP;_CN0pq`xsL{`r_&|IM=@>Yx+g6%l8>_}P$}!81SKgRGyITuw!9TS~tnH!lj|)>S#ss+AV?9RP+K-4q{Q<rE85^c#jCM>^ly6flS+<D;3MnK95ZAXEswi(;J)O@QN@PHvjBiX}d3+ZGB<^Mz(NEi==0AS?_kU8t3IG"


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
