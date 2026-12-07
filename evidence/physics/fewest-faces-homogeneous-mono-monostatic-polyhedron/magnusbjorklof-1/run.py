"""Exact certificate for a uniform convex mono-monostatic solid."""

import base64
import collections
import decimal
import json
import math
import zlib

import numpy as np


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def unpack(payload, count, bits):
    raw = zlib.decompress(base64.b85decode(payload))
    faces = 2 * count - 4
    assert len(raw) == 24 * count + 6 * faces
    pos = 0

    def columns(n, size):
        nonlocal pos
        cols = []
        for _ in range(3):
            block = np.frombuffer(raw, "u1", n * size, pos).reshape(size, n)
            col = (
                np.ascontiguousarray(block.T)
                .view(f"<u{size}")
                .reshape(-1)
                .astype("int64")
            )
            cols.append(col)
            pos += n * size
        return np.stack(cols, axis=1)

    delta = columns(count, 8)
    assert np.all((0 <= delta) & (delta < 2 ** (bits + 4)))
    # Verify the cumulative sums fit before performing them in int64.
    assert count * max(map(int, np.max(delta, axis=0))) < 2**63
    points = np.cumsum(np.where(delta % 2 == 0, delta // 2, -(delta // 2) - 1), axis=0)
    faces = columns(faces, 2)
    faces[:, 0] = np.cumsum(faces[:, 0])
    faces[:, 1] += faces[:, 0]
    faces[:, 2] += faces[:, 1]
    assert np.all(faces[:, 0] < faces[:, 1]) and np.all(faces[:, 1] < faces[:, 2])
    assert faces.min() >= 0 and faces.max() < count
    return list(map(tuple, points.tolist())), list(map(tuple, faces.tolist()))


def support_tree(points, ids):
    xyz = list(zip(*(points[i] for i in ids)))
    lo = tuple(map(min, xyz))
    hi = tuple(map(max, xyz))
    if len(ids) <= 10:
        return lo, hi, None, [(i, points[i]) for i in ids]
    k = max(range(3), key=lambda j: hi[j] - lo[j])
    ids.sort(key=lambda i: points[i][k])
    m = len(ids) // 2
    return lo, hi, support_tree(points, ids[:m]), support_tree(points, ids[m:])


def strict_support(tree, ids, n, h):
    # The upper support of a coordinate box occurs at a corner.
    a, b, c = n
    i, j, k = int(a >= 0), int(b >= 0), int(c >= 0)
    stack = [tree]
    while stack:
        node = stack.pop()
        if a * node[i][0] + b * node[j][1] + c * node[k][2] < h:
            continue
        if node[2] is not None:
            stack.extend(node[2:])
        else:
            for index, (x, y, z) in node[3]:
                if index not in ids:
                    assert a * x + b * y + c * z < h


def boundary(points, faces, scale):
    tree = support_tree(points, list(range(len(points))))
    assert len(faces) == 2 * len(points) - 4
    ray = (77191, -28387, 13649)
    vertices = []
    link = [dict() for _ in points]
    edges = collections.defaultdict(list)
    hit = 0
    assert len(set(points)) == len(points) and len(set(faces)) == len(faces)
    for t, (i, j, k) in enumerate(faces):
        a, b, c = points[i], points[j], points[k]
        area = cross(sub(b, a), sub(c, a))
        h = dot(a, area)
        assert h
        if h < 0:
            b, c = c, b
            j, k = k, j
            area = tuple(-x for x in area)
            h = -h
        faces[t] = (i, j, k)
        strict_support(tree, faces[t], area, h)
        # Homogeneous integer coordinates of the primal vertex.
        xyz = tuple(scale * x for x in area)
        common = math.gcd(h, *xyz)
        vertices.append((tuple(x // common for x in xyz), h // common))
        tests = (dot(ray, cross(b, c)), dot(ray, cross(c, a)), dot(ray, cross(a, b)))
        if min(tests) >= 0:
            assert min(tests) > 0
            hit += 1
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            assert b not in link[a]
            link[a][b] = (c, t)
            edges[min(a, b), max(a, b)].append((t, c, a < b))
    assert hit == 1
    for inc in edges.values():
        assert len(inc) == 2
        (t, _, forward), (s, j, backward) = inc
        assert forward != backward
        x, w = vertices[t]
        assert dot(points[j], x) < scale * w
    # List the primal polygon bounding each plane in cyclic order.
    tetrahedra = []
    for fan in link:
        assert len(fan) >= 3
        start = next(iter(fan))
        j = start
        cycle = []
        while True:
            j, t = fan[j]
            cycle.append(t)
            assert len(cycle) <= len(fan)
            if j == start:
                break
        assert len(cycle) == len(fan)
        tetrahedra.extend(
            (cycle[0], cycle[i], cycle[i + 1]) for i in range(1, len(cycle) - 1)
        )
    return vertices, edges, tetrahedra


def centroid(vertices, tetrahedra):
    # Decimal is used only for fast exact INTEGER products and sums in this
    # tree. Trapping any rounding error makes the arithmetic independently auditable.
    ctx = decimal.getcontext()
    ctx.prec = 100_000_000
    ctx.Emax = decimal.MAX_EMAX
    ctx.Emin = decimal.MIN_EMIN
    ctx.traps[decimal.Inexact] = True
    D = decimal.Decimal
    weights = [q * q for x, q in vertices]

    def product(ids):
        a = [
            D(math.prod(weights[j] for j in ids[k : k + 16]))
            for k in range(0, len(ids), 16)
        ]
        if not a:
            return D(1)
        while len(a) > 1:
            a = [a[j] * a[j + 1] for j in range(0, len(a) - 1, 2)] + (
                a[-1:] if len(a) % 2 else []
            )
        return a[0]

    def tree(lo, hi):
        if hi - lo == 1:
            ids = tetrahedra[lo]
            (x, a), (y, b), (z, c) = (vertices[i] for i in ids)
            det = abs(dot(x, cross(y, z)))
            assert det > 0
            nums = [det * a * b * c]
            nums.extend(
                det * (x[t] * b * c + y[t] * a * c + z[t] * a * b) for t in range(3)
            )
            return set(ids), list(map(D, nums))
        mid = (lo + hi) // 2
        left, n = tree(lo, mid)
        right, m = tree(mid, hi)
        p = product(list(right - left))
        q = product(list(left - right))
        return left | right, [a * p + b * q for a, b in zip(n, m)]

    ids, nums = tree(0, len(tetrahedra))
    assert len(ids) == len(vertices) and nums[0] > 0
    den = 4 * nums[0]
    # The exact centroid is (nums[1],nums[2],nums[3])/den. Enclose
    # it once to accelerate all subsequent integer sign comparisons.
    scale = 2**100
    lower = []
    for x in nums[1:]:
        value = x * scale
        with decimal.localcontext() as small:
            small.prec = 50
            small.traps[decimal.Inexact] = False
            guess = int((value / den).to_integral_value(rounding=decimal.ROUND_FLOOR))
        assert den * guess <= value <= den * (guess + 1)
        lower.append(guess)
    return lower, scale


def equilibria(points, faces, vertices, edges, offset, center, precision):
    def sign(coeff, constant):
        mid = dot(coeff, center) + precision * constant
        low = mid + sum(min(x, 0) for x in coeff)
        high = mid + sum(max(x, 0) for x in coeff)
        assert low > 0 or high < 0
        return low > 0

    # At a primal vertex use the coefficients in the basis of its three normals.
    cone = []
    for (x, w), f in zip(vertices, faces):
        local = {}
        for j in range(3):
            a = cross(points[f[(j + 1) % 3]], points[f[(j + 2) % 3]])
            local[f[j]] = sign(tuple(-w * t for t in a), dot(x, a))
        cone.append(local)
    unstable = sum(all(c.values()) for c in cone)
    stable = [True] * len(points)
    saddles = 0
    for (i, j), inc in edges.items():
        inward = []
        for a, b in ((i, j), (j, i)):
            n, m = points[a], points[b]
            nn, nm = dot(n, n), dot(n, m)
            coeff = tuple(nn * v - nm * u for v, u in zip(m, n))
            outside = sign(coeff, offset * (nm - nn))
            stable[a] &= not outside
            inward.append(not outside)
        saddles += all(inward) and all(cone[t][k] for t, k, _ in inc)
    return sum(stable), saddles, unstable


def verify(payload, count, bits):
    pts, facets = unpack(payload, count, bits)
    vertices, edges, tets = boundary(pts, facets, 2**bits)
    center, precision = centroid(vertices, tets)
    counts = equilibria(pts, facets, vertices, edges, 2**bits, center, precision)
    print(
        f"{len(pts)} faces, {len(edges)} edges, {len(vertices)} vertices. Equilibria (stable, saddle, unstable) = {counts}."
    )
    assert counts == (1, 0, 1)
    print(json.dumps({"interval": ["6", str(count)]}))


PAYLOAD = (
    b"c-rl}2V7K3nm63%^ywUFpvgH$k(?ywoE0Q0k_7|=B#8)$BvFEh0t$)*K|w?X#f*R`C`rJ81VJT>V#N0}=)K;V`_0b2JG1ZZ_q&CC"
    b"LRWZVRsHL!F7Gu!@hamjj#k#+{XbtAIJJMeNGJa5;daja>hKb>W!1u^Se~zsC-S6L))lpXIZY^;;x3r-GOWmsYj~E)5_A2@q7zI0"
    b"t~OP>#bR#FZ^&o-C$q<-lx@v7QtD20wqNSeX8%B61dE#Lb;8>BG@3jqy05}YUhccL)JN#<5xBJJ1ylQEyF}oj{l}1O?`Jqj38p7`"
    b"yDS2iuIcVtcaM$wS?z9hcV^zR&7a3@*UgRI>V32HJdDqfd$Wz<5LUfA(|cE2fKl-Cv))r94Vtc1ovog--s}ga*<P{FS9zo958Wf8"
    b"<KD=+1QAz`OX_}ovhbpy!PS_$Y;aq#!o{Otn!h)8xj?vC!Z!L7-FAZR9Z{RMPaQ8>Fk4C;y^%djYyfXa-#X0u^a<z$7;UIC)ZTye"
    b"*-87ZpkeE-`le`<-;0d9h{f5Gg~R9DJHCF-c(O3wW-!GrnY=MnY@s}Jsddvki5!QxN0&S5@;97U7&(;0<&>9^xOt}cG~c>YlMa6N"
    b"X-20vzPN7qxh5a<%JF{fEpg#fk<X1FFL8Gk{;Svu$-1Stv?^(~1a;>A#^8|rNk7L1aQ|Z|nVybT<A*{u`JY-jSOPBEY)O0c;{J~B"
    b"X`Su8{U^+Gf_AYjzG5DJ&2wkSZTNy+6ru55yT8d1UtH%K*5qe-d2%&&=(@=%!}3n%@q%!B8lO`ri!Qa*-Y&vNbjNr{oxV5tr7S4d"
    b"v8pQ8hzE3iT7S9q(|M=(FfpQ^7Gj;?2KEc8LxBcdcVnie>P?;>=ZMg1oDjM1`qDB0llQ$rTWb5a-99HDN#EGCUfb@j*6H3(LbScN"
    b"+2}I+BDSS=LGgi6z{?@;p|?}H+x8U<DN8qgD&P5TX^V|pu2!YW5?avZXnfU#<O=6a{UB|X;PNZw51KTrpZcktSV>*j=P1cPb1~5|"
    b"?F3YxW0yFl+nU#{aM+^R+i05RpL=^)PNQ&2#xv(F{{|cG(^^ZC0z2?!vkOojBEJ0mwO1PN^e;b43g75fe=E*KI<V}^RPKJio&$)c"
    b"J-Pa|lCoTH8oAva)xnGB`Rejf7r5VqE1)N(Jp)o$mM5<IwmA*6xD0D(j~<*|-m^L9a?K@+J1dR%m^Bv%pWh3yq_sqHgH<{QhfYa%"
    b"vL0SYH>|MwoP710%{_sAvuEOoy=sD(&y)*aIvVYG6I?bWuhUGuqp-essrsY)MW)0KvCqBnfqsXk+SNu<e9q=@36F^owPJSLb;Mac"
    b"u+*N`qU?>B+bLgd2L_9@2CLQGaEWH!$-VX7LvP2Nv<bbiTw;see&jxW#LzCPbah#a{LLWWA(n?<C0b=2_ld~PjV}xtUoeXC)Wy<Y"
    b"x$@F@NO)KAPk0KiC5|=V!7^e5?-bbkf}Zi7=i9nmJvq^*9rvC}H>pmZsnV5<6L;KQE#JQ(fQMXrIt#;tDgB_SODRYeExoPl>^!1U"
    b"nkg#XX<yqI!a<M_^#IL)<@^0KVUy3TnmYxbyl`^uG&?qv9eX14Yrfm%fsO4!i7U6`Z4no)`d+=?O-I`xhQC^C1v<B0Tfkef@eTSe"
    b"l6_9@il(k)+FdsJ+@UV^C@#B;c3gFz<ma$3k0jp%iM-fSzWt&{q`o3zypG;xx>~O|^l6)`=!>TEm-CM<OZZ$+t$CJfAMVNL*Ay4m"
    b"d$gl<I@W%8GJ8CL-MK8Ty~V#nhTUoS**8t(Bu=kscqH=(P5plTZK2Qi$Ew?&J+W53cB9wLT{WrSNv=gzz<}e#xIxlxm-e}Y-4jto"
    b"G@~&Q#7*t}R#gUBF3J8g{!*izN5puHBl4cjuIx=9-mfrkc8m(Wz-e~lY=XNF#<)Mt@<>kDv(KI0H6PeNVQ&~XuJq{jUKe|_KWcGo"
    b"O3G*b<BQ`yT=Ziz{L?-=t|Xub>Z)`<C<boX>}hiU8}ViRwLU59)|lN#FJeXLXJhu<=Qo&}7?8LIe(`L$(;>ENUE6N?Nc;zzj`2e^"
    b"HHR;k*OOngH1G&u1N{3djGX~w?XcfYPs+xmj%EROOlHZI@{YlPue%REowxOA{<`DMn}vHPTRt9rI4kWi`9WCrgIYjO%7}mX<K>(f"
    b"JL7q|Et<Ekv~h_ufqSN2s*UQ*N$-=ra0xhAW|@Mx%rhr+r0(d^{$gQ-sIq(0?5<+vGo6Otn9{Wt(z3cH4h_s3-99(aGIdGM)|3!^"
    b"$cKHV+`n$G*5j!eJAVNGRcddtZp*U70fP_R!U%rxgy8{EtWHFIOMPgKsv=9)1Hk%Nns~T-*9X&2$ezK_j%>Yx=Dh0X&R&y-6X&06"
    b"cJaCvojt0fh~uf5JFZ!|?~1rN_Ph$W5ZA7E#W@l5)ZP%o;c>skg6GH5ybmFEcqH$#X)=);L<Y_-Fkd)L4a<*oThgx9lOy7f99tZz"
    b")nP3LQ}eb56cwmoW3;lLun&UCnu6ALW4)}>`|pV(CDqF_)jdm^0-B%3)OAb&gV}d>U3>iHjKFC4(8b($dT9nAPgH)uqvQvHa-Ewk"
    b"_tqaslk*ZbilZF^3tpb+ZS(X&()Q~_L=9+rUf+&2Om2wZ5&hA}xvwW&Wpqf{#Z*P?Hre;7A$P-0Q`;bPH1e}%n(P<H)Jm&>gexbV"
    b"h7`fdIT^R|bekw+lecI$FQ1iEd#UFE?7Pg6K^;=UH@>7dF$eCJ9gR4&bZ33mAupAzB~{W_hnLN_dn}GSUJDG1Wfx4+gid-BTu+#7"
    b"JIS$w``+Qg%xj9A{Krp)=r`?e;G`F_WF^f_eR;{bZ!suCl(;zo_5D?39w#k3&2NaxVnljw7(YW>mznI<UxEma(rOZaH%d)o8KLig"
    b"rRQ~O@obme@gWZBK)_<~$Wq}$jIbIZc8bF%Q_A~QY{xcD4i*UQxii+(g`_IG{YuF8jo6}*b=mLGPy1(A<~#W;%3V3?zxR*3@gXSA"
    b"-Ib*4odbgJA|BD_tdSSaq-WG5q#^Y!Sa$R2V=bI(-ddz@ojz`rcb&89@aeMn4RYV|5E8=nf$Ec&c5q(KIp0Qi&)2C7kXH}R)wwl#"
    b"8>3Z|lfz8zGr67G{>}O1*I*4h7UJ>2vo+`I&J6_EJlGMua#-$0WcBMg%Rr{w==cjBY#r7lMOBa9D~;Zo`Zlr-$^9jSo01h<04>PZ"
    b"VP=5p7hB+PX5~TORS$u?@;A9R3iB$T_TAm)@En+wU+~st-*cq;;I&Pu)p4Q<BEtSJgHvD44pi5Z@ASRW?W+IuX|P;Zmech>!u!FK"
    b"VLQZy-;0gyIjMS5Dv@ON0<!&7q_2^e)V3|+mNBXCnRwN)5x@2*sbdpqhs&QH(Z8{MONz35Ra?6D@`2rSg){xLb%%S(7Eko@Tzjbq"
    b"PDkgI6)l~96(O<in7fL!sA7D=bZY#mTN;LX+O%EKi-iJ>%Q4q44&L<ciyb92wDnivB+T3C+B2@|0Dj-WK-L?VTlz<_oaRCy4w^SC"
    b"om`%phFaa-S0Spz{A^yzfmukd=Pa}(fF?(9z98B7RJz+8(&@alAepaxMm$-u;pJocffu0S`uGbmv;Nxg6Lm3Tt?#tQx$4J<mAbyC"
    b"yFWnNe(G@*;CbU<B$=O8Tl?O1L$7ABLDb7yx6&&~`H=eUcKI7jn?%`#G5ZzA^aM0KdDNd7JPixm%h^+ydAS>!yQTKP^uZGj)N7ps"
    b"?~YUDua|gjgidrnlNi}>gS2tja{D2j>oZzi9J4{~T6aJ4_i;@NnaI#HqBTxU(LGItRHGe|UUrZ+mUiD<_7*XT+@w5}bYgsSRoL?o"
    b"f2RX)Rgb^O_6c{Ir@b@GeQ`D5`%d$*Ve(tq(sAG6z_|6BTGE@^=QQIL7dYF7ZR98KFL`QtG<z&7&3Np7CZhW;^hi|So}1j>^X?lv"
    b"lagN5Ja(U2xHx>$zK?6Nc|*<oS#bEiL(u(;P4}}_px{on?Om3V%Eue;baUiSdAu*&+hN|=B6;<ELMeOhXxHv$ZIErdz*$VfXViT="
    b";^*P9slxZs!Oa*}?T*hZ&6&C(8hhk}qcWA5!+92+wIjB1HPd?ZEJtaBmzHA8oqeC?%|Y3v;D<2*?s}^YezN;$*|gHf=lY+fRq$61"
    b"NBdFCarB$9w4H?`4|bEROS)Wy%2-%#Qlx~>C`ZH=E)LFy;~fsm)Rz*}bdb{HUYnbIZ)V)(uiE~hU&j?xui)Ac@O?T?P~}0ml5Nrx"
    b"w}&n~rz!Nz*uMDN55)nAN^c8g6O`z6YD?I-y0diE7Jq}qf^iPMcIPef!%_hcg_W2&T5x>tUw5B98^(Tnukp9hWWqbE*ICCc4XBlB"
    b"&niX@5m-oe_<~m4!7mbK4{X}bg0?aT)~g+38QhTaW@yyU^z*kn)Y`rs{)Q8aF3%A=8qR2Qi!_$$Y95e|8+Cg$ZMoATP<8eo`?^?<"
    b"IPavy9l}Qm+VTEp(8a>Iq_;i%OA9YJ%@y6duIt`VcWAh@zh_bP;>OH8lx|t(rZKVQv$scm)X($8?l)_6m)mrzWz)c8MW^T6)b%P}"
    b"Dc>s*6Ms%B*leSfAR)wbM3L0>?jA~&eebJtau3n39|hddsYxxklp(5Q+P5NkI$X|sz`p#h>B}#DHnRpk%K7WngnGH676$gbdyE&m"
    b"%=60n0ja@LP~vdmVFi*MR`Amm&EuT>3fspUw~lJw{ZvzV&zWOq?r<^WcYH${bKI%Sm6co>;re8mP_Ab{mJ#MElz7c<#j38`KhC5o"
    b"Ra)DF2@B!P1W-f}&5cr~V7Lf07fz;4Bo;QD3p1Y<FB=xciDz+!&=;g6*(f?Jx@_x7#Y8slD0UUO79uaZ0*8Vb50#6LO1@Wol(~_g"
    b"ep8Xxkd;W4^rDm5E%_cK4=H#fST&?~ls6z)@1PJEP7EuAr9cE0G#*WW00@Odfk+4i;s5{wAtV5@A`vVo00hA++by7Ha3+970RTuO"
    b"BH#o7@I`n%287T!EDMea3*xbb;vBME>@u=E>pA5lIRp+EQ|X+nbQ%pqA)yIaGy#vpWAUQtd7b*VN-XVdqZPwal{E*1R5$6kvDX@t"
    b"SXB8)6J${%-Wym927|?-AS@O_qmdvALc+uu2?3%I2oQb%3zal4XVb&4n7GT@umK|6hOD_;+NDGAWD3n(gPS5KCnepuwSMaPVy1Dq"
    b"pvO}d`$MIJ0lH{nBEp`{SkzL;^`fw1u&!&Y|JK}4F*=2fg|rJRtji~crYe%wvCvTmK$_UWP%^~H0qLRIRGcm2g@a)+x!8D6iXM1k"
    b"9Gz2!2i+y4Xmn(wW&Nn)I&MLP6R1F;AvN%1eoiK`f|~#@#J-+DqX85ULqH<LGQq77k^&o-z`@5&LSghsR4hdSjbo>in7D9Mq%fI_"
    b"1knK!R*#706Y+4NQ49bL;cM2;iLPpL+eLKQ`Oz2@g@a52C`cN5rw}qA{T#AF3L??5AeG`~Bt0g+2tp(bm6s-DD7=Y|-+9?P-t>#1"
    b"pv5|zFq(rPg2525OavW6Ar68N7qfwynuH@eV5i8-MZ-z2*JdVK2!OnFZVHxHjY3qWljvjuO%8=aaRKTqk$8D--+jy&W<C}I8%~ab"
    b"r-);i3tf0i6GS(QkVH5^5cUYf@9Ed)KTjay9~5U;8UX%51q2fDpGwGot_Ji^w)Ia-`5z_}@LOm46Al368j(L$#eYEkKV}X<{3|8-"
    b"a|)=xv)n)O3E)p00r~G?>=zOs;;-~q`rn?|)WtVk7OHNz?tm0m(Q;kxKSO?-we^4#iqe=g%a`js6^0XM8gQj^UnpqJw~e_bYtA)!"
    b"yUC~KQp2t!+CW0iA&)n28VBWdDik%@kGt#p%$||^5S7ckU-S@XKcu*Q@{rY|4;Orbib<*i-O7Uw)Uu|s#{HwBt?|J@tg7{qDL$cb"
    b"`yxIjbO_ep(#prax&@q<MJ3#wwLc**7o1?wRT6i0=wR9q!t&1ULeCleO0>zVHw~qU+{WAkh%LqB7oj4&>StR|T_lghs1A+r=MO1A"
    b"{P>0@AJuj%U#`AWb}FWyThA{MdS1J9N7X|A-A9Dzz^sAi8=lLF%f=N~bSjT+no@}@C6B7y5P2y7R%e}e;^)#1Pw@ijibi?8>9)jP"
    b"#V{ZIM+<fJsvK;@33u5i!qLez$vSBMgAD(+4D;M=Ph1USAcG<-fDS$%;i9y1nNyk$)>`{1SKB`I`Y!fR9NRe~Zkh9eGZ*N%H_!k1"
    b"T<^;|yN2e&6|&k|&kiIXy(l*oBmaa{I9XG#>RWt0>@0p?e+5U=mHP$9hLZgs2T#Zr9oxM4GAG09QMgr+YZndJ>?a_uRS_#B%F|>c"
    b"r5vAVE|U|rmFJC3#d(Vhd;RtV8ZPDT8c$8Xbohj0g2D#T!jmt0QGJc$emNi;`tExzV?LY>kIXSKX*Z<V@QaK6FI+U1LmpDZGBo_T"
    b"92M`e$~C{{*Rs`l1`4z;i8j|?OIBpEIX)fCdbagz=iLS=G)*@>m^6!(d=tYT(YuG61|7=&J_oj_LZztU5w9SvjQ!mirM&yoTswNj"
    b"U-iA#IwO5qbnt<6-bYn@{79R{QZcUd)(y9<>KSq`B<dag9$!#jXJYGG#uxcD%P1PWw(D?KKj4^jen9hhw)JF;@3XM}qvW6^<1@o;"
    b"o41@l2^2>O_dDmcQdWWz=bD6G7~gwqg^N9~+>{y-e8*IFirgTNH9DDnKTEF>uXXXuCVt`Xz1N}_X(g}ix41u2)MhOn%DQ)~Eo(V7"
    b"o+W+W(5ilA%V)_lJN-Lp?-vTcy^_-8=YQ@<Z1T@=!GzZ4kJkeC^~2UjHb|<6?3CBMlvQ<^rYPWk%Arv|wiA_j`Ni2d10=?I{oJ%l"
    b"$I&hRqnNMY@P?b3BIObToJ=fxwJz{$U-Xj=8S~2%*_%{wTEpPsLS4Z~G$KzTjFKNGmSV}~C-A}3aXzwvd)Be#PHS)6;ACQ*+!H}^"
    b"`g@_Q<`0SwjeYlNJoRhM`|jn!cIl1a^)VgZ`dgo#nJ0gJbKllA>#V(i@D7c+ikJRkMw|WOr0-k_QBFG-uoQpN`<64-=FoAL_Dv+8"
    b"D8+5F)pbUk6*o-TgNth(n^a$0nr#}_O3^6ZoucF5>==+fd%?QR*VJbh{YZKJyFN|V?}wIjRd|@LR$3pF_%Pz4AJOybaQE@`4+%lD"
    b"wh!Is&s8Ai_uSkYvpoj$bgN!Oiz*-cl@GQMy?e>#)UnPsmG8$-eoO%3mXZ_XO{01adgoNBzPkB2r27o&o{^paCS`@oQd+9wNZ$;0"
    b"{^~={xDcJn1Fa9w$GIOg5x@?$nSS>Ry?mAA&?+r>CFkbmvJE?Feuu89xSUG4y~9n1JIM^^4O9e1aw=Gy`WoV9ta*VQySdeFy&v1t"
    b"?cy>u<qAs+v!AL2g_FMMTwQP2riP|DUcD}|F+RfHoO5h=F)i80V2h3sYvRF?l$_x+m*nvWjdtWmk;Apjt`UvSYxe7On<l=BRL?Lj"
    b"a`Zaz#1GA4c6R>cd_;ADV$AL`<^8wZv}Q6rf=z(Rw4G+7thJ^Qr>@+SA?Qhb!AU4)e$fuwG^zV-OW6S_C6|bma!ie^_J_<1t~*4O"
    b"tSpeB_nX)(&$PB|&#!9Y3;H7PY~5&CuAbqnP_~{s<x~9gI7MmR$cp9fHqIq|jZBLdb;tCs&k2Z1z29IM=-RaL?U{nq56q~`a<56}"
    b"&+1D?#B2l+lU6hBQE7HFGu{3cA3N*6X+BsKITvrtcX4MxXdB5AVFVm~FLv{5NU7HQ9Pu+<ID@SELbIpX)Tz&rtzu}`<^2uHGWwlE"
    b"^A{Bci=3&_hk8fC4lm!z``*nh=kzK>tMGQf9skqiHtW{&Aq!$}u+>)Zf?B)VS;e-gz1&w+{V8G(?%2V={6xj;mk!xJFtD3-^<=FJ"
    b"QZY((z@SZtiM>v~vbW=SvUb07*})ZbeEGF5sn^7MT`bul_+wFBUQ@sObZ^O&T!;827cXt&B*&UJm);&M;MlSclQCkDc=e6!rn}(|"
    b"Tx<ox)1f=NhHf02&fRP-0?0+n-Mxc$9+>~)+gPg3D?VDgf7kQLh7`xH*%v474%w&G9<L_X*#ym1qK<0R6S8CR{5|VT?_X&<9NRv1"
    b"JQ~4y16$|u#ZUOL{RTPiAa75LQs3luQGt+zvt6g=(^uyBXF1G=+Z>tJHHO@Ce|?nzOcoj*@IdCgG%s+OznK_+^|RG(>o-ICDdE}c"
    b"6>KZN69*D1PCUK9xsE;L+{?k#S<G&;TiF=NNMmip6~Tvx_>aD4s+S>@T#US7(lP5T)V9w!%Z2y3PKe5DMWda!(w(pql4&8~_D4<0"
    b"V*F*@Pp&3hDcB3Onz&6jQz?OWZR^`RvxL^|lMl8OP@Nl@;UcSk^dxy3u!lW~yqywud!nw-UolCC+4cGHxrucNE9(ZM^v7-{hu7FU"
    b"7fI=Dh)8q)u>GRixPX#>=$C4_Vvqj2d+lCUD}IZ(q5(Y|<%<1MWWuGBtF}?hjk}sz_Y3tq7uC`9vB$l(1I2Fr&eu=vZHowSIsceD"
    b"DRqO@J>ifotyRN*(PnSYhNWJ4%cBgk$nUDszQ`MvZs3n*zJBqftz1rE$1Z74cjqq)p)rRHWhC@$n1&_i@B1%gRpg_~6(aJ|Hs36<"
    b"^FC`7eRGV0`7oVw)G|IJ&}Pq^ric^E1Zu<*0X$4cCB+f;rsXz!8i5mnHckgzI(Cky9_|kdXuH37SmhDwz$x+jY=}ym&aGZr^`2#C"
    b"HhX&CWX+32ZFo3YHx@~!?!Lrj?y7LzRlP&uR%qVSu*c{5r~P8gq~^UA<_JpR;R8jfaa)oO)fJA>)7a<}IR!}em~TRIp=Z_HUxX7s"
    b"UX_eL`O<EqjzF;F$dFOj8P_^}l-B%6{Di4QPlJAe74WcmGN|j-!6IsGpz#PP(I0KWdUGX_BUAB{??rwtBz=10_NC_`XKnh1yM05h"
    b"81rxC9`W<iG7*1l9TdK}KJ%-#>e~zuceCVW^QO!_HiI$Q-ydd8eDou*Z{K`-k;+C!^i(>3*WP;~psOEwFO+|lcu*^|ug(YkPUoP~"
    b"@njRF<dmRoCu>6P-`&|KBZs?`v;u{FpGQ7&&g$I6C2V;ucjM%+xL$c#lSuBK^FiKsqqgS6+_)5Q)HHQld>EU{4ZU&Gi7%C>YRirv"
    b"J&_ZQM4lg_92sI~iW+tRr*CC)2L##<l&cIMt4yY$zh8Q4HFA{_<ev88;uDwC$0zMORbn%_^;!ai9KNZWDx9*K@!W7PIop@@S>@il"
    b"SJLs-)A?m5_a|CY4@@S4D@+^beO!u$b#~n%X*|k*mww@phMMwds?C>I4-b#Hs)~03dl%%7n_{ZdSOxEwW>uTrdz&4p|9nqwkYTZ|"
    b"=m*YMbEbEF)5kQnL<^LCL;L!6J#iX4>J;%!E$_?j4M*e7-<ZEMC)H6UYZ)%56hZEuhA!Kc$g6ip*GhdYx3^DgIU+atrJeHHtVhUt"
    b"Pw42@#~%4Nhdb3~E<1A8ORM54Th3D?^C#uzE|utb<Y=oJO{&?dZ=aeGi`CN_i}rf`e8x3VH0_*5JbT<xZQfqCsM?EB1YLot#l^8e"
    b"N<d`4U|#<?jmFaZGWlkH<i<I@#}lkyj8w~$3op+3S8N_g*`Dc^FKM?;)9IFaZQ=`;3b|Gd|9X__-MZw%Cl7yXIn)!pu$9IueZ#(>"
    b"=yA0(x8bI|;VErp*Vkp=t-WfD3v`8BJ9k{{EW)0B)%&r{W@KU};N!ioJ4M<T#JR0*7>=BZpSZfXvC$%BqSAw6mr?EV+IOI|RVj@a"
    b"9p0HW@%UWMhM}?3QB%Z6D=Ctu2&W@1$SeyMagc{s_ch14kDn5C$E1>*IP*Ry?-xk3xzncMtD5Ayg(cY0w>WBO$t`bkV#6c!Kn*`a"
    b"=#}}E1%BIg?O!j**x6G+rnASTUydvGUE|Ggm&0W%-jO~n!qz`Hst>6SC7s9%Y!MrKX}@X6>*%{nb5ZY>p3z&L7b=8`%9ru>yuVVI"
    b"k?_U0LbmfGvr1w9zA<i=kx%`JZ-lp32wz<|p;aQeC$C3Fi)lrbd<XG9(Pwi15~6g*@0hW4$&(Fca`ZtogdWs-C$?SUZIi)!{{4Gi"
    b"B=ujr-clrDvf<0^5Zx<;C*0}i&X(!oeHngBW9BQR;vdZS%u72xoqqga{UM~$H~ZewJ&M-X<+n(lvbx<fQ`E0@hO5V@#R(g+*FkZd"
    b"z&w5>o2ENpe@s#2Fgr^L<ot~N?RIK{&}YohRq}1&$7x5ur*g-+MYVfvQff3FIwHC60pH4v_%N;u(VuoKkgv50h8Vjp=eF}``!7>;"
    b"a$P8ur(%X)?@VVI$O(ZOrCJ+GYh*4u?4F3796aCM<yl)WzIYa^TKT9%%h&htX$M>7<b<PICbR8w>l5BT86O?nlJ_b1-T<$_waY%i"
    b"PBF}lVT%KvGa(BZdtE*avdqYT@i`qYi*qPpC7?*AIy@vKBv{FU25}II1A>@A5C!sJ@H-s{5J*B3WI*5)9g7DBkvI^Ipa1}z4V|i3"
    b"jkbVDkP*UdxZwU6#C6b_rBH$hK}<3RM?;En`h1JF+ochvD;4IxK~=sFheUB;1t1bTMp~6XBeLPp7$S~{#$(A?J_t=jlZi;Y2?;Wy"
    b";|OF*TbThygNl=+3Rwt{<pK_nu~Z^6fl4Rzf2Ff=i^_2taH_FVd6}Q10V0IL5-}t+g@g^?F^IxpFjx#4M590y5=5aO_-~oc6Rs${"
    b"LtIrvij;s>0W$R6L?8=-09{PNjPCZyBa}n#Bm^fEqXrtuxS>(-D-whtB#2-~q8JZQ<;NpB+>!$G5#rjQpPncYWK*zJ$GLFva|`N<"
    b"O0vnxh>N)DBDS&dqp{TzQTiK@0``)h4Gh@5bv=n>4o*JyjV9W=J?xyMO~TW4`LX=mlpqq1BC`;hti~+C!h+64fg~#h051q(WU0<X"
    b"F&<5#5DGygq6iR|7=W=vFww=BuCj}(?6Y5=F2PEo;6N^b1B(SXQ5X^)gW-@QkpLVGLZc8UBqNwb5W_Jstb_)U7#to#ASfsR0WqP`"
    b"2oOXd0ThS^;co#D#1WWK7>uM40c%Zdn4HSKc#`ZZ*}MC-s34CVmn?}Yz#)!9(ckNGn&lEwM8()7*RzSzWc30s>ku!akR&vjmB=nh"
    b"5J!;|Eo=KOzLMp0eJHQY!Nd0a6gMQijmT#XadQw2l{k>h$aUl*q%VSrfbucoMj&u#G#&+kOjH1ZhzK+W1t1w=JQNCpA_D*l_BdGo"
    b"C<FjtWg!{?%ldwu^Fce2CJBIutO5VCK{((a<*$X6!9N7;fd4`q82Bfnk$)3~{c|RP|2Xc7{O5QA{+<HxH(}5}50n3EVz>VtabV=%"
    b"#q<9G$-h(E-)=AbySV%-{gwW=r>$<2^OsdPnogq*t4la|PK+p=-EQ-J#_ZTwv5w-+MML^Ghc_ihTnpY{&Odz{y?C{jFI-Ju$3a`<"
    b"=nP2PJGN>0j4uymU(bv5QSI~2JkyiuiGAn$rFf~&r<B{TtrTD0r2R56G3%-pF6hD4Qzfz=NAlI1be|~lzCSD5@HYGNfuQGehdt~U"
    b"2e#juFOoWIKOS;Mo)jPIws<L<<K*<Ppa^^LoTX~XUg2~zita}Rulu%gnFl)?3-B15jt}BwY3rb51q(%&?I(!0ic59eLp%MzQ%@DD"
    b"?nKTmjoz`j+}kTkuLzbMy`gL(cf))OZCD}KX^W}WU`Mwe|2~a%6`@9rFHfGL&+R%dofV;YV#UP3Td@8PcS6M1Fte*c5j62x(O0v<"
    b";wLsG<!V-FEy_P}L0jF+FpGXc-c!`;VHW0R?o%HWoo46zCSQ*8u-`Kild1D(8gFg(?n>@>`nkxsm0fKJN`%5Ds&0{`ZyevjiybSE"
    b"v|zFH>`OV;o%0GxGc`$=rCj89Kk(tm36^Tf<PLv}L6@aS)$l^`$$eHKk3%!Oov$s$8kvZ1OCFN1&@PS^(Ti?6Li~g%Jlj<}8gEUE"
    b"jJW9czALxZHR-#PQD2zM77HeoTJE<JgPk9gksrgSL?dsGoXvc?Ns%wL<&74yPPj1l!_?)>C)%AlHognprnj4A2a}n2>tr8pOSZo6"
    b"eVyBkC*!!U`d2%*ZoUNdL%G964skK2lj!DbU&Bph#Qx#X`8Z)WSw-Y!^VqaIy5$10+EqN)2OFTUjo576Q`Bj`!j^sLgiePPX^VCi"
    b"6Wqt)U6UOa9g(}7lU?xJpE;x>Y7eRV6f|c_Yew5X-!perELv$=01<qhN9mE}o>v8VuXC)FxgRymjh&0()dlCjL`mvO04J{cdBlX<"
    b"svh>j*6CJN9M7Pf`If%XKSrIOwJiqiFlE%V+*JN?{1y9<FBzlJt)5Edy4_C=cFO8(RIfh#iP!CEt>Ofwrs%*IgjOrTi2oiCSh6GA"
    b"k2m3zq+jt}t7nSWp6cAv^tmJ4q1k(6p)c^^S(}I}XO7H@9TQzB*b|^;o3w9_|0OY5ZEz&&l#C_QF-60qS37UUQzv{yJ}C_s%`6ff"
    b"%7yXN%`zI_A0<9MD+>zRO+Qi!yBJVKMo>(qR8hRA6<%DpC?~MvYKZP`>o>DK>ffToz52XDhZ_^F<|Un}nLQ(*WX#)RyJ^ZUtYTuK"
    b"Ehr0Fo$eO(c_z|Q<=Q4v)VYywG3}=?ub+OtwKH%?u$iq<^vbvW4{liYEqmJT0Ldx(X#5jnrE2{zvfK2Y@uGMZT#%2maW02!3?6od"
    b"oW6v~vUt-H#AXET324!+qvSU$MQ?e5q`mG`&foCT0Qc<CA&)`TH)Ulj?>^|O^weui1eIROtS*v`Z&!L%)vEl^n%7_K5vg1$?9<1T"
    b"l87V3Z6woB-wo+0C~vC*^e&rEsH}Es_TEMQ*7w%;citAC^0PWLv$Lx=m@Qj{eaCI1Zj+R3-P@t@_meaeZw}C=mWl>yQ?D(u^=9t-"
    b"<WZXG7u$2>-7y83v`#<Fpk~7R-I4THJB#Jt9;tlcu#a|Jjo6F1)b?Zu;1W?g*cmXpsIk*AOUp<3PBt5J7^h%^hVf-pu4&he_bM@R"
    b"4~V6{thxd@j~p!$4}Fe(!(BKzdHP*f+u~QFhL;D~y7T2mLhkr8iA|a-IHO0OY>#>u`tab5O@`@(cy1QW49{rAg6JIK@`xRGHi?B@"
    b"8PPv*CNMf9^5pE6o@SK=iy7`Qb-sgsCF|b5h~~g>l5bXc75hdJLzRn!?Y4D=i)OHusf$H^dp&EsSMnA<O11PDs=30B8R?y(feT{}"
    b"JNP<=-JxFKsMSt`x|b!latW5x5~fRf<D<T^N4?A|`GkFV42atc;;x@7ZKCTsb(A-$*je{K__oukQB(Ewy|=ouw$2-zGu}=*c@hmw"
    b"yK<!M+p1NZ3b%Wh4rF8EkIX-Mgk9)%(S9eyso&OM@zt%JBvDoFH{VnHTKn^b`_2bVT`xj`wzd41u-`^)t$n&{k1V9TqqaLtd+fBZ"
    b"f2YwWv%$ht?8fl(6$di$wtC=Yw^3cx>4tn`g@bQ$lkSOkcwz(vJx>k{Pu|wqHEbS{JuBsO+Qx7Ff)qt8tD_}2H<WPZ;E59pk;k+Q"
    b"Y_{dj50_Uyt^VlPvqgMZbDsBgVaXYvrvc$6i6VUE+D|pArLGLWzuep<JCJ&jX&kNDbxQPTRcd&1@R4G>1-FQPzrcFx&>YA22R8de"
    b"vujvV>qI>C-D~!2ThZC4yjRyW_@%)5TTj-rPN0X?Uh-L-JQm6m@S<N`xpnZv@|RsR997FK%bcG4@%}Z_H-sFzs^#CUurA5mo;NPO"
    b"gz53%3r==Tlz3QS;9!ex8skBiJls5!zkILdvA%>0YlcHr!t@fLW^8V$>4*C0mJ+ti>e2pOk|`pk!Xsrgby0L|!i{a}8HdX##}hDm"
    b"-?-#b!mS~n2w6uT>2<GX&y@jf;$_`_mCXJaa-yS|>&5B_wj{?xWinw?{@QgnxvTxRhmG8kdoq`Ax~%1`?A;*h^=xIP{igS+yu#7Z"
    b"nYi)EaP+{?!|})G(b1t+Pr8@U{KhTykyf)xqn;Py>%HFcX>JtD3w5o+8<rN{y);rW#PR%%oo~Zdgv}-iNgvJ1?c9B4S@;uI0#1xV"
    b"*(}U;9oPx^gf`zq4!z4&Q@ED7)DWc?ZMVvKx%dt)XtSJ2n!j-5QQD>Ebz;sv?>&UWMT#nK$YkEVyHBA0yPZT_z7s}uAuLLjd)>#g"
    b"x_YS`{n1dC$cOWDG)Eo+-+7K}WG<eZJcW<38nnf#)K=t(r02eGhYzWl+c!TcPQg{bk6wu6sSL%2YZVLEoPQBNd}W7dsqeAn-NbvS"
    b"z@U#NuI7tpJYuJ|ZQNF1fL6JB*TJVn;>$vKu<5t)>C45OfzKxIT$-BgZX7=rr_s67S2EA?t2R6J^b-l=n@QOy{<frmU`O`;r#s55"
    b"y_8EDr*q#`9afF>&ha)Vn8)7{dwe`m_l}r762*DsNPUs3USQv@&xdRcUc}fd&IUYeK<~C?@d(1nk+nVM)%b);I-Z32zoFPFB(H2+"
    b"<Z000RlhGBDd9vP3FMgc_7))q?{&B{r`md3YoQ?Wfm{EO{v@kd)$5N4!Hf{u<F_s6oX=&QIY(E5J|bzCK6Ob8CUZn4+P}Vfi`RJB"
    b"WNU#YB({TCdtA-B-2H`GE5WpK;NZ@j^-KUH_`zFW%UdPryTnrH)3^FO2iTIc+?J2!-P^W|{^ZoXSo@A1dnbYvUE%YAk`kAd&`^2M"
    b"<jAJ5hpuK8rwkv7n27UL<WwB9ptR1r0=%fwT<Nb#h3U=}!7sx0#&>gFpft-~b9+=Mu4eT}qnm%*HU0LPVlVNMk&z5bQs;wdRcF~l"
    b"&qVfk`x(upcGHans$(OL;m7Ou&#vz=E9!pVdN}Vx`r`Pf!dv!@oK^vvHF4`}Tk?I+V5f6kT8?$DYY|f%bojv16OmF9Eyv<(e)a72"
    b"q;zK+1woB>Z+&GS^cn2F8Ct%DV-rTf&G6E;mhFN2(9Ab8YVM4@rR=VdSi)Co-z6tc?J7|Wx#Ip&XzEFoM`hWh@6<E>p!!~m1J|ia"
    b"zO7b@Z$1@EHOsVrj3e~cz4!4;JNSe-+l3q3yxYG;#<x;bxKYu++pg?GkV4b=x?|r86rX&NHB{d29Pik4<MuxC?!Xo~E7jOHdD9Es"
    b"d_H}b{9f}ZJz)CK(PbG%W8NfCe7B_aP}!^X<9@*|S+_lWjeYLrybiTE6msj`Q_;#syIjomQWc#Kk8r@pxP>4UzLH?I=d#oq(<f28"
    b"5{*+*N@qmhWSiD!bYPT)mrrjz>Si%oZn5;p<kam6a-wInWMN0MSo+w$<Y=Zc{>Qcs<I<6;J&xTi2M~a>M5Wt1S?j0C?=ChRnBB`g"
    b"CM|4`%7#}wJ~0)}oY!G&9(2I-!qsqr+zp5IuSCyUf$z%Bl<uuoJ!V-#;Iz`}DFtjle<!*Js~wiu==%N*$9ju6v3uvQP#uGI*SBfw"
    b"a_`PHlgK?S*Eg1+=FDGEx0m<3WtDq)Dbro6`!4;eeP5OD<%x0Lo*Qi6Rm>XgI1szFB0IRfDkE|WaMkb}H7@(X<LlzF;ldOL&z*jY"
    b"8>9}AYYg~vO`GqU1y{tz6d8NRoYj9Z9FNgzetpxZ+G!g}_&BzUeu}wu>siHk(Zfjw`RDiF(Fs0TI8|cC%I#y#llb|{6{|7ir-z>("
    b"a`kI}uaQFdv+v;fcC8G`6?)V!Saa)n<-F^Ti8tp&OgHMDoEM0wl|y8jEcVPhHiW-v-miUJw|@H5HNe|ZPGYjT`Fh`l3EPz;8G&z+"
    b"LC(|7>r+<74pO(avW}9rc)1(N?Gy@AkBG5?KE67VxV$4OTkkOvP*LUEFwRzUtgCeF{d^h3ui3`Wfl%9tzZ6>QRb5h<xs_^h>^;HB"
    b"HZ3~8m^yeTt16In<0H|xA|*3-v~GQWVVDyj{>HrjtCd28YCsxJPVPkKj_Sewz>A|V+(KSw9Xb<{23U(*j-Fyy7uQR7SLF7I6Fj35"
    b";CpF;^H}e93w>&lcRs(_IoA!oJ(6Bxhn>RmKkT1e_7W*QSZzGFUjKuQeR&0!q$7u_F3tgo(a~k*3^=Z}W!WAK=xB}H^hlm3$9aG+"
    b"c%9n9{zIMGiw(QKI8k<Pdn;}}js^kbdNw5#fF^Z_6VR+!iZ(Mr0Yf4}@&p$7cxDWWj$t+fF`i}yN+POwPAm<rio~J>u(YflAPR{A"
    b"QJB@R$sQ#Qfk#oAm7#W0J0-=019yo~C9*dt6A&!StRmc4E_MPt$43Mj&y9jmAP7hZA&~%pK(7Au5C9pWsUM*mIFs>*K&-Ek;=6}K"
    b"VnIn6n1YSX>Q5A5a>y4S$VdRfLMS8v5>dcs5QTssJRVEMGqaEbJb3XWRwiaD4MQbk$apM;Os0^StOSJ>2wIv-GAc(fBrYT?g(ipM"
    b"L;x%j2mpf@+fL)tixMQ0$YdHb5zop>g#W=e8ij>`XQEMv!fF&M+#;FD-oeFlc6JHp!7Y#8tR_Gs33K=e3GN}{k$58uJb{ahK=21%"
    b"dQ^+{25a4wDF%F0C5=9mHI>_yuvL{4BY{`vCKzE2gab&DWI=>H$c%K=r_j{NSd^W-7y^rzBe4LEB1CB$IbmZnIl=X8vMky}W^PD~"
    b"nF}!FXH5wusd3oqq1dIxvh)oqcw}Xm*><roW6`{(EQ(yLD4}&5u-pKGM4-~J2o4ewgJRc|)Pax`Je3&$kvM=zBx0FS2xcxS2||#0"
    b"K@<^7*Fzv#Feq8>2sTbh$>$`^2dY{{_TL}pd+4j2Wv`~PL1Zk3nH@tR;K_JqX3)mF4t+_4$P2Jg(S$UViA|~i6N?(}24@BLRFyn&"
    b"dX1T(Mk*USLcE3_M+NzZ+t?s(R|qe}MxtY_w9sM@Co5`+wU9!^qpEYHKm;B`B%@JC5n&vOD1l`ovH?_n2nDfGMCgi0G=&2|V^Iha"
    b"h(h7bQJfeOKN7QXvsV#oJwWBm{Z9w%fd6bJ_+N<K0smhy-T#}2;J@hSqiY%i|FIr`|C=8_|4)i;f~&vn{x7f$K>t4Gfd6UQ`YZjF"
    b"{zWbg{Br;8NCEiA!v(<aCl3CwJ-2rB=EuOf1_waKmd@`*kgIrMZB+e}U8%Kd2oU%|8vL^%4ES-vXKjQ4e<k>H=mUOy@yqZH{86+Y"
    b"1wr8Vt+k)kerfBshJfED1I8(URd56RHc)}UuXT_B@Y@C=xXLC1`BS97J)^PK<XVl@gG*~n13%}TwGR^bq0S#$fUDAjh@Y=NC<Fg^"
    b"K3LsT1{u%{0sf{Q#IFR`8vgk`_*32=_V|srANzE`AGGuHbjr^c;13q~?W<p0<F}(bz~79g!0+zzJB>d``9s0KlKD{s{K@R!?i>Su"
    b"vyJ?t8Q^E7-{kt?!ocd`vER<z{3^=t68-e?-)sf^(sNclWwi<Dr=UM8{jOvH@dv&9*wsY-u7b6?;7>Yh{`TYYcP{;VwI6c*#0tM_"
    b">^JtIAKT??CvSdh4gh{4jNgibzwnCq;f07_dc@jbu<Db*Pj|%q!Fs>52L54;0e&g+n<E3i=!W6u4E`COiv)h}{=fJ&=4WB#&jAMb"
    b")zGU~6o~k(&<}_H*$VJG?LYFis&nx7f#Mf|k>DTP>5ta`(NBL_5dpt4vuX|8nzk6}FZl3R`YZjF{!0IEP%l8I3rGV1JG<O^d3gmT"
    b"B^5O_O)D!T5{pM7QFs6V!4P;>1Ni|E#m>$vBrLKWMD75#ZuNm6G!{!?{GO7711^Q6asU7UeuGdr01W}`@T0;W#+i5s&cxyX0G`$1"
    b"mV|`F0WkoO002pId#6p#E}LCl-P}FBwt8;^7{M?Q%g#8oj=}&aMhp!Jp-^Zn4o@VJ$&}Os=^2c3u5kV;SOlG7f!&FFN=~q{*@9@e"
    b"E)4{jIA7uL6AVfyG@}U8#>U>!3DDNn)zddMGq<otLTCrajd0Gkw{W3Nn_cZ(-5Jb50I(m)IK&S>fGO#jS*zrMG$5mc!4J$106`4u"
    b"40XVa!s<a|8Jzs!2EITr>v#Z%XGp;)!%zmmwpxY&i@^~S6AMc&vtChELrdGx1ORrOT05=(<IFx>j==`7N(Mq<h$Y+B+6UKeaH*8N"
    b"Yvma4=(TmgDsi|t8UyQz04s_@Wuh^&u(EUW@F}XPYiRyp68b?ySVWXj1=a%qqR}w706?KoSs4Xjb|Dm&02hMb4+g-xy8R#qI<3(K"
    b"L|xoPJ$@(rBY_YT@cYZ^XYES<oka*{kmo1w07Pfx>wtQr0LaYB%Er#l$s+(H#P8k@ph>LUYb`J=0P-_TyV?pbfaK)^04fcBr1FUU"
    b"B*Q3$LjNGhFwFhVCk%A}?3}RhAgBcr_yqvac$+UEBCnvJtdd$(d;$cp0EAtm0pcMvfyDBI3Z8_)GVc5Wg0QbLI6z_;t*sWt;{-tr"
    b"c$A@V08jz|1w|a;r$4|N#oz%+DLJGZfL*m307|Y|4~b*kk#H;U9S1Oc8h&TA3U?wBnMVTlEeMUq;7F^w0U%CJE;J|X!=CVG&A=d%"
    b"-Pr{ISslN@C5SM$40Z%zV~U9ZES%gtJiLN%O%w)pRf6TJwi%VsXaFXS!C;xR7#<A57Zhw|*o$Ea<QSd?dkuvmAPk60FdBr*Gdcm9"
    b"gA?wzNL~P7W%LasObv<019&2Xe=IC6^2iNFCv9QK4KT!7^{!fIl?L24Cm_WMJ06`OHY>;uj}Q>YkKT-8_$i(M=h5kGAe|im>8y+w"
    b"xYn8pm}oQ!hBvM%kht3U0Dz5+i;IU(guxE1DGUZjAOLG_3_)vtg7o%w_kj68!UO;uOoD`gI|CB{UrA(;VL#YHFoULmu`$RH9}A*D"
    b"ls<B8qyQOt%5cL3vXZhY2r91GhbRv)+yvGVH#cl@2xf@`wgd;P4l)Jc;-Pag6u8=LK?o8DaPYtdF?uEn1)v$q02zY@7K<lBXgZ!w"
    b"2N**fa<wx;z+c$+zjvww{xnAXKRpoq?~dC3Hg5k*RSo=!;{VlT{z`wP|3c!hfd~W<b!!-_A{nz9JYIvs01dSh3<kHOd{8@~?HCZ?"
    b"%Z&s9KQuhs02UAsEW`jwU^)T2AD&Pc$TtH>C*i^Yc%H&CCIQqQK#@lQ_|_Q*uEM_<6c7%?0MS4sAO-^&38bVsxXDi&%h)=G!6JSY"
    b"R=^VrJPiW=TWuNh^A=AOuyxBSYFeEF0T|`7GG;~(cQ+Tn#d#Hr#Y=$2Fh+s1_s0@oHkkn21nvO<%)>Jz8bUH4sg1+x`6k_;SdjrE"
    b">{e&kt@}`38(kSQA3PVq(<cg<27xK7U@9{MjYL5(>;*b9p^PoU0E9!MK@<#@&_6&OY7Gf-txkq;ldE_gkl_HN1+k1A9vJb$(1jgf"
    b"W~>L8sCamm1z;eHj45XvLt@|sq{pt)Qfo+ofgA8REU?x(W3oiTXab4KxxWS_)}S>2>^+=J`T;IMJ^;l5F=kOlHaiIXT@r?6VuhC&"
    b"fWVI$YpB!B6#$eOk2H{ifq@PKrBQ%Y(yQ<uz`(>jk#H$2=;pL0D@?@|D-LWHb%9|o1nOXv_!apSKwde3hns61rz{KyNIdKS8=c5X"
    b"U;&tMG=K>MP|yGwq9TzLkPLu?HTp0VVjwXX6+q1J7kU8l<p}^tMy}yQXj}YN5c>^<p)#<PAj}az{Jj7JSMVW0UKsj<Vz4@ykN}kj"
    b"$Bu`2C4#W?0N9^P0hm+9e?>+Bi12C-z-WO2jFpNp0Y*${Ae9#sQX#GC5_Y5`a4jU7Q4L3g2p~uXrG(e8FYX7T=VyoxLqrVB?9nyl"
    b"3F4?&85R_-V70&z#Vrb|u=mKoP*D=Krb#3q2Xi3{tP_`oYe)m)jOZTRAewQ9Wk-Pwc9{W)1UJX<M;<iXKe$MY3^c4-^lCo<IJsbV"
    b"@v;OwVKZz&g3b(R2e9e`z{)qB3K;p)8CDWx0R%Ct{=u^<h_pBoz3Pv6eTMN?H4an6!N?27+cJ!{Q2+_IisWFIlLMqdIT;q%J2+6R"
    b"C>W%J5@KR#P!O(#MzOA{lndqr#Q>x<2Iz-zC=!hY8S4TR*dhVkxDH-fTO)z>5JNDa1_CNp9g>p`)T9Z65G$i+fQ%&}J4k1^7mRh+"
    b"e36v}M!NtGOUI&F=^*^b2C@S1nnscd#=QVHL!C%aPyoQQ;?S@WfN&Vp!${uRor&QpjA3PUMFjrnhz#xe!Wx8!6e9eLA~LWp+=<}6"
    b"go67w7PK+9u|@(W#>Pe_pa}>VfG7wJBDM9k;KF)<rj`=03U^WRs>t<lgX(G+H3-iT4qkY}eF7`XjpbM`C%;ZkmK_PhbbuEF0aQ+g"
    b"Mscg%3neav!-&I697uqbhN3`B1R{zHk70-CFm=X?j|O`Z4F&rFJT5^DREz=sy>Z|FPL%P#0nY$`M7#fQKo|i0OHSYcf86EyC)))6"
    b"qsM=bF9834T}u3w{&%PU1Bo%JXa"
)

if __name__ == "__main__":
    verify(PAYLOAD, 705, 49)
