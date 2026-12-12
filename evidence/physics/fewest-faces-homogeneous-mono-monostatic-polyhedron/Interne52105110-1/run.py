# Coordinates simplified from magnusbjorklof's 705-face certificate,
# https://github.com/lefttosolve2/open-math-agents/pull/218588
# Source revision 144fc2e4673bb39aae263d734efe1350743a22d7.
# Integer polar coordinates derived by decimating the published F56946 seed.
# Original data (MIT), Tancredi Schettini Gherardini, 2026:
# https://github.com/Tancredi-Schettini-Gherardini/certified_gomboc
# MIT License
# 
# Copyright (c) 2026 Tancredi Schettini Gherardini
# 
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
# 
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
# 
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
"""Verify the equilibria of a homogeneous rational half-space polyhedron."""
from decimal import Decimal, localcontext, Inexact, MAX_EMAX, MIN_EMIN
from math import gcd
import time


def sub(a,b):
    return a[0]-b[0],a[1]-b[1],a[2]-b[2]


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def cross(a,b):
    return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]


def quick_hull(D):
    """Incrementally expand a tetrahedron, doing all side tests with integers."""
    m=len(D)
    a=min(range(m),key=lambda j:D[j][0]);b=max(range(m),key=lambda j:D[j][0])
    line=sub(D[b],D[a])
    c=max(range(m),key=lambda j:sum(u*u for u in cross(line,sub(D[j],D[a]))))
    normal=cross(line,sub(D[c],D[a]))
    d=max(range(m),key=lambda j:abs(dot(normal,sub(D[j],D[a]))))
    assert dot(normal,sub(D[d],D[a]))!=0
    initial={a,b,c,d}
    centre4=tuple(sum(D[i][j] for i in initial) for j in range(3))
    active={};edges={};work=[];seq=0

    def add(i,j,k):
        nonlocal seq
        n=cross(sub(D[j],D[i]),sub(D[k],D[i]));v=dot(n,D[i])
        sign=4*v-dot(n,centre4)
        assert sign!=0
        if sign<0:
            j,k=k,j;n=tuple(-x for x in n);v=-v
        tag=seq;seq+=1
        active[tag]=((i,j,k),n,v,[])
        for pair in ((i,j),(j,k),(k,i)):
            assert pair not in edges
            edges[pair]=tag
        return tag

    def assign(points,choices):
        data=[(tag,*active[tag][1:]) for tag in choices]
        for idx in points:
            x=D[idx]
            for tag,n,v,out in data:
                if dot(n,x)>v:
                    out.append(idx)
                    break
        work.extend(tag for tag,n,v,out in data if out)

    start=[add(a,b,c),add(a,c,d),add(a,d,b),add(b,d,c)]
    assign((i for i in range(m) if i not in initial),start)
    while work:
        seed=work.pop()
        if seed not in active:
            continue
        _,n,v,out=active[seed]
        p=max(out,key=lambda j:dot(n,D[j]))
        visible={seed};stack=[seed];boundary=[]
        while stack:
            t=stack.pop()
            i,j,k=active[t][0]
            for x,y in ((i,j),(j,k),(k,i)):
                nei=edges[y,x]
                if nei not in visible:
                    _,nn,off,_=active[nei]
                    if dot(nn,D[p])>off:
                        visible.add(nei);stack.append(nei)
                    else:
                        boundary.append((x,y))
        loose=[]
        for t in visible:
            (i,j,k),_,_,out=active.pop(t)
            for ed in ((i,j),(j,k),(k,i)):
                del edges[ed]
            loose.extend(idx for idx in out if idx!=p)
        fan=[add(x,y,p) for x,y in boundary]
        assign(loose,fan)
    return [v[0] for v in active.values()]


def support_tree(D,ids):
    lo=tuple(min(D[i][j] for i in ids) for j in range(3))
    hi=tuple(max(D[i][j] for i in ids) for j in range(3))
    if len(ids)<=14:
        return lo,hi,ids,None
    axis=max(range(3),key=lambda j:hi[j]-lo[j])
    ids.sort(key=lambda i:D[i][axis])
    mid=len(ids)//2
    return lo,hi,support_tree(D,ids[:mid]),support_tree(D,ids[mid:])


def supporting(D,tree,n,d,vertices):
    stack=[tree]
    while stack:
        lo,hi,left,right=stack.pop()
        ub=(n[0]*(hi[0] if n[0]>=0 else lo[0])+n[1]*(hi[1] if n[1]>=0 else lo[1])+
            n[2]*(hi[2] if n[2]>=0 else lo[2]))
        if ub<d:
            continue
        if right is None:
            for j in left:
                assert dot(n,D[j])<d or j in vertices
        else:
            stack.append(left);stack.append(right)


def complex_from_facets(D,Q,tri):
    tree=support_tree(D,list(range(len(D))))
    edges={};V=[];fans=[[] for _ in D]
    for tid,face in enumerate(tri):
        a,b,c=face
        n=cross(sub(D[b],D[a]),sub(D[c],D[a]));d=dot(n,D[a])
        assert d>0
        supporting(D,tree,n,d,face)
        nums=tuple(Q*x for x in n);g=gcd(d,*nums)
        V.append((tuple(x//g for x in nums),d//g))
        for x,y in ((a,b),(b,c),(c,a)):
            assert (x,y) not in edges
            edges[x,y]=tid
            fans[x].append(tid)
    assert len(tri)==2*len(D)-4 and all((b,a) in edges for a,b in edges)
    rings=[]
    for i,fan in enumerate(fans):
        assert len(fan)>=3
        t=fan[0];ring=[]
        while not ring or t!=ring[0]:
            assert len(ring)<len(fan)
            ring.append(t);j=tri[t][(tri[t].index(i)+1)%3];t=edges[j,i]
        assert len(ring)==len(fan)
        rings.append(ring)
    return V,edges,rings


def tetrow(a,b,c):
    x,u=a;y,v=b;z,w=c
    det=abs(dot(x,cross(y,z)))
    assert det>0
    den=u*v*w
    row=[den*den,det*den]+[det*(x[i]*v*w+y[i]*u*w+z[i]*u*v) for i in range(3)]
    common=gcd(*row)
    return tuple(val//common for val in row)


def exact_centroid(V,rings):
    # Each row represents a denominator, six times the volume and twenty-four
    # times the first moments over that same denominator. Balanced summation
    # with exact decimal integer products avoids repeated large gcd operations.
    P=1<<156
    levels=[]
    def combine(a,b):
        return (a[0]*b[0],)+tuple(x*b[0]+y*a[0] for x,y in zip(a[1:],b[1:]))
    with localcontext() as ctx:
        ctx.prec=50_000_000;ctx.Emax=MAX_EMAX;ctx.Emin=MIN_EMIN;ctx.traps[Inexact]=True
        for ring in rings:
            for j in range(1,len(ring)-1):
                row=tuple(Decimal(v) for v in tetrow(V[ring[0]],V[ring[j]],V[ring[j+1]]))
                level=0
                while level<len(levels) and levels[level] is not None:
                    row=combine(levels[level],row);levels[level]=None;level+=1
                if level==len(levels):
                    levels.append(None)
                levels[level]=row
        totals=None
        for row in levels:
            if row is not None:
                totals=row if totals is None else combine(totals,row)
        _,volume,*mom=totals
        den=4*volume
        bounds=[]
        for value in mom:
            num=value*P
            with localcontext() as probe:
                probe.prec=62;probe.traps[Inexact]=False
                approx=int(num/den)
            while den*approx>num:approx-=1
            while den*(approx+1)<=num:approx+=1
            assert den*approx<=num<den*(approx+1)
            bounds.append(approx)
    return bounds,P


def classify(D,Q,tri,V,edges,G,P):
    def sign(c,r):
        v=c*P+dot(r,G)
        lo=v+sum(min(z,0) for z in r);hi=v+sum(max(z,0) for z in r)
        assert lo>0 or hi<0, "Centroid slack needs finer enclosure"
        return lo>0
    norm=[dot(v,v) for v in D]
    stable=[True]*len(D);unstable=[True]*len(tri);saddles=0
    for (i,j),a in edges.items():
        if i>=j:
            continue
        b=edges[j,i];crossdot=dot(D[i],D[j])
        face_ok=True
        for k,l in ((i,j),(j,i)):
            w=tuple(crossdot*x-norm[k]*y for x,y in zip(D[k],D[l]))
            pos=sign(Q*(norm[k]-crossdot),w)
            stable[k]&=pos
            face_ok&=pos
        line_ok=True
        for k,l in ((a,b),(b,a)):
            n,v=V[k];m,w=V[l]
            e=tuple(y*v-x*w for x,y in zip(n,m))
            negative=sign(-dot(n,e),tuple(v*z for z in e))
            unstable[k]&=negative
            line_ok&=negative
        saddles+=int(face_ok and line_ok)
    result=sum(stable),saddles,sum(unstable)
    assert result==(1,0,1),result
    return result

COUNT=331
BITS=26
DATA=b"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j;2#GKK3xD*iP%9XA45LWun+ewvP)LJ%$T%-K)t1Ph%4yP@S<s9$sTWHiofZOF{nxjeqOjrlYA<7dVax=-u`u_vsZRJ!aOR}p~+94l;lebGrn>H(+FI2j3&PeXAuQHG{VA-yxuo7Z-VfeR4AwxRd%7PRLSUK6m`Grza(v1ij~$egcv7SePw7FQ<}L|+#ECNn-u)j&Ak_aaOE7v!Wa1v&AoM0xOL7Y99eGM=hGj5V;or-2^$HzF`VfNhIzRGSq-9^f)?i(Ha8FbPo)zYnN1#6D*FpQ<omnO>dF_GWl<l`vG&-e9qizgj2qYjsOcLU;V*h4E~st}VTsh#-sg+~QI2OwWhXtdsOPRBh9KD}&7+EEF%tv$dHmyxP?uC-j=p(HpMAG~GfAMI?xQ|#Q#Nwg+C}$1#t_A5=9w$pT`4#vgO=(_M1fOQBpjBsgyA#8hk_k1(otDs@0b4}4vp|Y)o+8SENAT=5FQJyC%f1l(^b2sIj}2%IP)DpSSl8ZBlRLQpEASz-EaI%kbMb*1C!8<Eo!5I%}SvrAmi9LdE)mD8KuScY2fi}F%BW969ycQ|Kz@!OT{&>*A{juu(na-N^8`e5QY-YUV@<6XsC-wAX=^RG)Ko>QDLsw5HJx}gjxEyU8Hjev;VL7yAtk!Au(S5VU@Q%`@}DFqW{}K;=5oC48YIzfQbdS!_+5EPs%emdY0gJSHTz7daR7*6$DZ~I7DpluzK_+56TBuP5;zanwd*-??I%?3r(%X6Eo(VK6J+@M4Rtx1t6qp-^Fa~o0&3z0QUum7ye_ew^!DiaW-qZ`1hX<j(;0wst<@0bJEpx0)>v94gb`$pN4FG%VNze2yh&L%9Uz1X}b!;v0eLyTy(MFhy&GC?9jumi%>o!hTj`|dD1B)pN;ov5-fDe1j_#)Q+WHzr_|5kMFj}@Yz?HQu;7?Hw~IKa5N4-~xMt5EjaRYTdynY$%S2M6heVzEUsc09!QrKv
Tznog<gO3IAFfoLZ_;3VpAF5_S)h6L-2=rS{lYa*_yO*pFP*DjF%z#mn|*4Z0~Np2kZXHt(SiP{=7e<$HqNR1o|hUAl0A&mmtrPq1qZ#AY$$+#(sW+iCH3cV9>LtM;^i+9yNyI8tm#hS1?SRmn5@6A46ZB)YR?1+S2ory%-y0*<5WHL*amB+ljs_zw}%8~yHC^9lcx-cFR8DTsQ!Ucr!=F>M|MotfU*SQE|y<Ox!V|MVb}o}lk~bQ_>kZcwgdA-Mv6I@$*vxMdhCYRC5KfVD>)^zor}QOF?De9DHZ;je2Nko^OZPyVM~U$chy_escseAIUx+4<iOP7LOcmV<|W6L@Nzkd3P=c`Dpv-vItKs>c-~!;?M{F%RFDWBqbo0UtD8n;Mk}M!*C7m*ZD!t)@+qc^m}B@HrwK;<3Zo4n$m6&8K61=CVNe@EX5u!!|3qp6bzW}HkO)HD*7E{dL=npb1~TtIg#<;g%(2rC$b$N|5@XS!N=*^7_hwAmY^`Ek=;~3O7Klb<vrS)ktdN@Djh#_u`B2Z>)Jlz+?h;r=(pggYJVFT@aUv&`K)K=43SBKGNu8M@W!J1!xd8ItEa6HXv#;M!USlkfM|P6S5X_)Z`#?;$SXlS{{soW-CDragrNH_z)??|Mw#t|6kJ^?7;9b*nj>SwJYpEOEJl>bykQ)|^8c=b~RxwkdgjW2FX%Y|V0!AR-fKz_hotO@?5y65FCCTtkHp|&uO`yJ>G3Tcuo3L2k??Q8n0NvQQpNN3_W5!;A^PM*PYx{UE$3RBbcQ4hXBac2rFpG5+fuj)M@uCYy7hHymkb@FsxVD5<`vr#noWF7(?vRQHhK1m90%IU)p{JmQ4Eg6LZk*<NP;3*&H(36n7}5@d#w>{luN})cIz)*-Y*gA}REB49-L_GIxq*14lN`}pwm+ub;Gg9Iqw`xpudGVZ4~YCoEPfcWUWsX-qj99Sf9;OCIHw>z-;@v^#!neoPmVQVB@+@+t1#+_B<?&ZH7d80+k;S7
DtYpH&xg%6O-%yJmLB7=tAlF$0(a9M`kGQ3F)&T{2~^9FSU=Krc_S(voUw5>2#B{7AMx;C_x4*$nSUIg|0v)bkw(HtC4p_PC$D~gQG9`GGf_-A_&<iA=9#8P8^=bK!GuKrwS;4O`-8-)c^rXn)pOx=T>~BDR64RM*_WRmrtHYMdz!V7dHeeXKPcV3Z7kfo(Zv$qwe!z@(8PhSoE~>alX5<8#c@G)M#l>QgXs;4r0p$JzZE(7PUVO8lfc~*8wD8+{XZZdtsqhq#%6`42-xAl8z)*i&*b%6+4%+r>w%$Zg&}`KD5oM&xrg0WH+bHqPKrbCMHHv@t<+$bEaY${e_v+hSnwN1f97btf|iQnagiwztmeLe1oN<!y^GGZ&N~BF!b>!p2C!M~Rh#YMI(iMh(0xsb*aiV2L-1AfL0!|L%tvjSvH4@nzC;KiREA3g;E=5YS=-S!<-SFRWzgqMWH3+=;A!DPKVr3MscK(!W_Kz>hVf88i$94%hVvqaHzMJ#U;o4fPn-TLUcP>ef3+KT<;$JV@%tV7v;s`~w*I(n5criOWl4Ze$aZG7o!xSJzdyr@lmeB;%?b8RVb(Fj1wl1v#pp}VW&6|P0D2m7#R2{mYnPsrbu0W<!(T%Ryazx%?BA`H%u2Q7S_o$O?IbL4@c2r*|1=(q_B@nFyt2-+4eTv)-WiOqPwq=SWebC^0mZ+#K3K5?s9me95^mN0gSscUZU}ACHEiKtltln_DoD%qSuhrUKJQU#DZm!w9L46i#d(@5%%gW26B^dmUpZi!O$H0kKeMnVbGWS#_~htMFZ1HcC)mnI`mHcp3$=;+QJkEFxGkWrruui~c^u?+r3v9=GL%*Y^Ppu3t$T28$mH0=$Vh+wE=WOKab_!NV`Ae8h08GaQ4PDJc4R~I$~c3lL@dxhR$9>-r-o(<s3{IIMT>>a5bWQsZqAvALx!8o$E|lGyfubj_U0i)W)xSNCC~^-YC&n64J#YNwFbAmbe6qjjDcY_R=gig5T0Fe
y_@vijVI0S0K5jG&(^n?02Tt;o@ZsVA3)834Xz|ZRbn>${Lna?n4W!bx}$+Y>>~}7YbiD%wi6pTV&v~;*Tr;##$N9m@fRpP>DoyxK5zfN?}QrB$#A2G=^QRVAN&Sw3pMK^Pfa*NnmFweDt_F5{Zg#<T?Qv5b&@x!r^z_hRx$EVo&I8OCpD3ksXsJvpjSn5ka;bTAfs&@>%&$WsWn0_>+XC)ElC_m(lRouFzm|Pz|RXfEKy4AZXJHu1ZTEnDV|plU&(vpRPfmio*${zsv~fEpnyvHvd|A|Yes=)xpIkP02w*-y4UbA3wuiPl5lt2+C>}pno~ZU0^}mnIqi!C`TSwYGw2|O%7l0gXnZ7kBWT@HsND5Jhdk4X@wjRqA7@GfdzGpoD&x-_T{VE$!rs0LjP$6jS(C*^kD`u&PdVYW(hQ)TOxe@I2NJnqUNB>4N_?_8EbO_*mW1T_m|M?;>>m6)7JbXW;ww8uH^F+KCfYjdhQdE9AvzAmj3DH48G8BDs^qR}PJ|e#d_3Q5t(ILDZVlYRNVoignW~1OEyq%mnLWJh?C;jYxbRK&#i<(#FQ@e3(`hdtOjjCR@J{%r*<zcI`Bh_^8^dL9w-^d>nkO++3iTVGWm{;@|B5yEm%@)%lCn7Y32OCN(MsMduo6pT-0JC1P<j?-n-5gm#KXspK*H^s;7R2L@U=uO@i4{fEiO8XOFb^T948Ujj@pvu4`)#<Wy956g3XcX9PL+hb+rBY-^=4;sC)}ao)zI$VyBtApa>Iq7D5oM4LN#!vcAK?y%j9~GQM3Qtx=eY&BgZep0ogA)u~x6erriseP?rg+9{zJ2jM$`_e9~D!HnU;S}7ta9F*7q`(!9=d>}AhQ5IK1F91-J(xl<(aG05uL)DGsJ-y2=!)7rSliVp0e)|bTq!jQoy$J}q>|)S67Tad+wDK=MN)xrJ#Y92UeH=9^Oy{)rLR1#V1qXQ${q*71b9RIp6sGy&tGAE$F;?&J6A9IPPTFpNp%wW@UXQHp
&=qre%-V<~T#^i<UM#ZYF+92X9knaplckcsHK)4i&3qMO<Mft>8H0<d%HV|q=kJR%%OjOngz*mI7_qiNtv7t$=9~^lDR+L&wh63b$$LQ3`52mYpvR!y(ELE}GBjK&73X??b0j<&U=5Xae-xM+G3^nyMyr?HFt*g*{iqZ#lNeEa75_6__4{$?cQ;~s)6PTrgD{!U@1dIK>JJg%4uJ?GVRds>;2=P^ah89nO5H5KZZEj(bXwB*Oc5pL7$_qOTFOSg9`VMh{5bz(qxr2O>$)bI&Hw-aKGx4C72OKp00G(>h&})S`7*d%vBYQl0ssI200dcD
"""

import base64
import json
import lzma
import struct


def read_normals():
    raw=lzma.decompress(base64.b85decode(b"".join(DATA.split())))
    assert len(raw)==24*COUNT
    columns=[]
    for axis in range(3):
        octets=bytearray(8*COUNT)
        for j in range(8):
            start=(axis*8+j)*COUNT
            octets[j::8]=raw[start:start+COUNT]
        vals=[];value=0
        for delta, in struct.iter_unpack("<q",octets):
            value+=delta
            vals.append(value)
        columns.append(vals)
    points=list(zip(*columns))
    assert len(set(points))==COUNT
    return points


if __name__=="__main__":
    D=read_normals()
    Q=1<<BITS
    tri=quick_hull(D)
    V,edges,rings=complex_from_facets(D,Q,tri)
    centre,scale=exact_centroid(V,rings)
    signature=classify(D,Q,tri,V,edges,centre,scale)
    print(json.dumps({"facets":len(D),"vertices":len(V),"edges":len(edges)//2,
                      "signature":signature,"centroid_floor":centre,"centroid_scale":scale}))
    print(json.dumps({"interval":["6",str(len(D))]}))
