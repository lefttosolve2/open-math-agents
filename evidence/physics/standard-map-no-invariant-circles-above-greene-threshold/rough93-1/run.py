#!/usr/bin/env python3
"""
Certified Converse-KAM Upper Bound for the Chirikov-Taylor Standard Map.

Map:
    T_K(theta, p) = (theta + p', p'),   p' = p + K * sin(theta),   (theta, p) in (R / 2*pi*Z) x R.

Result certified by this program:
    For EVERY parameter K in [32603499/33554432, 63/64] = [0.9716599881649017333984375, 0.984375],
    T_K admits NO rotational invariant circle (RIC).
    Combined with MacKay & Percival (1985) for K >= 63/64 and Figueras, Haro & Luque (2017)
    for the existence of the golden RIC at K = 0.9716 = 2429/2500, this certifies:
        K* in [2429/2500, 32603499/33554432].

Method (fully self-contained, zero libm sin/cos dependence):
  1. Exact symmetry reduction (V: p -> p + 2*pi and S: (theta, p) -> (-theta, -p)) to the
     minimax reversing-symmetry section theta_0 = pi, p_0 in [0, pi].
  2. Derivative-free One-Vector Converse-KAM criterion on theta_0 = pi using R_0(theta, p) =
     (2*pi - theta, p + K*sin(theta)): any RIC through (pi, p_0) admits (after possibly replacing
     Gamma by R_0(Gamma)) a one-sided secant limit vector v_0 = (1, s_0) with s_0 <= K/2, whose
     forward iterates v_n = (u_n, w_n) satisfy u_n > 0 for all n >= 0. Iterating (xi_0, eta_0) =
     (1, K/2) gives u_{n-1}*xi_n - u_n*xi_{n-1} = K/2 - s_0 >= 0; thus xi_n <= 0 for any n >= 1
     rules out any RIC through (pi, p_0).
  3. Ridge-sheared coordinates p_0 = u + s*(K - K_c) with exact dyadic slope s = 247/2048,
     covering [K_start, 63/64] x [0, pi] via 67 exact dyadic K-slices and 208 exact dyadic
     u-intervals on [-1/16, 51/16]. A compact untrusted 2-bit-per-node pre-order tree guides
     exact superset dyadic refinement; soundness depends solely on the verified complete tree
     partition and rigorous certification of every leaf.
  4. Two rigorous vectorized Taylor-model verifiers with Jet-Rotated Lohner QR frames
     Q_n(u, v) = Q_n^(0) * Rot(phi_n(u, v)):
       - Tier 2 (leaves tagged 0): binary64 degree-2 bivariate Taylor model + degree-1 Jet-QR,
         with self-contained table-assisted polynomial sincos mod pi/128 (error < 8*u).
       - Tier 3 (leaves tagged 1): hybrid IEEE-754 double-double center (Knuth TwoSum +
         Dekker-Veltkamp TwoProd + self-contained table-assisted DD sincos mod pi/128, error
         < 1e-30 << DD_ERR = 1e-29) + binary64 degree-4 bivariate Taylor model + degree-2 Jet-QR.
"""
import base64
import json
import zlib
from fractions import Fraction
import mpmath as mp
import numpy as np

# ---- Exact problem bounds & grid parameters ----
K_START_EXACT     = Fraction(32603499, 33554432)    # Certified lower end of excluded range (< 0.97166)
K_END_EXACT       = Fraction(63, 64)                # MacKay & Percival (1985)
DENOM_POW         = 26
DENOM             = 1 << DENOM_POW
SLOPE_FRAC        = Fraction(247, 2048)
SLOPE             = float(SLOPE_FRAC)               # 0.12060546875, exact in binary64

# IEEE-754 binary64 constants
U      = 2.0 ** -53        # unit roundoff = 1.1102230246251565e-16
DD_ERR = 4.0e-29           # > 100x worst-case double-double op / dd_sincos error
TINY   = 1.0e-300          # guards against IEEE-754 subnormal underflow in upper bounds
SPLIT  = 134217729.0       # 2^27 + 1 (exact Veltkamp split constant)

# Exact dyadic K-slice endpoints m / 2^26 covering [32603499/33554432, 63/64]
K_NUMS = [65206998, 65207062, 65207126, 65207190, 65207254, 65207318, 65207334, 65207430, 65207526, 65207622, 65207670, 65207830, 65207990, 65208150, 65208310, 65208340, 65208596, 65208852, 65209108, 65209364, 65209620, 65209684, 65210196, 65210708, 65211220, 65211732, 65212244, 65212756, 65213268, 65213780, 65214292, 65214804, 65215316, 65215828, 65216340, 65216394, 65218442, 65220490, 65222538, 65224586, 65226634, 65228682, 65229816, 65238008, 65246200, 65254392, 65262584, 65270776, 65278968, 65287160, 65295352, 65296924, 65329692, 65362460, 65395228, 65427996, 65460764, 65493532, 65498252, 65563788, 65629324, 65694860, 65760396, 65825932, 65891468, 65957004, 66022540, 66060288]
N_U_ROOTS = 208            # [-4/64, 204/64] = [-1/16, 51/16] = [-0.0625, 3.1875]
N_NODES = 168560

# Untrusted 2-bit-per-node pre-order dyadic split tree (0=Tier2, 1=Tier3, 2=split_u, 3=split_K)
TREE_B85 = (
    "c-rlKO^YPgm39)^ghFDxR<A+<4e4w#ZoKkhu(qQ2ol>Tdtc9|yOc-V*y^LUn;2N4Fy(_2?RWQ8KLOEnc6<x)<86j$>o6^Sk2aNG7"
    "hTa(LUKIvIzoKZ(InO!g-W!=&U0sq|Bef;FE5G9N-se2$`$ng8(SLcGI=m^I>vq#7ahY><Sx@P2Z(3)Wo7H(Y?WOdAzHjJXp7y$h"
    "Yw+!?cKlnKxrY99>wH1~!y)K*{?x6@ENu$<vPXaD1iTv^%JI9`CWB$sOa@nIkAx3`Lv8c7!>X#~6xpKW1Eme0t<GJORn@$jkCxSZ"
    "PJf40f4Cg+_VcD+&9CxFdc5C_s@baOP~-9Lycz7#rv0iv84o7deWw`>=pa=?pLt(8;}#vJn)Atd<I#A~?C{~~x2@&we2ezvtCefx"
    "BjA)HI{J_{82s1hqYvNu=baCJ|9bPmN5A;xKfU$g?|%1(H~;f5gXKRAe);dCxBg@FFMk>Q@=tI6{reyN+i3p9O}gx=spLGPYU?Au"
    "gm7U)J{5f&Om^wJ0l%kv+!~MR7o2}Gs77PCYPzlo55#!R#~RA@_4#0f;j&LhA6N7x26fO>a-KfD=ewMYx;(v2#si%di{5LzJB=yr"
    "#rM0#1902rm^z+TM{|+ToFuNM&1Ix%@-fv68Tx>^bUoQ4a|OLR{GQ4b%RzW@GkQ-L`#4`Xn%RXNzpUvU0fas>9BVo~T_By#<$3C|"
    "86B`pd)T;a%DUhaXS`$9;S1?>rgh=yj$Fp)=j+Vrit|NHS3sxY19oeMb%(Ak={)Iwj*t(LDY}pj+)|d#SZo;1PfJpGG-?KXBk;x;"
    "xtflof^u60h3*+Q-0+V)ncF5Pgma!xLIS~<1dhOW3!}|r_|9@N#*|~TB_=*X3;}Mm+!|MV!2g8tE&>QpE=PP=k%PT?RSgt41Yh24"
    "wA`6jBRbR`WDS@5dh>_ZfAOdH-~7kl&HuSi!tmCIBpx3S&={3;86u$7T!fF0(6<vZ+J}mNex+aR&6xKY$SJl+ba}k^`srS9ndA8m"
    "UwFlrD0jx!D5EkLS^RN|=_qTUv6tdd<3TJ6bDCA1GeL8{E(@5|A4K7)iNdys!YB+Qoo%tLoE=84r8J871ipYUzg_Mq5Evb~j3eou"
    "rrITvobND9SR)XuMoXT2+H6d)Bb7j;Odl1YL)9J%d{#1yP1=EA%s(&|D?SJ-D!_^M7cKOGko>=o{_y6%y#LXMZ@%^4e;NGgeL4^>"
    "v>LLgGW?CORV26UdT_ry5@QvL;ST9SdOO@=WYeXyY8<ngqMb<q_&UaNvEhQ}BRMQ-7P@HK4n(3F!O`5kOUIxS^{XJ1w^pQpz*~|i"
    "VB*~dDF8lcE8Znm6f~iamxIEHjehG+>mFcBSV~<(a3_4E35f(*D|JRl7juE(&XSh%Wpvnt$vQN-1wo=%2rBsE_!hDm%M}FIB@Jz#"
    "<j&<!ECv@DPeclG?-&ze6uvuG6e`{#9=LPb%ZVJQrcFQ|Z2OSx7K=g#%i&O6k$4q@rJn@4)7~3`gyv-(I43tetC=)<T`vTCn9Dw)"
    "U{6VW`LYRtqr+}76%*ORVyF~_jAy1wQVH|Ho{=qs!>a_wBJnA+Kig9iRT^_eXfxcM1Cgu`SPVXzk3M?v{_kJ^;^qg-f4KSf|9yY_"
    "e||rQ1Q4l{1hD->_sQTRaD$BL4{R5{6g7qVs%~~hYz&RZrXaleG#L$W9{_zbH#Q%^IFxJNfh0ZOW9l#+FeBy2nhi?Cz+csEbI8Ry"
    "V2ZDpXBn=Wz#nt~BbfKbkOMh+IwNq}T>cg501Q<2BsxIu^b^JY%Q5y}Q;c2py1CZ^{~HGWp;$L;wy3c@lriH`>kanU#9`;6f-S<-"
    "+W@pf$PB=<CALHG3o3R-m|pt;pBEjmzm|-=T@ew+B>nK#hi_HQTmMa@{5D^fzzo6!mw+_X&`>A-No6hq!%*3ONVw*UP!9+=#T8ZT"
    "4AD08314Qlrz~H=Sz(~FjPg*tB!CAB3j%zO<5o}>2Kd{T1w6r%wo<ESh3%X22gE-);??ePwF3UC(FW5Kivdtzj+u^E!xj;#Zug0Y"
    "pH8|uyMs31hZ9%=K(o-jcM~UUebW!C)_<Q}g&pGLHOs#e@Ich|z_b%HPnf3}k80xc0q7H419Co=_=04Bzn070;T_n)uJ+)Mv&Sm7"
    "J6k@Zv9P+KpZ#?ikUrs`k9IqODTDijle&)W`Ni1AB>e#Grv~kJ1==GIZMN%_%SXY&Y(YEqTrSa?L8H_;-x=Nt(0*h1uZ&2-*4+F_"
    "Xnc#|kbyj(<2PYlW7)nM$Dm-QO#CzFGC~mBKXkx9?0oS52d__l@sDrORsDYcx~L4qWeC5pv><kBmuxZC$x8rOg_j3v!4ru2fQ))R"
    "GMx(E^n@=K0?^0FE7BGsZgeJ529uqpPoglOu@cZTtOzDI#N1NhghxJqnJ|8V{f>DGmWo+0-6sKk@q_h#j`hw5n<D5UnE$cdDU`3c"
    "T5L?;QZDKm=ric%ZDaGX#XFUBE8d09$c`|ZK@-Noq+&K_TAZ`5D`q|s;|>CX3I^dzGo^=>AeFe4#A<gw&=84P@318*FDGv+riLsk"
    ";#tl);=;zY!PUD6d;UOuIrjjj70JRDY;5twHMBaw=-iY@&=y=_KH}b7!a99KLHm;wqmv6K5G*8EyA!ed)fJ#;=g|91fi9C_NDl&#"
    "Kif#ZnB8ZW2D&kch4Zns&ce3B>3RLU0(3TP1n9fMk9|0D!pAs10(3VBq-5>Vl#`*sF`a5;&L|;^d9s<$Wk-p|3@wPyU_wl9vMZ8d"
    "VHS>`h?(wXZ6F~QQ8>iIU}Vw|YMvu5DNK$)3~X@vowguRsyO*zDFgG5<sxnl*g!H5V#(w!fy%x}*Gm~g06Y#l<`W<w<-t8NOGIs#"
    "x(qZPgFDj~nSdX_eJODFHkvNp-q8@e2lq^^Oyo_(nppvNYKBXt(3oo|ngDy-V>_#0x*(hZyN2WK0Lq9xSNe857UO{kbUX;=ka($E"
    ";deFpee_T)ZCD;-3D6_{&Bi=iJfL{8Q$|$<b)g~hA)lzRV4*q0X0`MY^CaI^W2^l}p}ZWyna<l#?&|&#l$RL(h^V{kSY|*OWV@mu"
    "`KU$gd1A};fMU@$!}Gs3EQ_eu$vI4oiLv0JY|a08P)+a4tT-3IOdb{4F-DSGnli26-0^!3&akb{60t-aZ?0J&N!;vd#Dt?5<U#Jv"
    "eRw-q8w13>8^mmw=H*;W?cNk3dxXP^Zx8<K^|$4_C`C0=YhWZ+k_8@#bwwb?m0B&t$H=$h0xXmwSK3r;pHy<7iR92E>aNahAN~T2"
    ">cpd*7*;~<I}ymM6_B&;RC8n&fjsxK!(h%7<q=_b1?9;FjP1Us-ez{O;l0_}OwXrmjsjwz8^T$)AgR0qZS<aoux|_QK?psB4tX$W"
    "i(m>!cny{)j9l?h7d?>`WLxHn^qt^s_7SCqv#EF<3yRcmAfrMKU%_r4OWbZy`Aw?+o<g3%Z?ry9H?`6)p-09c7lkhe5?ySDdIWWJ"
    "`x80x%`p;LTa|IPX1CaYM=*#dnIV^gKV5x8f{ej8Km|u^hvX4?t2@baoBP>#9ITzDxc{2jJHG(e5qra`;9V3+xM?N-?i-D{L8<_<"
    "7}vxD9@f5=M!zBKV65R7k$CKKOq$GW0{%`jtU@?t-e+vhee5qVvziCY&m&(`<I{*+@I8q+y%5L|h)jp#N=l-1jNptojz}#{#y;aT"
    "vecy7<PZhoZ__Lj$=?rDc$9n*I%S^WYc>-{)WNN+P0tx=%oTpdz!%0Uj&UU#HgY1nfcz!+`5DJC6pO*wMOH{m&$`Fr9pNuO1-R=Q"
    "-b&PfR1Re;I3|{P*BrH__<J1j5Paf5O~R*otzqk=kNl0)xfo?~dS=NfP5#zu#3bY{d2?pv<p^*ZhG>bz8#vX@aY2Ss!%51C&&bOe"
    "mY`=y7YDf6Syiu8jSvJv*jm=yJd_N98&b1_%slOVg$I%Dnwb#8<}cry|5spucp9d0j_@lyJY~$KR$Ipw$OiZ_LDRf$#BaXN!_#Ng"
    "yimIt5VQ~JIW$Zx47iHfcuQvhiZ9bjtXn$53F56?v7-6*LroJ>lgx@52%7-CI1ynC(KHPc7}t)p#&I5(dJXh2eSoPFkT$B_=YmO1"
    "9x?t9APE_qoe?rD1IhRFeW4U@!9{~(l)z{Sfq-1<Qz}+9rAH}~mlSzc5lDw_g=F11D6I|3@UF2_>;e9O(o3Th^|O2%+jFybr9_0r"
    "r^&5G$}(O7rJ!nL62$TxN|9(^%LMzpPouSQWCiasOU{x0!_+gD2vEc2P0nlVoo^~|g@~o|Lb5w9`HN7BKnS*y|F0Sf%|y#PcEwVF"
    "y*vQ&2U1$HH#a%a{Jz9L22}>81&WZQ+Ll_c_>$A6cL9de#%njo@Ma9N3DJGlL41y-pfzS2Ae@|QC}bF>O#KiJf_lg|w6~Fr<!s?#"
    "v!TFaNyD-od?%{|1hkj~F_AdW8<X8#cCI)Y&^JBKNZ~Re!VQ>kSCqebTZp?63C9U<SPuMSV=2QvLJo}fIm{KSEtHS~$N82%o32$#"
    "eG4daun)eYL@e~8cEIVJNkVKlcM_buA+BHu4AKd2u?6hBW~#GXF<TpCdsY>U7-Tn9$inLT0kM}rY;X~{_DH;jZQ-+97!0IW)1Hq8"
    "TUJ#Qe;{2r2i`wgN*v4b+>O-b2(!;eQgW@~GhcgjlN~xjq?R!6d0%UYj0c+r2w8-a@ZV7GCWh;l;$3Xw(V&v(F@sjjXv>sK!Nx!$"
    ")pS#qD(o+jnr_5f>g7%ieu!{CLMW%E%Lt-r(}BZE^X}`SUF`wN0FnA7SPVhYmGCw;2NH^}>VJKwA!>%fOiC9UUj&Vey_!ocyPz8^"
    "EG`!E#nqC!D1|}UDKK!DWzj-t+N6Q)q!vTcv?#AYn?Z&VBtC-KDdZNF^2~?$4<($Y<~d#lgL9zea=zG_iCen@G-L*g)lz2@SR0c-"
    "d@2W(W+=3rRrBFY|8s7LfUDZ`)%V+xqL(C!?@&_Xs1)j?xyY0`r`9)+Dcu2<DI&p<C5!0TW>|(YuJ1D}TlQ*;I158%0<Zo;;^aCX"
    ">*Zpec`1`#inv0EzZ9{Th<GD@2OY>Xvv~8C0<Nq;NYvLm<1v@@Yvr3ZMRCZKK&OrtjM7STz!UR{c*ACEu&143nzIe14D7l|yo|Op"
    "Olu!XNQ4Zfwg>$y%>*TD0FKi#sBYTQ-&!)#0%Ga{5{(2rI|>(SP)mcb-X6US5}!zif5+levvc_|7Y&{XC9d#ez8Q%+tYUP&EV)P3"
    "QyP1E*@D<K7R-<QBTM17`7%O_oWh6Y*_Wan@W*@XQKPO0r3Gf<^_j9XEF~x&4m1~L#wFtiB&B)XL4)4HNi_^^lf(&7Sg@suH&(_I"
    "hVRWGGO<93L&}et?2|V8p?;%<Iu0bK0y`7(&<QAoe7VSXq0T%&i2+_kT~Qd?wQgH2N6)0sGU!sLB)G1X7n-xmRhvDJA`JeamU<8?"
    "o3vPnp^j`M_lc=Kw#SfQ(#Yt180n&FF2(M?)_u<uDQRg`-iq}n0ZA+98d?LAk&>0T53~@b@->t@oL3!MOui4kl(dy(yh4y^DTV?4"
    "%*iDuFe%yoU?XG|j!57IE0MVj)w^sd=3eXg3K%DJmM9`)xh{G1-IGG{nbgSADbYm`$U`y<L>L<|svVRduA+I^YN1~XQ-k4T8swad"
    "G_3Y47AOi((x*a&JLsyha}X#a<!Parv9@blcc}FJprECS>^(u%DC!g4Lm>)dcWdd>T|3r2N*g0cTJ1@bk_3f_W|x3rCR`@}x5BlM"
    "w-uu#jcdeFDl5dOj)u^H?*z)MW-E5J86GMAs8gMskHfU_N$O_+hL$Q?Lt&==A2TCS=`;u}=ar-Whb!KS<Qp?}tMc4~BbYW=%7C57"
    "5T21(yO11mhf(HaGzM6t@t|qURRL3iBc<S#VJu$ruJt5WR_>vZboNacxNUz#BAAu*x9u<_Iq^x(`}lbY74~u`$*<R%Ry=7g*BRGm"
    "lkp7GH(vy#cso$)*fd%>Z5fA&tgc|p*Fzkqx6uTQ+L^!akjrL1ZZ0>J1zp^NoSRJ}zbz|F>sopzaXL1Z-m%WJ%*mn(TtUty_}hN+"
    "VAW|jrj;a0xt%4de(Foh;?_9o^o8S~^;OzZpy~9TArx<=@knLHeiirZKy{Chz7%=!cb;Y|@pd%_<2ru_F2^WHS+B32mSC0!A6@JN"
    "OMgJ-&I8y6O6xu~Ywugf*UaBf-i?ZMTlk6?t*Z`klqoE0(-NOZe+nCbh-vo}UMOS;mfmnrdwPY4LcWntGm&bFUBAxA5P)eH_-~<{"
    "uGJxhs!-6JXjlBKsl(w=+6j<YK_*+OPx7u68Mje|ODZE=xkP})mhUVqY|*o}6kg22n{urh&*TDFrQZ&3rQe<tfdFV@%SSk5@qHi@"
    "GP(g(S|#;bNQzh@aM8S@MpNqmJz$$IK$-_JZ76w@;PH+$-8OoPZHcZ(@I;Cwcetc|%X<VqrYxO)OROg%U!qu9D&ZTcS=Rm$g&7v)"
    "U~{R93dTYjcvs6ET$D>In}myQoMhpwl}rt^)S}PusnXanV85Zf7){?}l5&?oQ%`yV3{EN~l9g}ST@p0qpLmluY)*XQjSB%-vN=W?"
    "=8fRQ8LO?aba93x>bCUqRX*2-l*g7h3_HFnL*i{<I9X{!;v3?7?rMu`CH1~idk%dJ=Pl)q{&pUBV3qzMb&xorq(vRoK}#u~#BbH8"
    "k5gi(SkE>Y?*T&z2i;ad^!;I^d`;6K_N~KE!eoG?I&U0_3(3t^QOrRtsrLr)DlUx>zm}jIsY$JQf*M^Hb@1=0)r?}SxK_-4G8t$~"
    "vNS~kPZi=7QX;GE5{R>5fiGF+h0f~NM$rY3(AGwLCUt8(ZyRz0SQIGA=Cfs4qV&)4ZTbph=1hf-d3mkG0D`gS;Kz3Z_Ck}r*J$5i"
    "4*E*)393JakEbA1LE_*%{x4~*Wz?(?^qkbz1Ja0&hdBBkheEZda9Bm|`!;~$i>SB`YhZ;{%TcI1)spFDr3KWoumj*G<$RNo(rP`^"
    "8GN?|8PqbiK!dR<0h>H3eDrI32@2w1s=67Q6j!jIzHgj!vEIt9{v%U&?PADur_uulBjt8*fKhy|vtk92JY+qop0>g~%oyt{R5J}E"
    "soATgz#2;{z_gLNBk2}bk4l#h<5+)X6Tj1kMuR=2ejt|NLoT0z>a0g$r7+p%U4osgZ%92$o3c1^et|yCRdyrVl^{U=ID#Sc30R&X"
    "f+-e_?{U<KiL=fzju;DA>d2W*wOB*S=0nl)%$Fv=WVlRd3L2-;eDZa?WD8b!YHzn{ip=a4f2q;5w?xvnq?&>QlUqs>aI?6Ctumlg"
    "x1|rCC2=8*bZu+qCH0qlfP;HN6I4EBkqM*ot#8uEnTN*hJv%s=K9*C82qvEVBAD<Hv6CvMa5f8+5--dmeawrH?AO9H)71O}-Bp36"
    "+sKN6KEhm!9n_S%9^<a0Ol*lm%|vr8qc+)%Lj^gUENdo0sPU?->6!SzR;vhX!a?moBvKNR2$>YN4qvN;JX3u#^C5bgE{1?9o>V~M"
    "!fJfaHbxS&7iOC<5~!rst_Bp=UU3rn&%^R<6ICVVEICaJ#%+~Y8w6R6=dr6b2M;Z>Crt(Ng<l89FLOKDvAnZ(o<EPSa;J;%_0kqF"
    "e4e)nu@))ybAk>4Iau3?u9q<LDL1Ro@C4%2Dp^FqolGs+nO_UDZIygC!BK3`Grdq%?P6%m>_%H!CSnf-2EQHN^4;~8MAxOwO!)+4"
    "<bIVi$>K|p<tofEQBWwo9%?Fg;PY*$j}mm;lv*lV;B}(8R@N&{{QK>&?!i(Tc_Xsm8(M=z7Ls6DnCQqA<Os?o*y4Kuh{v%7$iik2"
    "BH_nKzBEku!dqQ_&AY&|EVgSk;aTPTRY_|}KuetNwAqeJIHlML{iEJFrCtA(E0M)k*a1Q+i3e|4s#OZ12j(v~H<3Y*N>9y_&DqN6"
    ">B3H_F6jBmYL2SmidId^*@P{`7QugY<J#VFW~E_*CbdWuR7i<+J%U`sDHiC1#xn>BRAP-Y{Z4s0urP|paY~M=;ac-6uveqHZ4}HU"
    "qHugqh?E=A5WM4?F>_llx(GpFtQc**d5Ly@fx|q4Yz1(Rw#MN(slRMwtqQI&4)a}k!mvJj{g$wG#j$&@b)XW1YgU7BRUM^5WVjOq"
    "eK{Sh9V+Iuh0b_PmnR{oqg4i=B!O#YwYO-XeX>geCHY??8*XE7aZTPr3W|4Qqh14SA`!LJ2Qppz!e=dlo|>f^*Q870%4#RCI4z_m"
    "=t?+{&-bqSrAS^2QB+<#yhf@C0aygjtesMq(ua%ei+NEI`Quc47EGFUEyo2Gj6&CHT;L2EYMknxaBNgyW=jHyw#-^0L^q+{Pnqyw"
    "78cx9UQVL5a##iRzAvz_>{zUVh(D}FEKg+|e3(maLs8*o!J?ClwZ-?FNeDb;QPIyxm&fU%Xb`2mETuMSSoHvjov=J>Sf_6yZ8O@!"
    "HIlvrD^k4Ll~EN>NWx}q&2n|&eKc`b+3@bcnDo*RFDH;o^2i0-3-ePNLu6fEK1_lrvU(4fEt-!lfyt&xp1>H%pHPz|PX!3J#Kk6h"
    "2sKEOR4y#vUg9P?ii2$CH4M#W&$r0aJo)O_CdR?bYUv~3#G8X0My;l!+abYogVW72)1e%uZ$<s6hhQ^Pxj>ebZ0GxUnL8igu>SnA"
    "mQxEzqvU6*XwQ66jC{jaY+Hc`Fzs4Z*{wMt9hP9ZVD{H&;5#z;#`KM?n~~`HT_F^#3ndYSb_;L4OVNr|*GE13*kC&ZP_4F4bac1-"
    "+KNVhK8PWCzmnPI6{H$_8iTKp;@F2Tvdf{)<1$ZcQ;n`eYSA&g2Jx2j8O^4x;}uPL76jhMJMvTsQm0d>f5Vg~si>S-;8&R6rhKZz"
    "|5Oaeb>4U3Su8FzH)*S>=*E&gf9EV>TsK-FF>70vF8HP<GcK&YO@sDsYv~$|HtJHYm9!~J>4>gLqfrGICk(jMT8+JI!&7dp?NE!k"
    "q1P5Pzp}p^N1|>)t<!9HdCvXnDPLu7I~&E>EA^))&7Y;kfsVr+`ge`h3k=u&M68k%R#?663vOS7Cm4m3#>cJAGLFn$^dw-t7g=VM"
    "D{v$XWu@cdeB9xx0HzWB@5qd5L=k=1^2&BtfG86lEZLZBVA)r)Mw~%pDcMwwW@6PuO}MgcX@%F?dFE@prKxAmK4i&hJOH7#K8#Q_"
    "mpC77SXoh^@kq86`LGno4Uaj^jU|X(5rw_c=t@jhtF)yHge)gJT5or&mc9n@#omqV(_y>>V**SuE7}4_Em@MUqWY7>?MuK6UzB|5"
    "wnOK{)vu&?WR{`Igl14vwh#Be?E>>%WnEh;2D#BY+~u2Iqqo;+paA>d6w~@zeXp3_=h91>XbrmDDU<ZG{GjHe-$7X)@AerTI$x28"
    "zfE6o{IAY_`bT$^|4hW<722Dw<ORCw7f!x;-urcaqJX^5T{=e$%#E^fO~z71BQ)fT`#7zA<qEG;)wMOKtj^4@w?seRNjR26w3Y7n"
    "x^WA-E^HxD8k2`x;%p_dVnWweS%~VWBpWELJXfQ#K!3Ouqp3tQ5vt?ruq<;ZIpMlyAA3VBCst`-!C^M`%lFF?&WMl9qUds~6dwgy"
    "6$;PfG<2}o@D4>82>uJ>#QLKI!G5YC;%Ig01ovRE!=}CDZt08pc&6_O;Ab+-4yulb$l2qqvLcY0s3uQh54doLZJHy#iXxrmucQ&$"
    "-Te&5x(wDy*Dmf8z8T|mnqM*GpM!S)4MCjr`=>cD|1CfrLB(~X!}^;E&~sn4t&1V_!m_Z_v<Xk1YU1cVL7Wku?uS-ZtB|{)t3eu+"
    "B)hILN5XfzXjojht+5z%A(Qq_+$+&oV1{L{=qgRRXjSo0hvqAKkg-afEJBAhRByD>7JIU&9cN~-kvgp29KEX5HwzGEnV{>SW~geE"
    ")>pk5?lbLj*1E!^X+N~Zm+bf@>ldBumGrlSF+}saUB2?8sI9?iJ+R)svnQF5xZObyCtGnKX_`rgki#o3{VbuQ-T_AUHB<6caEq6x"
    "0Nd#X>m`MLyTks*wJrncGp!8I4>;=L{vU}ZFpIB(odT#ttEq6xu^Sds^W;m%eZc-<>5h7y4)Al&wT*-D7%(Be4au&#M5!BXdFq8$"
    "cHbtEFci8HV3>w}`7ACOw7zb>JY8udiq?AvR&8$G!Rp9f_HGK_8{N^TjS591uu(*#w1`%xnbq;b;#%bmwzwtTp5T(bdpazm(zo&3"
    "bJu#d!gJ3`0UoeLf;H?wru6R|E|n81C<#e~Nwx)euLS`!NxYBLZQBj<vSv1XeUo~fN?Vwm()@g;*L{$%!{FRCfLJ)RYXM~!d`KP("
    "TiGrPi%^IIeTS^mGTo=)@Qq7&?m`<LY!>EzmAkmVwv}beELPKAFf0QjaLl@}_!d@HX~7+<Zl+@36s>%bH+eHtG-+c`8&F#5aoivw"
    "><Ke2qM9>9SM3)(>M;59L9G2FtPEoYa)+cHu*)*_CA_xJ&EoQP{IDP%G#DjWDQT4oH!z`lkabJ4Gc&s3`|t$+_n2_H3c43gW-&u="
    "1RXoEwO~%0-s<Q9VR+<5mRXCce=H=8&I1}nI$OGLsSQl%3gn!W`{@dap$XmG8+inXty%%V-3}EWJoiOtB`6kg+P@Yzxb8{rh-+Zl"
    "U>2>o`h*;3^G$kJI`~|OF9p3Q(KM_b*Xq-?<xFU(?~xWKG~^iheV=+?Slf6ZcV8>267-okD5}l4V&Xa%R^9W+>~Eenm#yj7w%*@_"
    "s$bK|K89kA7WfZK>7-dJTL{tzoO=262pVqYlWjBq?3bwiK!9}XllIf_Bv{^UJyL+<O<Yyv1JR36pI93g0#@j3x5eeIh<WbR3Jrlh"
    "1a3b?q<VD$LGw5Aw6S%bUAz{nEm?2^-282!sNsB0=KM&dUb)|q*s?Anw4wo>DnOc_75(>$X}{!JT`~{7vO+|;0;c%(XbALsANCDk"
    "tSCR}l^J^wpVFiiprB|`Ix%xft04`~rzweg5+eByX?_lZP1|K;sBCw}D%M9kkmnXdJG5q1%sd8d;Y;ML3zMxA+0rW)D6$`G{wBs7"
    "){~)&+?Vu!yB|Bzvz4{<V|U~3DBp{gi?$+Q90^zxE7}OpIl7~dST+_mCdr->ES`I6sDR6Cqzcy10#BK1YZ^pF3oOy-={RCDW>Lbx"
    "IzZ!@O?nb;?4@3ok#=`nUd<15$fAMOLx}bREi>t8#x7x$A<Ecku`euFu36N8tU$H=h6uN3Lv^=vh8cBfaq?^WS4{68%3SV4!`#ys"
    "Q52`ZgL9|s{PBR^HFj1JIdl?lLsU0E>!pkQC?mc*=08l~j|c(BH0w0-4{<&>J!Mo*^WscbnTpr<wNO9#LXyvjyW#w%$3C~~GXEP7"
    "VtxW|8J=hY0oSdj^&?r?FUiyi>cW|2=h=QZUj5=gmIcHf{N}DM9bp9p^2`pfhAI!~inz*`&_wHEYbn2Gf}}W>joIh3gS8D4sTpW("
    "$8+I&@j9DGK8V>Z2`oM@%~ua5^&&EvkR_J@_bmxQCvvoaSx}=-PCgF>_7V*cA1Ex8Xs4`kN<Ka>K%Vquk)^2>>Ni%$Ef05>^@Hwm"
    "d@c3QV$*!Rbn254lA)H^Dx<W<Sgmf(%b_gK$+{b0QmzRp?U<}}u_hzd;p-gwJ^XT9)3CL&1lH`!j@G{<CseK`tUXI~d`6=|03k?}"
    "$roe_of4|g6xol8=}}r7rv=gC-B~DFDZGb!5Z*5Q(_qrWjo<DEz=Rbf9~@@3(72W>A8E3vqv^2Zc=d~eOqbY~T8(T~lpn5qj&BkC"
    "|C98Eljk0Lvm3a8U%lOVSdxOcNB_^dr+l2UzDtMT<Nm~@zs^tS|4cs|eoL;ANS@dw;kA2;D_Y#;Q}E$&G~WA#WQ95Pu+GRvKeK!E"
    "qt9__cm3gYAy(YUz53PbFS_2tmAkXMebIe`w9A&~Z#UlXj0OjPXSAumP0o_h$-h9bNz9#72~OZqN@rsFU>&Jr{5^oSiiy^4tB1-1"
    "B>RZ+KW4c}xqgR6nj@r~(ala~$igtMJwl)|clr=}rnyq&S7I#oL7r0qvdT{OGi$^_=aS?ZPAn<!3+!o9wSRD`tEuvWJyVHL@=c^6"
    "90h;c9KlnLZJIaEa;e`RMekXLZQqCc67%^)i@?l93lBWdWs4VL`}_6wQq{lW%Jbuf4us3z8~9?dQi5+q*UFCkLTc|Wub49+K{M?x"
    "U{*QwWnf{!$>=c7soxMM88STzn;<10WdGbP3XL}U1~6p+y&rW{&zgj;r#xypWIg4_{L(pL56Vkr;>E|0t5%2+MtU+anrc7QCTdH)"
    "AIWPfUxTomcCSgUJ5TqeJXVwVC3JY9tFiFs11oC-I98=$<?~5IEu0Ci)5j8(SSK1aJA}u{(nSoF1ky7Ssr@088ISecE7!2_WX6=l"
    "{<o15-$)_9{wkuR>&!>by?Xs&M=av{bGlnS$O;2>z5xQ#b=b($W=K5YO%d&o6OLHHsoIG&*ykFEG3)&7ESqtj;K&szy*uU?<u76u"
    "vs*$V=TR?Oia?V$#~Z#o2<u^LJe|0NtQWq_jLT_H<wa9U5BCdSmcED<6%wBt0y5PsbxWeqtvo~cN^QwSSaC?3nWYOtvEEqO26%vw"
    "%(8ac+S#hM5)xtXK_Nx<7D$rE3gM#mi5yG)MQGNpHjUd~Gk=wbupGKpA<F!KR}BxHtbRtJ2{z{%u{Du*d@jV)4>(-PUeckyUh8%x"
    "ZuiKSH)OGq9%6LI;WJ<FfxM9Pvr@Rr_SpfOX@~r0pS|3R#JXOQvHSYE=9hR_e<e|NtL)*tKg$Iv?omRvOYz6+S{1;a?8EE4?ccpf"
    "dtU!4{%rX;VSTa1UaQv%E8-MeoXt4rNUE@=QIjFLuVV<IoSvz#bxi+WDW>UzLx~dc39UMGUwh3{?XM;5tbJo|oHX=iWc-owP#hpt"
    "a3~3blIHi}emZL<cwpwkxR>@U@o@+U8@>xF+62Bl?Kw+c$l6NrR)uKf@+dr%%a(oV+0muYDLFaR4knJOB51;OE&KkRgjr}J@9h^_"
    "NTK=7d)mX3E$oLi+0n863H>7%m*oWMK*<8ClxX?NOob$Tgx=G*AANh5*N;-ge2TwE9O^N1JrzUp>&uCN>Qr%02CD5C4Aph#|FH^>"
    "5%N<B_VDfejAWzpH3fs?JVmggGZTvqH@3zk`nn<&JYwW_{)TQ7_fS95G9+M*Rh&Nj<|KM61tI+TbRR2nrYEAwi0<X}NHi9~KP>wM"
    "8#j#}Rze0y{Hg0^Aw3L(%9l@t)qV)v@rT-{kbC)=b#Df}c%-E(xnHE4(YE^4f%Pvr|JxVhq`~3x*ok;%0p4)pN;oh^33AA3oY=qS"
    "mAy~c3r7X&^ulpkb3SAGW(m%Iy9(v_axMYm%W}O0(GA7Fsh?vEmzT4|QrUI|!c1c43g%thxuEnh*gd7ond+6-k2p17c+2NlUJmF>"
    "dUsch1tP8kuop+P4*k1*$=`Bl#-V(k^O|g}!Il!`5A6^2FF(WNNVU+Ciwv~oiZRsLw<ky-(O|VqeCPKb^OIkGh=+V8&v<21D;^DF"
    "8&m4dBbJ*GbUbcZ_jhL;lj`~arY5|kM(SY%^RpF`U^D0xD>2~ixd6A7>BRMIz*o^`Ne%I`=)IV6O#adgDUtB*RE3)D2BZmHgT;Rn"
    "a+rOpND^eSE@Xy<{#~QNqLRBjyP0~bMiU!_LF=x*AyMFq{j<nuJj!1_-b_1-Egx?orH|UObT1Z{m3buLsUJxgS~Y2`?+zX8BJOe6"
    "M>L*4pZK>v&~;JZ>r0L;PLE(A9Y=Q3U6RiNH6@3+^4_L!-$4lcDL-?tu>Bnw;zy!Bax0E4IW}bP;;pn}S#6#C*ni{fHpHlxoA}~z"
    "##{}LT{wJ|%g^O@v>~0X!2i#yqV!<JUOKT?OAo9J=ZVkoiF0w<{+zVD({cqur?JFufDc&!U&cYhPU=3c@2?m-r)zAma*toO<Bsmt"
    ">lYtmWuKGw_Q_*e<MXejl^o)1u_TsX{N%A$<1V@zmaCtihR6!(t|)pb@1xAm!$X8D_j8di{tJ3Kjo(Lc&a-RcokBr535ep=DyGj?"
    "J|FArfx56?9BT9&stSLh%kIVRC9Minovwb5C(w3J!&?~j2|k~-v`SY7@^60Ctf6G~*zw`sX|qwjM2##v%*X0AuUQPMa`wf_ln}9h"
    "98cS&L5$D$PCMD7dzS<61v(_Tw8HCb1TISgU&r5FUmc2z?(F9sGWyqUcNS+dSB#2+>vRvuK1mMw4^PDf4oCf^>R52uktSmhOx>3("
    "))b+8)i~uTs~P?>Inf7<u>?qzMb*vOey4Y@S7xX5?<lL2GkFzFw<@9KI{f080{%kxxeJu;Ny{>g{LYmDOj1`AtAqOB0^WESJ}1v*"
    "k*Y|3wTfpy$(<H83cO@JJocr;oVpAx25YL;7!07L=ezgZMQD0t8*;SpoI$=AEm4N&7=NWO>aKqu;<3fqc{I768sbRX>J2Q`vA+QV"
    "cIm6^=F_0-d{eB<cWbswJL#*P?5B%Y@BIj^g*=U2IJLcQ-m)`0Uw0B&<Q_4u^u*Wy$T4^peMa4jXX`Ggw*>18WkLu6i9Al{Z45b_"
    "BRHpJ^XK!$ppEr&xc!XGl*0AC>^$sb?zgRhBv!%0s8IY+XUSI?Me9J}a03nEPtixTc1<g{yQZJcbMbX3ADx4%Rctoy@s^USH~;=3"
    "vQ_@Ujh(XAu6Z6E$uK1O*BcvYRIX`yqG*F%#G1edVtDkpq1iM7Ke`YQ_DZ)DvZADMI-Kv7yXM^8rEgkluOg|ER^4P)f4*iS#-wo$"
    "S2jN{qg%Q6++#={@v$&@(ymKZQGq+V)Lm$Lj5NiRWI`OR<a}TMfqcPv(HB4eQ7%c&jTb^+b-W$(KcFWxg#"
)


def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


# ---- Exact IEEE-754 binary64 Double-Double primitives (no FMA assumed) ----
def two_sum(a, b):
    s = a + b
    v = s - a
    return s, (a - (s - v)) + (b - v)


def quick_two_sum(a, b):
    s = a + b
    return s, b - (s - a)


def two_prod(a, b):
    p = a * b
    ca = SPLIT * a
    ah = ca - (ca - a)
    al = a - ah
    cb = SPLIT * b
    bh = cb - (cb - b)
    bl = b - bh
    return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl


def dd_add(ah, al, bh, bl):
    sh, sl = two_sum(ah, bh)
    th, tl = two_sum(al, bl)
    sl = sl + th
    sh, sl = quick_two_sum(sh, sl)
    return quick_two_sum(sh, sl + tl)


def dd_sub(ah, al, bh, bl):
    return dd_add(ah, al, -bh, -bl)


def dd_mul(ah, al, bh, bl):
    ph, pl = two_prod(ah, bh)
    return quick_two_sum(ph, pl + (ah * bl + al * bh))


def dd_mul_f(ah, al, b):
    ph, pl = two_prod(ah, b)
    return quick_two_sum(ph, pl + al * b)


def dd_sqr(ah, al):
    ph, pl = two_prod(ah, ah)
    return quick_two_sum(ph, pl + 2.0 * ah * al)


def init_verified_constants():
    """Generate and verify all DD constants & 256-entry trig table against 60-digit mpmath.iv."""
    mp.mp.dps = 60
    mp.iv.dps = 60

    def to_dd_checked(val_iv):
        mid = mp.mpf(val_iv.mid)
        h = float(mid)
        l = float(mid - mp.mpf(h))
        dd_val = mp.mpf(h) + mp.mpf(l)
        err = max(abs(dd_val - val_iv.a), abs(dd_val - val_iv.b))
        if not (err < mp.mpf("1e-32")):
            raise AssertionError(f"DD constant verification failed: err={err}")
        return h, l

    pi_h, pi_l = to_dd_checked(mp.iv.pi)
    twopi_h, twopi_l = to_dd_checked(2 * mp.iv.pi)
    step_h, step_l = to_dd_checked(mp.iv.pi / 128)
    inv_step = float(128 / mp.pi)

    tab_sh = np.empty(256, dtype=np.float64)
    tab_sl = np.empty(256, dtype=np.float64)
    tab_ch = np.empty(256, dtype=np.float64)
    tab_cl = np.empty(256, dtype=np.float64)
    for k in range(256):
        ang = mp.iv.mpf(k) * mp.iv.pi / 128
        tab_sh[k], tab_sl[k] = to_dd_checked(mp.iv.sin(ang))
        tab_ch[k], tab_cl[k] = to_dd_checked(mp.iv.cos(ang))

    s1 = to_dd_checked(-mp.iv.mpf(1) / 6)
    s2 = to_dd_checked(mp.iv.mpf(1) / 120)
    s3 = to_dd_checked(-mp.iv.mpf(1) / 5040)
    c2 = to_dd_checked(mp.iv.mpf(1) / 24)
    c3 = to_dd_checked(-mp.iv.mpf(1) / 720)
    pi_hi_exact = Fraction(float(mp.iv.pi.b))
    # Ensure pi_hi_exact strictly exceeds mp.iv.pi.b
    while mp.mpf(pi_hi_exact.numerator) / pi_hi_exact.denominator < mp.iv.pi.b:
        pi_hi_exact = Fraction(float(up(float(pi_hi_exact))))
    return (pi_h, pi_l, twopi_h, twopi_l, step_h, step_l, inv_step,
            tab_sh, tab_sl, tab_ch, tab_cl, s1, s2, s3, c2, c3, pi_hi_exact)


(PI_H, PI_L, TWOPI_H, TWOPI_L, STEP_H, STEP_L, INV_STEP,
 TAB_SH, TAB_SL, TAB_CH, TAB_CL, S1, S2, S3, C2, C3, PI_HI_FRAC) = init_verified_constants()
STEP64_NUM = round(STEP_H * 2**32)
assert abs(STEP64_NUM) * 300 < 2**53
STEP64_H = STEP64_NUM / 2**32
STEP64_REST = mp.iv.pi / 128 - mp.iv.mpf(STEP64_H)
STEP64_L = float(mp.mpf(STEP64_REST.mid))
assert max(abs(mp.iv.mpf(STEP64_L) - STEP64_REST.a),
           abs(mp.iv.mpf(STEP64_L) - STEP64_REST.b)) < mp.iv.mpf(2) ** -82
S1_H, S1_L = S1
S2_H, S2_L = S2
S3_H, S3_L = S3
C2_H, C2_L = C2
C3_H, C3_L = C3
S4_F = 1.0 / 362880.0
S5_F = -1.0 / 39916800.0
C4_F = 1.0 / 40320.0
C5_F = -1.0 / 3628800.0
C6_F = 1.0 / 479001600.0


def f64_sincos_table(x):
    """Self-contained float64 sin/cos mod pi/128 (ZERO libm calls; verified error < 8*U)."""
    q = np.rint(x * INV_STEP)
    r = (x - q * STEP64_H) - q * STEP64_L
    r2 = r * r
    sr = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 - r2 * (1.0 / 5040.0))))
    cr = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * (1.0 / 40320.0))))
    idx = np.mod(q.astype(np.int64), 256)
    sa = TAB_SH[idx]
    ca = TAB_CH[idx]
    return sa * cr + ca * sr, ca * cr - sa * sr, (np.abs(r) > 0.013) | (np.abs(x) > 7) | (np.abs(q) > 300)


def dd_mod_2pi_fast(xh, xl):
    """Exact DD reduction modulo 2*pi into [0, 2*pi)."""
    big = xh >= TWOPI_H
    if np.any(big):
        if np.all(xh < 2.0 * TWOPI_H):
            sh, sl = dd_sub(xh[big], xl[big], TWOPI_H, TWOPI_L)
            xh = xh.copy()
            xl = xl.copy()
            xh[big] = sh
            xl[big] = sl
        else:
            k = np.floor(xh / TWOPI_H)
            kh, kl = dd_mul_f(TWOPI_H, TWOPI_L, k)
            xh, xl = dd_sub(xh, xl, kh, kl)
    neg = xh < 0.0
    if np.any(neg):
        if np.all(xh >= -TWOPI_H):
            ah, al = dd_add(xh[neg], xl[neg], TWOPI_H, TWOPI_L)
            xh = xh.copy()
            xl = xl.copy()
            xh[neg] = ah
            xl[neg] = al
        else:
            k = np.floor(xh / TWOPI_H)
            kh, kl = dd_mul_f(TWOPI_H, TWOPI_L, k)
            xh, xl = dd_sub(xh, xl, kh, kl)
    return xh, xl


def dd_sincos_checked(xh, xl):
    """Self-contained table-assisted DD sin/cos mod pi/128 (error < 1e-30 << DD_ERR=1e-29)."""
    q = np.rint(xh * INV_STEP)
    qh, ql = dd_mul_f(STEP_H, STEP_L, q)
    rh, rl = dd_sub(xh, xl, qh, ql)
    bad_r = (np.abs(rh) > 0.013) | (np.abs(xh) > 7) | (np.abs(q) > 300)

    r2h, r2l = dd_sqr(rh, rl)
    r4h, r4l = dd_sqr(r2h, r2l)
    r6h, r6l = dd_mul(r4h, r4l, r2h, r2l)
    r8f = r4h * r4h
    r10f = r8f * r2h
    r12f = r8f * r4h

    t1h, t1l = dd_mul(r2h, r2l, S1_H, S1_L)
    t2h, t2l = dd_mul(r4h, r4l, S2_H, S2_L)
    t3h, t3l = dd_mul(r6h, r6l, S3_H, S3_L)
    sh, sl = dd_add(1.0, 0.0, t1h, t1l)
    sh, sl = dd_add(sh, sl, t2h, t2l)
    sh, sl = dd_add(sh, sl, t3h, t3l)
    sh, sl = dd_add(sh, sl, S4_F * r8f + S5_F * r10f, 0.0)
    sh, sl = dd_mul(sh, sl, rh, rl)

    c2h, c2l = dd_mul(r4h, r4l, C2_H, C2_L)
    c3h, c3l = dd_mul(r6h, r6l, C3_H, C3_L)
    ch, cl = dd_add(1.0, 0.0, -0.5 * r2h, -0.5 * r2l)
    ch, cl = dd_add(ch, cl, c2h, c2l)
    ch, cl = dd_add(ch, cl, c3h, c3l)
    ch, cl = dd_add(ch, cl, C4_F * r8f + C5_F * r10f + C6_F * r12f, 0.0)

    idx = np.mod(q.astype(np.int64), 256)
    sah, sal = TAB_SH[idx], TAB_SL[idx]
    cah, cal = TAB_CH[idx], TAB_CL[idx]
    p1h, p1l = dd_mul(sah, sal, ch, cl)
    p2h, p2l = dd_mul(cah, cal, sh, sl)
    out_sh, out_sl = dd_add(p1h, p1l, p2h, p2l)
    p3h, p3l = dd_mul(cah, cal, ch, cl)
    p4h, p4l = dd_mul(sah, sal, sh, sl)
    out_ch, out_cl = dd_sub(p3h, p3l, p4h, p4l)
    return out_sh, out_sl, out_ch, out_cl, bad_r


# ---- Tier 2: Rigorous binary64 deg-2 bivariate Taylor Model + deg-1 Jet-Rotated Lohner QR ----
def certify_tier2(ulo, uhi, Klo, Khi, max_steps=2600, chunk=8192):
    B = len(ulo)
    if B == 0:
        return np.zeros(0, dtype=bool)
    if B > chunk:
        out = np.zeros(B, dtype=bool)
        for s in range(0, B, chunk):
            e = min(B, s + chunk)
            out[s:e] = certify_tier2(ulo[s:e], uhi[s:e], Klo[s:e], Khi[s:e], max_steps=max_steps, chunk=chunk)
        return out

    uc = 0.5 * (ulo + uhi)
    hu = up(np.maximum(uc - ulo, uhi - uc))
    Kc = 0.5 * (Klo + Khi)
    hk = up(np.maximum(Kc - Klo, Khi - Kc))

    killed = np.zeros(B, dtype=bool)
    active = np.arange(B, dtype=np.int32)

    th0 = np.full(B, PI_H)
    thu = np.zeros(B); thv = np.zeros(B); thuu = np.zeros(B); thuv = np.zeros(B); thvv = np.zeros(B)
    p0  = uc.copy()
    pu  = hu.copy();   pv  = SLOPE * hk;  puu = np.zeros(B); puv = np.zeros(B); pvv = np.zeros(B)
    xi0 = np.ones(B)
    xiu = np.zeros(B); xiv = np.zeros(B); xiuu = np.zeros(B); xiuv = np.zeros(B); xivv = np.zeros(B)
    et0 = 0.5 * Kc
    etu = np.zeros(B); etv = 0.5 * hk;    etuu = np.zeros(B); etuv = np.zeros(B); etvv = np.zeros(B)

    q00 = np.ones(B);  q01 = np.zeros(B)
    q10 = np.zeros(B); q11 = np.ones(B)
    au  = np.zeros(B); av  = np.zeros(B)
    R0 = np.full(B, 4.0 * U)
    R1 = 4.0 * U * np.abs(pv) + 4.0 * U
    S0 = np.zeros(B); S1 = np.full(B, 4.0 * U)

    K_hi = (Kc + hk) * (1.0 + 4.0 * U)
    EPS = 16.0 * U

    for _ in range(1, max_steps + 1):
        if len(active) == 0:
            break
        A = np.abs(au) + np.abs(av)
        q0_r0 = np.abs(q00) + np.abs(q01) * np.minimum(1.0, A)
        q1_r0 = np.abs(q01) + np.abs(q00) * np.minimum(1.0, A)
        rho = (q0_r0 * R0 + q1_r0 * R1) * (1.0 + 16.0 * U)

        L1 = np.abs(thu) + np.abs(thv)
        L2 = np.abs(thuu) + np.abs(thuv) + np.abs(thvv)
        L  = (L1 + L2) * (1.0 + 16.0 * U)
        D  = L + rho

        s0, c0, bad_r = f64_sincos_table(th0)
        bad = (D > 0.45) | (A > 0.45) | bad_r | (~np.isfinite(D))

        d2_uu = thu * thu; d2_uv = 2.0 * (thu * thv); d2_vv = thv * thv
        t2 = 2.0 * L1 * L2 + L2 * L2 + 16.0 * U * (L * L) + TINY

        hs = -0.5 * s0; hc = -0.5 * c0
        spu  = c0 * thu;  spv  = c0 * thv
        spuu = c0 * thuu + hs * d2_uu; spuv = c0 * thuv + hs * d2_uv; spvv = c0 * thvv + hs * d2_vv
        cpu  = -s0 * thu; cpv  = -s0 * thv
        cpuu = -s0 * thuu + hc * d2_uu; cpuv = -s0 * thuv + hc * d2_uv; cpvv = -s0 * thvv + hc * d2_vv

        lag3 = (L * L * L) / 6.0
        rem_sp = (0.5 * np.abs(s0) * t2 + lag3 + 24.0 * U * (1.0 + L + 0.5 * L * L)) * (1.0 + 16.0 * U) + TINY
        rem_cp = (0.5 * np.abs(c0) * t2 + lag3 + 24.0 * U * (1.0 + L + 0.5 * L * L)) * (1.0 + 16.0 * U) + TINY

        ksp0 = Kc * s0; kspu = Kc * spu; kspv = Kc * spv + hk * s0
        kspuu = Kc * spuu; kspuv = Kc * spuv + hk * spu; kspvv = Kc * spvv + hk * spv
        t_ksp = hk * (np.abs(spuu) + np.abs(spuv) + np.abs(spvv))

        kc = Kc * c0; kcpu = Kc * cpu; kcpv = Kc * cpv + hk * c0
        kcpuu = Kc * cpuu; kcpuv = Kc * cpuv + hk * cpu; kcpvv = Kc * cpvv + hk * cpv
        t_kcp = hk * (np.abs(cpuu) + np.abs(cpuv) + np.abs(cpvv))

        d_rem = (t_kcp + K_hi * rem_cp + np.abs(kcpuu) + np.abs(kcpuv) + np.abs(kcpvv) + 8.0 * U) * (1.0 + 16.0 * U)
        max_dc = (np.abs(kcpu) + np.abs(kcpv) + d_rem) * (1.0 + 16.0 * U)

        p0 += ksp0; pu += kspu; pv += kspv; puu += kspuu; puv += kspuv; pvv += kspvv
        th0 = th0 + p0
        kw = np.floor(th0 / TWOPI_H)
        th0 = (th0 - kw * TWOPI_H) - kw * TWOPI_L
        thu += pu; thv += pv; thuu += puu; thuv += puv; thvv += pvv
        dz = (t_ksp + K_hi * (rem_sp + 0.5 * rho * rho)
              + EPS * (np.abs(p0) + np.abs(th0) + np.abs(kw) + L + np.abs(pu) + np.abs(pv)
                       + np.abs(puu) + np.abs(puv) + np.abs(pvv) + 4.0)) * (1.0 + 32.0 * U) + TINY

        m0 = kc * xi0
        mu = kc * xiu + kcpu * xi0; mv = kc * xiv + kcpv * xi0
        muu = kc * xiuu + kcpu * xiu + kcpuu * xi0
        muv = kc * xiuv + kcpu * xiv + kcpv * xiu + kcpuv * xi0
        mvv = kc * xivv + kcpv * xiv + kcpvv * xi0
        kcp1 = np.abs(kcpu) + np.abs(kcpv); kcp2 = np.abs(kcpuu) + np.abs(kcpuv) + np.abs(kcpvv)
        xi1 = np.abs(xiu) + np.abs(xiv); xi2 = np.abs(xiuu) + np.abs(xiuv) + np.abs(xivv)
        t_m = kcp1 * xi2 + kcp2 * (xi1 + xi2)
        xi_abs = np.abs(xi0) + xi1 + xi2
        rho_xi = (q0_r0 * S0 + q1_r0 * S1) * (1.0 + 16.0 * U)
        dw = (t_m + (t_kcp + K_hi * rem_cp) * (xi_abs + rho_xi)
              + K_hi * (rho + 0.5 * rho * rho) * (xi_abs + rho_xi)
              + EPS * (xi_abs + np.abs(et0) + np.abs(etu) + np.abs(etv)
                       + np.abs(etuu) + np.abs(etuv) + np.abs(etvv) + 4.0)) * (1.0 + 32.0 * U) + TINY

        et0 += m0; etu += mu; etv += mv; etuu += muu; etuv += muv; etvv += mvv
        xi0 += et0; xiu += etu; xiv += etv; xiuu += etuu; xiuv += etuv; xivv += etvv

        m00 = (1.0 + kc) * q00 + q10; m10 = kc * q00 + q10
        m01 = (1.0 + kc) * q01 + q11; m11 = kc * q01 + q11
        n0 = np.sqrt(m00 * m00 + m10 * m10)
        nq00 = m00 / n0; nq10 = m10 / n0
        nq01 = -nq10;    nq11 = nq00
        bad = bad | (np.abs(nq00 * nq00 + nq10 * nq10 - 1.0) > 16.0 * U)
        r00 = nq00 * m00 + nq10 * m10; r01 = nq00 * m01 + nq10 * m11
        r10 = nq01 * m00 + nq11 * m10; r11 = nq01 * m01 + nq11 * m11
        qr_err = 32.0 * U * (np.abs(r00) + np.abs(r01) + np.abs(r11) + 1.0)
        e0 = nq00 + nq10; e1 = nq01 + nq11

        inv_r00 = 1.0 / r00
        bu = (au * r11 + kcpu * e1 * q00) * inv_r00
        bv = (av * r11 + kcpv * e1 * q00) * inv_r00
        B_ang = (np.abs(bu) + np.abs(bv)) * (1.0 + 8.0 * U)

        W00 = np.abs(r00) + np.abs(r01) * A + np.abs(r11) * A * B_ang + max_dc * (np.abs(e0) + np.abs(e1) * B_ang) * q0_r0 + qr_err
        W01 = np.abs(r01) + np.abs(r00) * A + np.abs(r11) * B_ang     + max_dc * (np.abs(e0) + np.abs(e1) * B_ang) * q1_r0 + qr_err
        W11 = np.abs(r11) + np.abs(r01) * B_ang + np.abs(r00) * A * B_ang + max_dc * (np.abs(e1) + np.abs(e0) * B_ang) * q1_r0 + qr_err

        de = B_ang * np.abs(e0) + 0.5 * B_ang * B_ang * np.abs(e1)
        dq = A * np.abs(q01) + 0.5 * A * A * np.abs(q00)
        W10 = (np.abs(r10) + qr_err + 32.0 * U * (np.abs(r00) * B_ang + np.abs(r11) * A + max_dc + 1.0)
               + np.abs(r00) * (B_ang ** 3 / 6.0 + 0.5 * B_ang * A * A)
               + np.abs(r11) * (A ** 3 / 6.0 + 0.5 * A * B_ang * B_ang)
               + np.abs(r01) * (B_ang * A)
               + d_rem * np.abs(e1 * q00)
               + max_dc * (np.abs(e1) * dq + de * np.abs(q00) + de * dq)) * (1.0 + 32.0 * U)

        pe0 = (np.abs(e0) + np.abs(e1) * B_ang) * (1.0 + 16.0 * U)
        pe1 = (np.abs(e1) + np.abs(e0) * B_ang) * (1.0 + 16.0 * U)
        pad = 1.0 + 128.0 * U
        R0, R1 = (W00 * R0 + W01 * R1 + pe0 * dz) * pad + TINY, (W10 * R0 + W11 * R1 + pe1 * dz) * pad + TINY
        S0, S1 = (W00 * S0 + W01 * S1 + pe0 * dw) * pad + TINY, (W10 * S0 + W11 * S1 + pe1 * dw) * pad + TINY
        q00, q01, q10, q11 = nq00, nq01, nq10, nq11
        au, av = bu, bv

        q0_r = np.abs(q00) + np.abs(q01) * np.minimum(1.0, B_ang)
        q1_r = np.abs(q01) + np.abs(q00) * np.minimum(1.0, B_ang)
        r_xi = (q0_r * S0 + q1_r * S1) * (1.0 + 16.0 * U)
        other = np.abs(xiv) + np.abs(xiuv) + np.abs(xivv)
        conc = xiuu < 0.0
        ust = np.where(conc, np.clip(-xiu / (2.0 * np.where(conc, xiuu, -1.0)), -1.0, 1.0), 0.0)
        qmax = np.where(conc, xi0 + xiu * ust + xiuu * ust * ust, xi0 + np.abs(xiu) + np.abs(xiuu))
        xi_hi = qmax + other + r_xi + 32.0 * U * (np.abs(xi0) + np.abs(xiu) + np.abs(xiuu) + other + r_xi)

        hit = (~bad) & np.isfinite(xi_hi) & (xi_hi <= 0.0)
        done = bad | hit
        if np.any(hit):
            killed[active[hit]] = True
        if np.any(done):
            keep = ~done
            if not np.any(keep):
                break
            active = active[keep]
            th0 = th0[keep]; thu = thu[keep]; thv = thv[keep]; thuu = thuu[keep]; thuv = thuv[keep]; thvv = thvv[keep]
            p0 = p0[keep]; pu = pu[keep]; pv = pv[keep]; puu = puu[keep]; puv = puv[keep]; pvv = pvv[keep]
            xi0 = xi0[keep]; xiu = xiu[keep]; xiv = xiv[keep]; xiuu = xiuu[keep]; xiuv = xiuv[keep]; xivv = xivv[keep]
            et0 = et0[keep]; etu = etu[keep]; etv = etv[keep]; etuu = etuu[keep]; etuv = etuv[keep]; etvv = etvv[keep]
            q00 = q00[keep]; q01 = q01[keep]; q10 = q10[keep]; q11 = q11[keep]
            au = au[keep]; av = av[keep]; R0 = R0[keep]; R1 = R1[keep]; S0 = S0[keep]; S1 = S1[keep]
            Kc = Kc[keep]; hk = hk[keep]; K_hi = K_hi[keep]

        wmag = np.maximum(np.maximum(np.abs(xi0) + np.abs(xiu) + np.abs(xiv),
                                     np.abs(et0) + np.abs(etu) + np.abs(etv)),
                          np.maximum(S0, S1))
        big = wmag > 1e8
        if np.any(big):
            sc = np.ldexp(1.0, -np.frexp(wmag[big])[1])
            xi0[big] *= sc; xiu[big] *= sc; xiv[big] *= sc; xiuu[big] *= sc; xiuv[big] *= sc; xivv[big] *= sc
            et0[big] *= sc; etu[big] *= sc; etv[big] *= sc; etuu[big] *= sc; etuv[big] *= sc; etvv[big] *= sc
            S0[big] = S0[big] * sc + TINY; S1[big] = S1[big] * sc + TINY
    return killed


# ---- Tier 3: Rigorous DD-center + binary64 deg-4 bivariate TM + deg-2 Jet-Rotated Lohner QR ----
def mul4_full_unrolled(A, B):
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = A
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = B
    res = np.array([
        a0*b0,
        a0*b1 + a1*b0,
        a0*b2 + a2*b0,
        a0*b3 + a1*b1 + a3*b0,
        a0*b4 + a1*b2 + a2*b1 + a4*b0,
        a0*b5 + a2*b2 + a5*b0,
        a0*b6 + a1*b3 + a3*b1 + a6*b0,
        a0*b7 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a7*b0,
        a0*b8 + a1*b5 + a2*b4 + a4*b2 + a5*b1 + a8*b0,
        a0*b9 + a2*b5 + a5*b2 + a9*b0,
        a0*b10 + a1*b6 + a3*b3 + a6*b1 + a10*b0,
        a0*b11 + a1*b7 + a2*b6 + a3*b4 + a4*b3 + a6*b2 + a7*b1 + a11*b0,
        a0*b12 + a1*b8 + a2*b7 + a3*b5 + a4*b4 + a5*b3 + a7*b2 + a8*b1 + a12*b0,
        a0*b13 + a1*b9 + a2*b8 + a4*b5 + a5*b4 + a8*b2 + a9*b1 + a13*b0,
        a0*b14 + a2*b9 + a5*b5 + a9*b2 + a14*b0,
    ])
    A0 = np.abs(a0); A1 = np.abs(a1) + np.abs(a2); A2 = np.abs(a3) + np.abs(a4) + np.abs(a5)
    A3 = np.abs(a6) + np.abs(a7) + np.abs(a8) + np.abs(a9)
    A4 = np.abs(a10) + np.abs(a11) + np.abs(a12) + np.abs(a13) + np.abs(a14)
    B0 = np.abs(b0); B1 = np.abs(b1) + np.abs(b2); B2 = np.abs(b3) + np.abs(b4) + np.abs(b5)
    B3 = np.abs(b6) + np.abs(b7) + np.abs(b8) + np.abs(b9)
    B4 = np.abs(b10) + np.abs(b11) + np.abs(b12) + np.abs(b13) + np.abs(b14)
    tail = (A1 * B4 + A2 * (B3 + B4) + A3 * (B2 + B3 + B4) + A4 * (B1 + B2 + B3 + B4)) * (1.0 + 32.0 * U) + TINY
    rnd = 16.0 * U * ((A0 + A1 + A2 + A3 + A4) * (B0 + B1 + B2 + B3 + B4)) + TINY
    return res, tail, rnd


def pmul_K4_unrolled(A, K_c, hK):
    res = K_c * A
    res[2] += hK * A[0]; res[4] += hK * A[1]; res[5] += hK * A[2]; res[7] += hK * A[3]; res[8] += hK * A[4]
    res[9] += hK * A[5]; res[11] += hK * A[6]; res[12] += hK * A[7]; res[13] += hK * A[8]; res[14] += hK * A[9]
    tail = hK * (np.abs(A[10]) + np.abs(A[11]) + np.abs(A[12]) + np.abs(A[13]) + np.abs(A[14])) * (1.0 + 16.0 * U) + TINY
    rnd = 8.0 * U * ((np.abs(K_c) + hK) * np.sum(np.abs(A), axis=0)) + TINY
    return res, tail, rnd


def dd_sincos_poly4(th_h, th_l, d):
    s0_h, s0_l, c0_h, c0_l, bad_r = dd_sincos_checked(th_h, th_l)
    _, d1, d2_, d3_, d4_, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14 = d
    L1 = np.abs(d1) + np.abs(d2_)
    L2 = np.abs(d3_) + np.abs(d4_) + np.abs(d5)
    L3 = np.abs(d6) + np.abs(d7) + np.abs(d8) + np.abs(d9)
    L4 = np.abs(d10) + np.abs(d11) + np.abs(d12) + np.abs(d13) + np.abs(d14)
    L = (L1 + L2 + L3 + L4) * (1.0 + 32.0 * U)

    q3 = d1*d1; q4 = 2.0*(d1*d2_); q5 = d2_*d2_
    q6 = 2.0*(d1*d3_); q7 = 2.0*(d1*d4_ + d2_*d3_); q8 = 2.0*(d1*d5 + d2_*d4_); q9 = 2.0*(d2_*d5)
    q10 = 2.0*(d1*d6) + d3_*d3_; q11 = 2.0*(d1*d7 + d2_*d6 + d3_*d4_)
    q12 = 2.0*(d1*d8 + d2_*d7 + d3_*d5) + d4_*d4_
    q13 = 2.0*(d1*d9 + d2_*d8 + d4_*d5); q14 = 2.0*(d2_*d9) + d5*d5
    t2 = (2.0*L1*L4 + 2.0*L2*(L3 + L4) + L3*L3 + 2.0*L3*L4 + L4*L4 + 16.0*U*(L*L)) * (1.0 + 32.0*U) + TINY

    c6 = q3*d1; c7 = q3*d2_ + q4*d1; c8 = q4*d2_ + q5*d1; c9 = q5*d2_
    c10 = q3*d3_ + q6*d1; c11 = q3*d4_ + q4*d3_ + q6*d2_ + q7*d1
    c12 = q3*d5 + q4*d4_ + q5*d3_ + q7*d2_ + q8*d1
    c13 = q4*d5 + q5*d4_ + q8*d2_ + q9*d1; c14 = q5*d5 + q9*d2_
    Q2 = np.abs(q3) + np.abs(q4) + np.abs(q5)
    Q3 = np.abs(q6) + np.abs(q7) + np.abs(q8) + np.abs(q9)
    Q4 = np.abs(q10) + np.abs(q11) + np.abs(q12) + np.abs(q13) + np.abs(q14)
    t3 = (Q2*(L3 + L4) + Q3*(L2 + L3 + L4) + Q4*L + t2*L + 16.0*U*((Q2 + Q3 + Q4)*L)) * (1.0 + 32.0*U) + TINY

    f10 = c6*d1; f11 = c6*d2_ + c7*d1; f12 = c7*d2_ + c8*d1; f13 = c8*d2_ + c9*d1; f14 = c9*d2_
    C3_ = np.abs(c6) + np.abs(c7) + np.abs(c8) + np.abs(c9)
    C4_ = np.abs(c10) + np.abs(c11) + np.abs(c12) + np.abs(c13) + np.abs(c14)
    t4 = (C3_*(L2 + L3 + L4) + C4_*L + t3*L + 16.0*U*((C3_ + C4_)*L)) * (1.0 + 32.0*U) + TINY

    s1 = s0_h; c1 = c0_h
    hs = -0.5*s1; hc = -0.5*c1; sc = -(1.0/6.0)*c1; ss = (1.0/6.0)*s1; qs = (1.0/24.0)*s1; qc = (1.0/24.0)*c1
    sp = np.array([
        np.zeros_like(s1),
        c1*d1, c1*d2_,
        c1*d3_ + hs*q3, c1*d4_ + hs*q4, c1*d5 + hs*q5,
        c1*d6 + hs*q6 + sc*c6, c1*d7 + hs*q7 + sc*c7, c1*d8 + hs*q8 + sc*c8, c1*d9 + hs*q9 + sc*c9,
        c1*d10 + hs*q10 + sc*c10 + qs*f10, c1*d11 + hs*q11 + sc*c11 + qs*f11, c1*d12 + hs*q12 + sc*c12 + qs*f12,
        c1*d13 + hs*q13 + sc*c13 + qs*f13, c1*d14 + hs*q14 + sc*c14 + qs*f14,
    ])
    cp = np.array([
        c1,
        -s1*d1, -s1*d2_,
        -s1*d3_ + hc*q3, -s1*d4_ + hc*q4, -s1*d5 + hc*q5,
        -s1*d6 + hc*q6 + ss*c6, -s1*d7 + hc*q7 + ss*c7, -s1*d8 + hc*q8 + ss*c8, -s1*d9 + hc*q9 + ss*c9,
        -s1*d10 + hc*q10 + ss*c10 + qc*f10, -s1*d11 + hc*q11 + ss*c11 + qc*f11, -s1*d12 + hc*q12 + ss*c12 + qc*f12,
        -s1*d13 + hc*q13 + ss*c13 + qc*f13, -s1*d14 + hc*q14 + ss*c14 + qc*f14,
    ])
    L2_ = L * L
    lag5 = (L2_ * L2_ * L) / 120.0
    pmag = L + 0.5*L2_ + (1.0/6.0)*L2_*L + (1.0/24.0)*L2_*L2_
    prnd = 32.0 * U * pmag
    rem_sp = (0.5*np.abs(s1)*t2 + (1.0/6.0)*np.abs(c1)*t3 + (1.0/24.0)*np.abs(s1)*t4 + lag5 + prnd + 4.0*DD_ERR) * (1.0 + 32.0*U) + TINY
    rem_cp = (0.5*np.abs(c1)*t2 + (1.0/6.0)*np.abs(s1)*t3 + (1.0/24.0)*np.abs(c1)*t4 + lag5 + prnd + 4.0*DD_ERR) * (1.0 + 32.0*U) + TINY
    return s0_h, s0_l, c0_h, c0_l, sp, cp, rem_sp, rem_cp, L, bad_r



_QUARTIC_MONOMIALS = (
    (0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3), (4, 0), (3, 1), (2, 2), (1, 3), (0, 4),
)

def update_quadrants(coverage, candidates, xi_h, xi_l, xi_p, radius):
    """Cover closed quadrants independently, with a separate crossing time allowed."""
    indices = np.flatnonzero(candidates)
    if len(indices) == 0:
        return
    p = xi_p[:, indices]
    center = xi_h[indices]
    tail = np.abs(xi_l[indices]) + radius[indices]
    allowance = 128.0 * U * (np.abs(center) + np.sum(np.abs(p[1:]), axis=0) + tail) + TINY
    linear, quadratic = p[1], p[3]
    concave = quadratic < 0
    for ui, usign in enumerate((-1, 1)):
        lo, hi = (-1, 0) if usign < 0 else (0, 1)
        vertex = np.clip(-linear / (2 * np.where(concave, quadratic, -1)), lo, hi)
        qm = np.where(concave, linear * vertex + quadratic * vertex * vertex,
                      np.maximum(0, linear * usign + quadratic))
        for vi, vsign in enumerate((-1, 1)):
            bit = 1 << (2 * ui + vi)
            other = np.sum([np.maximum(0, (usign**a) * (vsign**b) * p[i])
                            for i, (a, b) in enumerate(_QUARTIC_MONOMIALS)
                            if i not in (0, 1, 3)], axis=0)
            bound = center + qm + other + tail + allowance
            hit = np.isfinite(bound) & (bound <= 0)
            coverage[indices[hit]] |= bit

def certify_tier3(ulo, uhi, Klo, Khi, max_steps=38000, chunk=2048, quadrants=True):
    B = len(ulo)
    if B == 0:
        return np.zeros(0, dtype=bool)
    if B > chunk:
        out = np.zeros(B, dtype=bool)
        for s in range(0, B, chunk):
            e = min(B, s + chunk)
            out[s:e] = certify_tier3(ulo[s:e], uhi[s:e], Klo[s:e], Khi[s:e], max_steps=max_steps, chunk=chunk, quadrants=quadrants)
        return out

    uc = 0.5 * (ulo + uhi)
    hu = up(np.maximum(uc - ulo, uhi - uc))
    Kc_arr = 0.5 * (Klo + Khi)
    hK_arr = up(np.maximum(Kc_arr - Klo, Khi - Kc_arr))
    K_hi_arr = (Kc_arr + hK_arr) * (1.0 + 4.0 * U)

    killed = np.zeros(B, dtype=bool)
    active = np.arange(B, dtype=np.int32)
    coverage = np.zeros(B, dtype=np.uint8)

    th_h = np.full(B, PI_H); th_l = np.full(B, PI_L)
    p_h  = uc.copy();        p_l  = np.zeros(B)
    xi_h = np.ones(B);       xi_l = np.zeros(B)
    et_h = 0.5 * Kc_arr;     et_l = np.zeros(B)

    th_p = np.zeros((15, B), dtype=np.float64)
    p_p  = np.zeros((15, B), dtype=np.float64)
    p_p[1] = hu; p_p[2] = SLOPE * hK_arr

    xi_p = np.zeros((15, B), dtype=np.float64); xi_p[0] = 1.0
    et_p = np.zeros((15, B), dtype=np.float64); et_p[0] = 0.5 * Kc_arr; et_p[2] = 0.5 * hK_arr

    q00 = np.ones(B);  q01 = np.zeros(B)
    q10 = np.zeros(B); q11 = np.ones(B)
    au = np.zeros(B); av = np.zeros(B)
    auu = np.zeros(B); auv = np.zeros(B); avv = np.zeros(B)
    R0 = np.full(B, DD_ERR)
    R1 = 4.0 * U * np.abs(p_p[2]) + DD_ERR
    S0 = np.zeros(B); S1 = np.full(B, DD_ERR)

    for _ in range(1, max_steps + 1):
        if len(active) == 0:
            break
        A_ang = np.abs(au) + np.abs(av) + np.abs(auu) + np.abs(auv) + np.abs(avv)
        q0_r0 = np.abs(q00) + np.abs(q01) * np.minimum(1.0, A_ang)
        q1_r0 = np.abs(q01) + np.abs(q00) * np.minimum(1.0, A_ang)
        rho = (q0_r0 * R0 + q1_r0 * R1) * (1.0 + 16.0 * U)

        s0_h, s0_l, c0_h, c0_l, sp, cp, rem_sp, rem_cp, L, bad_r = dd_sincos_poly4(th_h, th_l, th_p)
        D = L + rho
        bad = ((D > 0.4) | (A_ang > 0.4) | bad_r | (~np.isfinite(D)) | (~np.isfinite(p_h)) | (np.abs(p_h) > 16))

        ksp, t_ksp, rnd_ksp = pmul_K4_unrolled(sp, Kc_arr, hK_arr)
        ksp[2] += hK_arr * s0_h
        rnd_ksp += 4.0 * U * hK_arr

        ks0_h, ks0_l = dd_mul_f(s0_h, s0_l, Kc_arr)
        p_h, p_l = dd_add(p_h, p_l, ks0_h, ks0_l)
        th_h, th_l = dd_add(th_h, th_l, p_h, p_l)
        th_h, th_l = dd_mod_2pi_fast(th_h, th_l)

        p_p[1:] += ksp[1:]
        th_p[1:] += p_p[1:]
        state_poly_rnd = 8.0 * U * (np.sum(np.abs(p_p[1:]), axis=0) + np.sum(np.abs(th_p[1:]), axis=0))
        dz = (t_ksp + rnd_ksp + K_hi_arr * (rem_sp + 0.5 * rho * rho) + state_poly_rnd + 16.0 * DD_ERR) * (1.0 + 32.0 * U) + TINY

        kc0_h, kc0_l = dd_mul_f(c0_h, c0_l, Kc_arr)
        kcp, t_kcp, rnd_kcp = pmul_K4_unrolled(cp, Kc_arr, hK_arr)
        cu, cv = kcp[1], kcp[2]
        cuu, cuv, cvv = kcp[3], kcp[4], kcp[5]
        d_rem = (t_kcp + rnd_kcp + K_hi_arr * rem_cp + np.sum(np.abs(kcp[6:]), axis=0) + Kc_arr * U) * (1.0 + 32.0 * U)
        max_dc = (np.abs(cu) + np.abs(cv) + np.abs(cuu) + np.abs(cuv) + np.abs(cvv) + d_rem) * (1.0 + 16.0 * U)

        rho_xi = (q0_r0 * S0 + q1_r0 * S1) * (1.0 + 16.0 * U)
        xi_p[0] = xi_h; et_p[0] = et_h
        kcpxi, t_kcpxi, rnd_kcpxi = mul4_full_unrolled(kcp, xi_p)
        xi_abs = np.sum(np.abs(xi_p), axis=0) * (1.0 + 32.0 * U)

        kxi_h, kxi_l = dd_mul(kc0_h, kc0_l, xi_h, xi_l)
        et_h, et_l = dd_add(et_h, et_l, kxi_h, kxi_l)
        xi_h, xi_l = dd_add(xi_h, xi_l, et_h, et_l)

        et_p[1:] += kcpxi[1:]
        xi_p[1:] += et_p[1:]
        xi_p[0] = xi_h; et_p[0] = et_h
        tang_poly_rnd = 8.0 * U * (np.sum(np.abs(et_p[1:]), axis=0) + np.sum(np.abs(xi_p[1:]), axis=0))
        xi_l_err = 4.0 * U * np.abs(xi_h) * np.sum(np.abs(kcp[1:]), axis=0)
        dw = (t_kcpxi + rnd_kcpxi + xi_l_err + (t_kcp + rnd_kcp + K_hi_arr * rem_cp) * (xi_abs + rho_xi)
              + K_hi_arr * (rho + 0.5 * rho * rho) * (xi_abs + rho_xi)
              + tang_poly_rnd + 16.0 * DD_ERR * (np.abs(xi_h) + np.abs(et_h) + 1.0)) * (1.0 + 32.0 * U) + TINY

        kc = kc0_h
        m00 = (1.0 + kc) * q00 + q10; m10 = kc * q00 + q10
        m01 = (1.0 + kc) * q01 + q11; m11 = kc * q01 + q11
        n0 = np.sqrt(m00 * m00 + m10 * m10)
        nq00 = m00 / n0; nq10 = m10 / n0
        nq01 = -nq10;    nq11 = nq00
        bad = bad | (np.abs(nq00 * nq00 + nq10 * nq10 - 1.0) > 16.0 * U)
        r00 = nq00 * m00 + nq10 * m10; r01 = nq00 * m01 + nq10 * m11
        r10 = nq01 * m00 + nq11 * m10; r11 = nq01 * m01 + nq11 * m11
        qr_err = 32.0 * U * (np.abs(r00) + np.abs(r01) + np.abs(r11) + 1.0)
        e0 = nq00 + nq10; e1 = nq01 + nq11

        inv_r00 = 1.0 / r00
        bu = (au * r11 + cu * e1 * q00) * inv_r00
        bv = (av * r11 + cv * e1 * q00) * inv_r00
        buu = (auu * r11 - bu * au * r01 + cuu * e1 * q00 + cu * (e1 * au * q01 - bu * e0 * q00)) * inv_r00
        buv = (auv * r11 - (bu * av + bv * au) * r01 + cuv * e1 * q00
               + cu * (e1 * av * q01 - bv * e0 * q00) + cv * (e1 * au * q01 - bu * e0 * q00)) * inv_r00
        bvv = (avv * r11 - bv * av * r01 + cvv * e1 * q00 + cv * (e1 * av * q01 - bv * e0 * q00)) * inv_r00

        B_ang = (np.abs(bu) + np.abs(bv) + np.abs(buu) + np.abs(buv) + np.abs(bvv)) * (1.0 + 16.0 * U)

        W00 = np.abs(r00) + np.abs(r01) * A_ang + np.abs(r11) * A_ang * B_ang + max_dc * (np.abs(e0) + np.abs(e1) * B_ang) * q0_r0 + qr_err
        W01 = np.abs(r01) + np.abs(r00) * A_ang + np.abs(r11) * B_ang         + max_dc * (np.abs(e0) + np.abs(e1) * B_ang) * q1_r0 + qr_err
        W11 = np.abs(r11) + np.abs(r01) * B_ang + np.abs(r00) * A_ang * B_ang + max_dc * (np.abs(e1) + np.abs(e0) * B_ang) * q1_r0 + qr_err

        A1 = np.abs(au) + np.abs(av); A2 = np.abs(auu) + np.abs(auv) + np.abs(avv)
        B1 = np.abs(bu) + np.abs(bv); B2 = np.abs(buu) + np.abs(buv) + np.abs(bvv)
        t_bp = B1 * A2 + B2 * A1 + B2 * A2
        A36 = (A_ang * A_ang * A_ang) / 6.0; B36 = (B_ang * B_ang * B_ang) / 6.0
        e_rem = B2 * np.abs(e0) + B36 * np.abs(e0) + 0.5 * B_ang * B_ang * np.abs(e1)
        q_rem = A2 * np.abs(q01) + A36 * np.abs(q01) + 0.5 * A_ang * A_ang * np.abs(q00)
        E1 = np.abs(e1) + B1 * np.abs(e0)
        Q1 = np.abs(q00) + A1 * np.abs(q01)
        C1 = np.abs(cu) + np.abs(cv); C2 = np.abs(cuu) + np.abs(cuv) + np.abs(cvv); C12 = C1 + C2
        E_tail = C2 * (np.abs(e1) * A1 * np.abs(q01) + B1 * np.abs(e0 * q00)) + C12 * B1 * A1 * np.abs(e0 * q01) \
                 + d_rem * (E1 + e_rem) * (Q1 + q_rem) \
                 + C12 * (e_rem * (Q1 + q_rem) + E1 * q_rem)

        cancel_rnd = 32.0 * U * (np.abs(r00) * B_ang + np.abs(r11) * A_ang + np.abs(r01) * A1 * B1 + C12 * E1 * Q1 + 1.0)
        W10 = (np.abs(r10) + qr_err + cancel_rnd
               + np.abs(r00) * (0.5 * B_ang * A_ang * A_ang + B36)
               + np.abs(r11) * (0.5 * A_ang * B_ang * B_ang + A36)
               + np.abs(r01) * (t_bp + B_ang * A36 + A_ang * B36 + A36 * B36)
               + E_tail) * (1.0 + 32.0 * U)

        pe0 = (np.abs(e0) + np.abs(e1) * B_ang) * (1.0 + 16.0 * U)
        pe1 = (np.abs(e1) + np.abs(e0) * B_ang) * (1.0 + 16.0 * U)
        pad = 1.0 + 128.0 * U
        R0, R1 = (W00 * R0 + W01 * R1 + pe0 * dz) * pad + TINY, (W10 * R0 + W11 * R1 + pe1 * dz) * pad + TINY
        S0, S1 = (W00 * S0 + W01 * S1 + pe0 * dw) * pad + TINY, (W10 * S0 + W11 * S1 + pe1 * dw) * pad + TINY
        q00, q01, q10, q11 = nq00, nq01, nq10, nq11
        au, av, auu, auv, avv = bu, bv, buu, buv, bvv

        q0_r = np.abs(q00) + np.abs(q01) * np.minimum(1.0, B_ang)
        q1_r = np.abs(q01) + np.abs(q00) * np.minimum(1.0, B_ang)
        r_xi = (q0_r * S0 + q1_r * S1) * (1.0 + 16.0 * U)
        other = (np.abs(xi_p[2]) + np.abs(xi_p[4]) + np.abs(xi_p[5])
                 + np.sum(np.abs(xi_p[6:]), axis=0)) * (1.0 + 32.0 * U)
        xi_u = xi_p[1]; xi_uu = xi_p[3]
        conc = xi_uu < 0.0
        u_star = np.where(conc, np.clip(-xi_u / (2.0 * np.where(conc, xi_uu, -1.0)), -1.0, 1.0), 0.0)
        qmax = np.where(conc,
                        xi_h + xi_u * u_star + xi_uu * u_star * u_star + 16.0 * U * (np.abs(xi_h) + np.abs(xi_u) + np.abs(xi_uu)),
                        xi_h + np.abs(xi_u) + np.abs(xi_uu) + 16.0 * U * (np.abs(xi_h) + np.abs(xi_u) + np.abs(xi_uu)))
        xi_hi = qmax + np.abs(xi_l) + other + r_xi + 16.0 * U * (np.abs(qmax) + other + r_xi)

        hit = (~bad) & np.isfinite(xi_hi) & (xi_hi <= 0.0)
        if quadrants:
            prospective = (~bad) & (~hit) & (xi_h <= 0)
            update_quadrants(coverage, prospective, xi_h, xi_l, xi_p, r_xi)
            hit |= (~bad) & (coverage == 15)
        done = bad | hit
        if np.any(hit):
            killed[active[hit]] = True

        if np.any(done):
            keep = ~done
            if not np.any(keep):
                break
            active = active[keep]
            coverage = coverage[keep]
            th_h = th_h[keep]; th_l = th_l[keep]; p_h = p_h[keep]; p_l = p_l[keep]
            xi_h = xi_h[keep]; xi_l = xi_l[keep]; et_h = et_h[keep]; et_l = et_l[keep]
            th_p = th_p[:, keep]; p_p = p_p[:, keep]; xi_p = xi_p[:, keep]; et_p = et_p[:, keep]
            q00 = q00[keep]; q01 = q01[keep]; q10 = q10[keep]; q11 = q11[keep]
            au = au[keep]; av = av[keep]; auu = auu[keep]; auv = auv[keep]; avv = avv[keep]
            R0 = R0[keep]; R1 = R1[keep]; S0 = S0[keep]; S1 = S1[keep]
            Kc_arr = Kc_arr[keep]; hK_arr = hK_arr[keep]; K_hi_arr = K_hi_arr[keep]

        wmag = np.maximum(np.maximum(np.max(np.abs(xi_p), axis=0), np.max(np.abs(et_p), axis=0)), np.maximum(S0, S1))
        big = wmag > 1e8
        if np.any(big):
            sc = np.ldexp(1.0, -np.frexp(wmag[big])[1])
            xi_h[big] *= sc; xi_l[big] *= sc; et_h[big] *= sc; et_l[big] *= sc
            xi_p[:, big] *= sc; et_p[:, big] *= sc
            S0[big] = S0[big] * sc + TINY; S1[big] = S1[big] * sc + TINY

    return killed


from fractions import Fraction as Q
EXTENSION_DATA = [['267087761135/274877906944', '32603499/33554432', 3242, 'c-n<iv5MR<5H+rZJ|UGb92kGekv<Ocv80k08$zmFagbo9TDCk`EgJ|Z0fDU_NR@m>j-*eK54a{(-jfni#*4KxqnY=fX5^~+-(!@LY&0Tmt5PjmBrM^8wL1i@<rqw>It2&ugx9F9Z6xLBF$njRmV~7ZX2mZ<V4q$a7Ohf)V21?+ECZC#x}NRe(`=uhq9#a&x@UCoJ`@VQE(B7EY{5v<-bWwZ=3~S<_<q<N^JD6Lydp`*x~D#k9#GSCiOIf0YVZ4bvU4s!C1(NR6MWW!aRiKyBxkalY&sDhd*gPABPyx3Xd^<VbU+`FV86Tb-R|w__S^Gxdw#Khv%7nE_;K^~(QdEo{<GVCaql1P{^!lh*XK_z{(1)4KKa7q{CK8>f5HY*!L{=RF-sd~9H$98nSZw4O+__y&1}RJi8T~`J;Cg-^+2CIg1M<S`NGq~<|${_a=b~i(Yjf?YnG#@sN#7?HsFJpJUWh5FpC;9sU;x2bQ;6Yqvn-?lV>SisnF8kU-G^xBQ78uu7-^}_R*|@$*zC#mjDYF1TL>*06hePPK;5aj{sa$my?&YgoebLg}S1Usyc*5a3ay<r%nUKW(`mPDgw5F*SdnX`p<{(8~H&tr2'], ['133543829231/137438953472', '267087761135/274877906944', 3254, 'c-n<i!HU#C5Dhss{Ry6$fDrN}i+3ZPW%1Nm5|BN)hXp0nX_%uhHH@cLXh`}8Jn3h+=-p57;>q_qibrQir>eT@z1LNps`}s086(ALMB3KmTC7N1;sI-Sh}Oz6y4G|C4&oV)GhN$AF41EY?ini?OB>yae}TY0y*4h^<OabG3kX;SD4}&V`$6;UpP-^9NP&9C=%5;R3cD@@GMQ}ANw%s<Q`j^mtb_K$7MP!MujwgCI@UeYJSw23>5{U4kJMiKdGd29Kjq*7q8UDG!8ig&6UmtzCZA7)$KJSI(uhi`-L(;+PzIn6Nbujo`Qhg6>Hgb`e1Cp<`{w51@$tv?*Pnj7^S7VFEB^)0oxfJRU!OmP^y@j4Yu24A=y;}zf7%AJ!S(Y6F;5%E9H$98MZ)YgOuKMMo7syg5o_2b_5}08)&qS~1WR9i)}5z^&4bRN<%F|kuWhq-S1d<cQN<&V?7;_dWqO>fU>r5ZQcFbo-fYajOq;g`P8p|kdxez-Zz=m`pYjgE`C8bxW*^-u81DKPe~GYgN8s{CM$khb=)^fA_6WembR~JoOKeDNS!gQ?sj5S41Sb+pe(H2k?A8bcpdw%!d9y2MtN(lpzX5mTHyQ'], ['66771914195/68719476736', '133543829231/137438953472', 3254, 'c-n<i!HU#C5Dhss{Ry6$fDrN}i+3ZPW%1Nm5|BN)hXp0nX_%uhHH@cLXh`}8Jn3h+=-p57;>q_qibrQir>eT@z1LNps`}s086(ALMB3KmTC7N1;sI-Sh}Oz6y4G|C4&oV)GhN$AF41EY?ini?OB>yae}TY0y*4h^<OabG3kX;SD4}&V`$6;UpP-^9NP&9C=%5;R3cD@@GMQ}ANw%s<Q`j^mtb_K$7MP!MujwgCI@UeYJSw23>5{U4kJMiKdGd29Kjq*7q8UDG!8ig&6UmtzCZA7)$KJSI(uhi`-L(;+PzIn6Nbujo`Qhg6>Hgb`e1Cp<`{w51@$tv?*Pnj7^S7VFEB^)0oxfJRU!OmP^y@j4Yu24A=y;}zf7%AJ!S(Y6F;5%E9H$98MZ)YgOuKMMo7syg5o_2b_5}08)&qS~1WR9i)}5z^&4bRN<%F|kuWhq-S1d<cQN<&V?7;_dWqO>fU>r5ZQcFbo-fYajOq;g`P8p|kdxez-Zz=m`pYjgE`C8bxW*^-u81DKPe~GYgN8s{CM$khb=)^fA_6WembR~JoOKeDNS!gQ?sj5S41Sb+pe(H2k?A8bcpdw%!d9y2MtN(lpzX5mTHyQ'], ['133543825985/137438953472', '66771914195/68719476736', 3254, 'c-n<i!HU#C5Dhss{Ry6$fDrN}i+3ZPW%1Nm5|BN)hXp0nX_%uhHH@cLXh`}8Jn3h+=-p57;>q_qibrQir>eT@z1LNps`}s086(ALMB3KmTC7N1;sI-Sh}Oz6y4G|C4&oV)GhN$AF41EY?ini?OB>yae}TY0y*4h^<OabG3kX;SD4}&V`$6;UpP-^9NP&9C=%5;R3cD@@GMQ}ANw%s<Q`j^mtb_K$7MP!MujwgCI@UeYJSw23>5{U4kJMiKdGd29Kjq*7q8UDG!8ig&6UmtzCZA7)$KJSI(uhi`-L(;+PzIn6Nbujo`Qhg6>Hgb`e1Cp<`{w51@$tv?*Pnj7^S7VFEB^)0oxfJRU!OmP^y@j4Yu24A=y;}zf7%AJ!S(Y6F;5%E9H$98MZ)YgOuKMMo7syg5o_2b_5}08)&qS~1WR9i)}5z^&4bRN<%F|kuWhq-S1d<cQN<&V?7;_dWqO>fU>r5ZQcFbo-fYajOq;g`P8p|kdxez-Zz=m`pYjgE`C8bxW*^-u81DKPe~GYgN8s{CM$khb=)^fA_6WembR~JoOKeDNS!gQ?sj5S41Sb+pe(H2k?A8bcpdw%!d9y2MtN(lpzX5mTHyQ'], ['267087633415/274877906944', '133543825985/137438953472', 3254, 'c-n<i!HU#C5Dhss{Ry6$fDrN}i+3ZPW%1Nm5|BN)hXp0nX_%uhHH@cLXh`}8Jn3h+=-p57;>q_qibrQir>eT@z1LNps`}s086(ALMB3KmTC7N1;sI-Sh}Oz6y4G|C4&oV)GhN$AF41EY?ini?OB>yae}TY0y*4h^<OabG3kX;SD4}&V`$6;UpP-^9NP&9C=%5;R3cD@@GMQ}ANw%s<Q`j^mtb_K$7MP!MujwgCI@UeYJSw23>5{U4kJMiKdGd29Kjq*7q8UDG!8ig&6UmtzCZA7)$KJSI(uhi`-L(;+PzIn6Nbujo`Qhg6>Hgb`e1Cp<`{w51@$tv?*Pnj7^S7VFEB^)0oxfJRU!OmP^y@j4Yu24A=y;}zf7%AJ!S(Y6F;5%E9H$98MZ)YgOuKMMo7syg5o_2b_5}08)&qS~1WR9i)}5z^&4bRN<%F|kuWhq-S1d<cQN<&V?7;_dWqO>fU>r5ZQcFbo-fYajOq;g`P8p|kdxez-Zz=m`pYjgE`C8bxW*^-u81DKPe~GYgN8s{CM$khb=)^fA_6WembR~JoOKeDNS!gQ?sj5S41Sb+pe(H2k?A8bcpdw%!d9y2MtN(lpzX5mTHyQ']]

from fractions import Fraction as F
from math import factorial

def atan_interval(x):
    lower = sum((-1)**n * x**(2*n+1) / (2*n+1) for n in range(12))
    return lower, lower + x**25 / 25


def exp_upper(x):
    """Upper bound e**x for 0 < x < 1 from a geometric series tail."""
    assert 0 < x < 1
    return sum(x**j / factorial(j) for j in range(21)) + (
        x**21 / factorial(21) / (1 - x / 22)
    )


def lower_endpoint():
    k0 = F("0.9716")
    k1 = k0 + F(471, 10**48)
    rho = F("0.0000003748290")
    rho_hat = F("0.000004872777")
    widening = F("0.0000000000011")
    grid = 2**23

    a5_lower, a5_upper = atan_interval(F(1, 5))
    a239_lower, a239_upper = atan_interval(F(1, 239))
    pi_upper = F("3.141593")
    assert 3 < 16*a5_lower - 4*a239_upper
    assert 16*a5_upper - 4*a239_lower < pi_upper

    # Equation (104)'s interpolation constant C_N is a sum of positive
    # terms, including coth(b)*exp(-b*N) and
    # coth(a)*exp(-b*N)*(1-exp(-a*N))/(1-exp(-(a+b)*N)).
    # Here a=pi*(rho_hat+rho), b=pi*(rho_hat-rho).
    a_upper = pi_upper * (rho_hat + rho + widening)
    b_upper = pi_upper * (rho_hat - rho + widening)
    aN_lower = 3 * (rho_hat + rho - widening) * grid
    q = F(1, 10**10)
    assert aN_lower**7 / factorial(7) > 1/q
    cn_lower = (1/b_upper + (1-q)/a_upper) / (
        exp_upper(b_upper*grid/128)**128
    )

    t = k1 / k0
    error_factor = 1 + (t - 1) / cn_lower
    ratio = F("0.0823") * t**5 * error_factor
    assert ratio < 1
    return k1


def verified_leaves(tags, intervals, exact_shift):
    stream = iter(tags)
    output = ([], [])
    for ka, kb, shift in intervals:
        assert ka < kb
        assert Q(float(ka)) == ka and Q(float(kb)) == kb
        half = (kb - ka) / 2
        u_edges = [Q(i - 4, 64) + shift for i in range(N_U_ROOTS + 1)]
        assert u_edges[0] <= -SLOPE_FRAC * half
        assert u_edges[-1] >= PI_HI_FRAC + SLOPE_FRAC * half
        assert all(Q(float(edge)) == edge for edge in u_edges)
        for j in range(N_U_ROOTS):
            root = float(u_edges[j]), float(u_edges[j + 1]), float(ka), float(kb)
            stack = [root]
            while stack:
                a, b, k0, k1 = stack.pop()
                tag = next(stream)
                assert a < b and k0 < k1
                if tag == 0 or tag == 1:
                    assert Q(0.5 * (k0 + k1)) == (Q(k0) + Q(k1)) / 2
                    output[tag].append((a, b, k0, k1))
                elif tag == 2:
                    m = 0.5 * (a + b)
                    assert a < m < b
                    stack.extend(((m, b, k0, k1), (a, m, k0, k1)))
                elif tag == 3:
                    km = 0.5 * (k0 + k1)
                    assert k0 < km < k1
                    if exact_shift:
                        assert Q(km) == (Q(k0) + Q(k1)) / 2
                        low = float(dn(0.5 * SLOPE * (km - k0)))
                        high = float(up(0.5 * SLOPE * (km - k0)))
                    else:
                        low = float(dn(0.5 * SLOPE * float(dn(min(km - k0, k1 - km)))))
                        high = float(up(0.5 * SLOPE * float(up(max(km - k0, k1 - km)))))
                    al, bl = float(dn(a - high)), float(up(b - low))
                    ar, br = float(dn(a + low)), float(up(b + high))
                    shift0 = SLOPE_FRAC * (Q(km) - Q(k0)) / 2
                    shift1 = SLOPE_FRAC * (Q(k1) - Q(km)) / 2
                    assert Q(al) <= Q(a) - shift1 <= Q(b) - shift1 <= Q(bl)
                    assert Q(ar) <= Q(a) + shift0 <= Q(b) + shift0 <= Q(br)
                    stack.extend(((ar, br, km, k1), (al, bl, k0, km)))
                else:
                    raise AssertionError("invalid partition tag")
    assert next(stream, None) is None
    return output


def read_tag_bytes(data, count):
    raw = zlib.decompress(base64.b85decode(data.encode("ascii")))
    assert len(raw) == (count + 3) // 4
    return [((raw[i // 4] >> (2 * (i % 4))) & 3) for i in range(count)]


def full_replay(skip_baseline=False, chunk=20000, just_cover=False):
    template_center = Q(K_NUMS[0] + K_NUMS[1], 2 * DENOM)
    extension_edges = []
    for left, right, count, data in EXTENSION_DATA:
        ka, kb = Q(left), Q(right)
        if extension_edges:
            assert kb == extension_edges[-1]
        else:
            assert kb == K_START_EXACT
        extension_edges.append(ka)
    assert extension_edges
    target = extension_edges[-1]

    all_t2, baseline_t3, extension_t3 = [], [], []
    if not skip_baseline:
        baseline = [Q(m, DENOM) for m in K_NUMS]
        assert baseline[0] == K_START_EXACT and baseline[-1] == K_END_EXACT
        b2, b3 = verified_leaves(read_tag_bytes(TREE_B85, N_NODES),
                                 [(ka, kb, Q(0)) for ka, kb in zip(baseline, baseline[1:])], False)
        all_t2.extend(b2)
        baseline_t3.extend(b3)
        print(f"Baseline cover: {len(b2)} Tier 2 and {len(b3)} Tier 3", flush=True)

    for left, right, count, data in EXTENSION_DATA:
        ka, kb = Q(left), Q(right)
        shift = SLOPE_FRAC * ((ka + kb) / 2 - template_center)
        b2, b3 = verified_leaves(read_tag_bytes(data, count), [(ka, kb, shift)], True)
        all_t2.extend(b2)
        extension_t3.extend(b3)
        print(f"Extension slab [{ka},{kb}]: {len(b2)} Tier 2 and {len(b3)} Tier 3", flush=True)

    if just_cover:
        return
    first = np.array(all_t2, dtype=np.float64)
    hit = certify_tier2(*first.T, max_steps=2600, chunk=8192)
    assert np.all(hit), f"Tier 2 rejected {np.count_nonzero(~hit)} of {len(hit)}"
    print(f"Verified {len(first)} Tier 2 leaves", flush=True)
    sort_key = lambda box: (-(box[1] - box[0]), -box[2])
    baseline_t3.sort(key=sort_key)
    extension_t3.sort(key=sort_key)
    second = np.array(baseline_t3, dtype=np.float64).reshape(-1, 4)
    hit = certify_tier3(*second.T, max_steps=38000, chunk=2048, quadrants=False)
    deferred = second[~hit]
    print(f"Basic sign checked {np.count_nonzero(hit)} inherited Tier 3 leaves, "
          f"deferred {len(deferred)}", flush=True)
    third = np.concatenate((np.array(extension_t3, dtype=np.float64).reshape(-1, 4), deferred))
    hit = certify_tier3(*third.T, max_steps=68000, chunk=2048, quadrants=True)
    assert np.all(hit), f"Quadrant Tier 3 rejected {np.count_nonzero(~hit)} of {len(hit)}"
    print(f"Verified {len(third)} extension and deferred inherited Tier 3 leaves", flush=True)
    if not skip_baseline:
        print(json.dumps({"interval": [str(lower_endpoint()), str(target)]}))


if __name__ == "__main__":
    full_replay()
