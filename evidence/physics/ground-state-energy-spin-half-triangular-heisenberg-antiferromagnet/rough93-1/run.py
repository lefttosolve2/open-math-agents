"""
Certified upper and lower bounds for the spin-1/2 triangular-lattice
Heisenberg antiferromagnet ground-state energy per site.

Author: Hrishikesh Huilgolkar
"""
import base64
import json
import lzma
import math
from decimal import Decimal, ROUND_CEILING, getcontext
from fractions import Fraction
import os

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'

import numpy as np

getcontext().prec = 50

DEC_0 = Decimal(0)
DEC_1 = Decimal(1)
DEC_2 = Decimal(2)
DEC_3 = Decimal(3)
DEC_4 = Decimal(4)
DEC_U = DEC_2 ** (-53)
DEC_ETA = DEC_2 ** (-1000)
DEC_SQRT2_CEIL = DEC_2.sqrt().quantize(Decimal("1e-40"), rounding=ROUND_CEILING)

W_STRIP = 8
CHI_BOND = 256
N_PV_ITERS = 4
H_FX = -0.42
J_EDGE = 0.92
L_STRIP = 2640
K_LEFT = 26
K_RIGHT = 26
J_LEFT = 0
J_RIGHT = 0
P18_NUM = [36226, 29927, -1554, 86178, -35729, -30839, -36704, -36854, 601, 56087, 35789, 37062, -65722, -68837, 1501, -30414, 65330, 69437]
P18_DEN = 1000000

B85_SEED = (
    b"{Wp48S^xk9=GL@E0stWa761SMbT8$j>Vfd@|6Krl0Gs(-j2Ip>uKMMvab>;c-MU;tajP<wAX08ZTU~+Apk*-1rj1xMtdh$b5W1&V"
    b"-?D;9$Z2!70Jhp)HdV4uT^k5Vs9RK~*jOSvenR2v91LpQzj$l8Vwnp~`&EuIwWLS6v4hDFnO|5rPaDPxh8ZFr=vHEC`?f}pj&(w`"
    b"cjsHYw{ng!FDg2PG{2!^+<S(_vA|v+r8U!?;834<@&w}l8n&WC#!<QqM-QPqQq6GP*hEBRI=yOiAj`CoaLcjERo7G{_gYy<HU6oY"
    b"7SsjypGG3L%U|xv7sDd_hDY-^c@5e+dupK0@H^pcM2Zo>Q8QNm={FJncq;iQTU9ETSzQUG9^pR(m(O@fwNoz3E2Pj}AHICg0j^;<"
    b"$eO~Dqpbb&#vZ=z(khvW9kJ=PKiI*YNj{;57-`G!Dg(5^ledBb1UQmZEXGIi5)!7%0QhH};>ulw)YW&p;Ht$MMsBdIFogn^3Dg!U"
    b"a|3OkfU#woGd@k8RTfq$Ew0j(;+v!jqjKQ_$I5BxPo)>^XtW#qP#gmr|L}SwbV9III(<l)-*7|@B;fk^*Q86&7tVrZLYw`PK8_(p"
    b"l$)h$w9$(Qcho2Nd6Ka5z6B5BgM)>i@9hh!&+qGyVC8jXs}HH!4ry8$va(%zZ&N%${KN@Y(kfN%)#Es*9Lz|fUA{W2DPOfrttVNO"
    b"p>zPZ)b4NNESCpe-Wn-xDKbbsafph`g`#fHz%-%dqkZ-OSdasG!vM(uNh_EXjzHq6HoMsAgJBRr64*OQlwCWkf*UTk-ZZA}Xscc4"
    b"o<Hf?5WkicOa`wq5p$?lS^;W`p7Za1r;MTyF8wGgKsx08@;JO|SENHLjF`WCCtGs+lIm$g2r$wPOZyi6%DuD*t=Y_-ab<^s_!><S"
    b"C3ECo|INw}gGhsm@SUl>4p=AN)pMA$KYj}bc^6PU=u$hoU24H{$%EMYA#`jX)-*06UmmZdXT6$V6r|{-_C?||5DanltMri!_4{p*"
    b"ECq=%?5`IE5Ea%6p)u{9jfIL4FKxxlX3GTsrKb0B?!Nks!>dNS1y+bjnq<FJowb1{jfZ<K9GB?YALhZ`jd~3$CVourdt3MMqwDle"
    b"u3OS9qqzqQ`<>5X_xlr+GO_4OE)mraUg!d4DLLrnkPOcRDZSz6#4E4J-mn7=`vMMe6tbS4yU9#`Az<r@LOmpi^_kS`?*)VI`S(Mk"
    b"HIkuNdQ+OTd6$$uLgNepb}EG3x;FVbU~_0L_s5q624#CGCAM%EZA4AftVBKb?R}N&(Bn_*wAsc$UuwgCk$$nRpP*@FpYey~!$$=^"
    b"jUG7da>ZRIotWIPAfKl2tkh#f{&PJMzdk2A7l1<Jc=#6cKVvX{L_m5y|I|F$z|8MjS-MY%$zS+6JTZbzqJUATT|M5azvFNrjYvOg"
    b"Pum;xn^^X?0FDduaG!_wx#vLKR3=u;J}6Y}pHMBk?ZNh}l#gQep3W?#GW_-M98lych#L~Nv6n}GWB^tmoMPk*)T@z?cDAhRlYVzv"
    b"+ykUk<vW1>!owkY8@VIXDt5`}uGc8Q|1*ur_^Wv_rkQDB8Sk1q!s1I=_pAeLiZ)6n@~${6qW8X!aiSF2e5e5mYkAh=4}F3S_SL|H"
    b"43mbhi|J!0)$dquloVOTGiGAVwc~r^OY+MC*+d07nvsV9uVhn|bEY_e<MCpfbCNPUFl^kLxYtuiQ`DRkZ&E+MjJDjwMZ&cLZC89C"
    b"p)#L3BCei*t~uadOQpC?{T;^;wsSy8Z8B&^!;<T+!8sQCo&|~q2=2M&CdDF;P8gqi+^ALJS+f}??i1tSLBfmDN8r)Ea2razZ?}0`"
    b"qsGyU5jLKK7RdN(R3Kw2+Hny{;Ayl=a>4dh%Du{5{g44F5$}NLUaX`roDvK@Pj2{wdvxU!F0SWb20A3n*0nj6ZV{fwbaANMYcobK"
    b"FA|Q_2wSE&zoxNda=M{w?xveEyp+e_BSi{K&HVFZz7kp34~PrhWW|}T;<o?MbqGjj5oBCtloGb=@wG~AYNp#9g7W43|Hl~vKehh6"
    b"$7%mOe^M%ODM$o_ja$A<fi`IN^oXyHw&5%P-=J;3)}g6N?L8Kkq8@m)1Z%luSN!52a2eCPJ<B5IzgeIWKm@bO*^{V8{6zULm>A0G"
    b"IU^)HPlo%on~h-5%Vy%}_-4`tj}*q@M4OnrkpqDxd!P?_BRB45?ZukmPBnYW;}4CLDMy8#6LM`0Fm9u1l&A`}0`I6IlB9+Pp+**x"
    b"XaJO3bJz}+KQosd$*cCVWC6p;nM(UiFh-gwTj2scH#HNnqUvuBg%hFWbdY8TL?s)dCbl~-kLys86BC9d5zsr^s;+}m;84qg(RqVC"
    b"FV#L!6&p1_*7ipPjt~f`Ttd(pL1F(Ry=@fwh^ce#Ra#;5xwFo#1w1L4GQ;kWP$Q*L-`L&cu^z8iDO8sNb>mV!z?{j1irHTPq#Hwy"
    b"Bl0CGPWr>s1@|RkMy-OG16?g2YXqX~Xb8p2IPj!q8MVm*UkntjTc38xk+iGB$$p^_p|<Z<S=FhIfE8{NWET@1p*0k|iw*g@r?r?1"
    b"LLS$dD>!y)Y>|hg;3v;~TDBF(!x|BnP!^SH#ZaBjY%<C3;-=V(>2grMoD!DcT76vMU^}08?Az8hZrcge+Lg&+>y4^YfkvJhUSL)i"
    b"VTjgloPjpgU(}iN)yBwT+DO8gCd@&bhUDUII*R7$L<al*Mt%Rkn=L@E@c;y%$H9|a&0<`8G|>G7z@cRvbAm$%-uAx5T3f4F&>@I$"
    b"r%pk^!r!1|xPASra%upvxi*1+`Yiy^d3um^t4*-hu{)<>GMh|{%+IPa9vVb1ko*<9!b{p{2qJjEsZZ5Ux_&IV#2JEhN`F8{)L@tp"
    b"zJ6r$5?@ZB@*Cd}n|3jy+1Ht+5cb#5_~dfLvbY_R8Ywti3Tn9pb(0UKz5Ai{JIZkrx`tDg&Qtby-R4~f`yd;bgLu~iNmif_>3=S|"
    b"9vXebGNX@CIM$p*8Ge^>+og9?<|(g@`kx_@Xx$l>qfgTZ59jqn)1Rbc2p`uUQk=`LnN|ZGS9+!S7DPlidH8#YY*Xn_%vzrf|2aSt"
    b"zv2%;gWT$;AGnKTk(*4c`|Ov+q;pVq6ym2Oxy>t%X<T3-LQr5d7acDr3gO?}=nC5DFw=&t7*M#9+hHckAB6iPR>W~n92qz62Xa!Z"
    b"e`@8M&nn*&U{NrnDEfKOGeXFck~sf(JlcG5PGaeYu3fumV&5pK@N;dZKSI_09~1kK57mFoqCM6#qp9_@E4tS3cF|_0%u<a7GDz=C"
    b"<|e<@B4hm1&0nJjfNa{GJyDb#hX`dx_?=e?DskC3wyqt93*)}H>r>M;{=AYo3cUmawfkqkE_i@LZ;i|Oqz0;XFOtD#hAqmamF>Z0"
    b"p>R@CmO<4JXzRE_WzTYKCeWGf8BAp64%q5Y$6EbTrd_f3@R=t6!rrfn8xu{kupwN<A2_fu#+kHzZcT8*f};dju&4~WP<#vP3P+<b"
    b"xsa+bVkV>*BmIi9i59$EvqNsNl&3%VsfQyj35d(1tgKqA<C^96)8Lm=m%%k;n|3`h4Hm_RlO;O|ENfmX3XN)jB~K^xFIrurMW@k+"
    b"lHJfX(irWW<ZUY5-2kDA{pvch?osuA5}&T$L?}!nF#o0Ae*Br*jK+D5YrK4RlRMuQsQ)r6#mqk$5*M`A+q*|?6*(os*8c28tT@Qb"
    b")swo@tDceLt7c~eaTEgRls9=P3w0j2bel6z0DJ%yl_u4j7gFs63^y(CqHSaj_bdC{aRfC^7bovOAp!8uQ$hKzKzCrW)k17+U3C{*"
    b"XggpmI#^hTTVbd{g6|PAeb$mNrC7?#M8TW_4Hxre6;tg0GI#4qat=@wJ$a2dmD?e+;#uYvb?X73rzmaSqYlDVJeBRT%!5I#rRjkE"
    b"IbABF%pIljzf8<F2s9P?mP8ps>5%KQwV)Fq^+WO3tD(yI;^8q6?xF%P$$DP;ZiB1jT}RyQ&#tkvYbaawJVk>jD_qQsiVbx4XJf*R"
    b"iM>hDSJwQnpQgL50U(DdCu)l2N>A%v2LlyjU#7ac(saK=yvowGE)Hd&4ez<}K-tl^F7^k*eQywDgc?_^3x|}tNJ9+}$8mU~FPf0y"
    b"_T>e<QrQ|B{@bghu6AHo2)I(mD?}FFLhxQHIAv*ozO0z=Qw+BHLYDY7QF;XkQX1hMNNq)38Q^?i%O~DFoUJ+NV48yp6K;XhEs4BP"
    b"XX2@E426S88!!;w;)xd5n=-)~CJ>5Ky=t#GEV3BNaP&3-HYYb(zh#H`1*IT;A@CL(3C-bQ^<_@XwDQ`1!=*ChD(iHe?F~E$qwSsM"
    b"S1CupOQ(rB(I`sl#y40&0?90Xn+fuN<nD$q4C}js&pnh31F|o{bJ>Y$5#nL30=+g+#h$X!EU7-;a4XMM%BGcDIzE0$I2x1Y4a=`i"
    b"$F$Dp8<H<oUcx^<?L~1YOto`L=;GvtzdIs5*F=G{=VhWXbGL(fa{$fK)b~;d$3t-h;NK-tNRZQP2qoP4T-$Y}-;ywz8=IbYsmr}0"
    b"J@c-*h|8*PE&KY6)xW0;Dfr7FqwvQUrBkxsX9a}ma+AB5h8w*qR{--LTi7TF#Y6-FFtUz{7X~N@Axq&t{e_Z0Eo<Qk$L4%_D715R"
    b"t;Jxu_~9=|5Z$1~{0CsX^PpRx$_IhhYq-VdBT%Drdc|h*7ipuc^XigIS?l*yjBDX#I?1(!<+mtl(UN!MCUZK|iBI>rjKPU;*d#$V"
    b"Gi^)P?(?Or%fpig8Kc+<$eh&V<d&r>f31Mynt~?_qU&3}hFBPXyD^C8=NRr%<bHrU&b7sJN>f_kkfl)+F9zl;`0-6X4=aMJEB}nB"
    b";Rk0SoBT2>Cb>Vxh)v<FOBlxYkf+_H;GE7e6{1h9e7bGuZg{lO+_(&h;1hMrD^gZajn`?}h)^>M=@9n=a^o1(hoksK7aRZ*W6PH="
    b"Lte%gZ2N#_5(Z)vscHLd#*DkjOp;Ug7Qn?_{0Yq-gSg?-+IfYj<2!$ZMuHX0`vyT0FY0dUXn)txy0VW{vE101LCGPk6=BdJXUh-f"
    b"WQr9D>J=sFKLG%6AmwZ4QG@&9O2oxZp;sIcNW820ORhtwU<`&r;>aLta|Kog?vfbUyp?{h%ftr0*s$JNj_xI>=eh~+N+0u&?>P(_"
    b"bB464^~LO)eIXexUNw;%OBvtGP5gM_R#dt>k3&&^8!zld2IWTlQ#02Em2A>y0e6cK0SbXb;wv^m-NSMrS8nNgppH@ZTc*XaFL~15"
    b"<nuX{c0CUxYQ?|lfkfR0%^qql$rVG;|KbWe#+cj9ncy5>$2DhDf~<lU`^lU(Jlj;+9%K|X02sPTQt)GCW_{ALWHOT)Z7$!<wfTEJ"
    b"4XvJ4&cEnJa{^CNtT+ca5`hMMOMJ^+{dodfJ~iy;$k=gxrW@{FO-4Ot%-(hp`-8T5YIV;r)4+3*deXQE;A<k^o3kGD#``6(rc~zi"
    b"#r{dcU1|}hSQxRw5}dRLbxDUGHIM0DI-$^f*Q5tKNCK3T_eyK_QgAsTa1Pfr(ErDTo<6OG#Y%1XUOV?vAfA$8d&;_X3QS0Kxaw;A"
    b"xT+`*|KqTqbVL~8E{E_6;*qdki!u-k(xzE9q@MQeAWI$h0x5tbwef0f6M#Amfu}T`R*Z_f={|?fghuKr@b9a1*hz+N^OHD%Wg~QT"
    b"Q0k6wn3A4D?!OzaV{4ERhqcXtCzq`o<<yp7?gQU$5%`af3e27MX1>TQ{Z1$*u5YzY?ozBeK<Rog5eW8oEMgM*4kX4BzO(2_K=voz"
    b"0flBymM5ax@T^=)!w*Tl$lzF4g@k6j(N%SezN;Y%Urpq?=TPe%OpkYqxy57^hp~h@4CgHDA)l#dW+o4Uap|NkpbJ~_T@BHVzaa<>"
    b"^tP#S7U9*lSbA(B9F|^uey-$UXDZKpoEP={xA!ppkQRXT!CTRvl}-903-piP6~23&|FAbe=Jx9*T!QP19N<0_GUr{{n@^=LL<jq5"
    b"?vkre-zM$jsjqYF)~|%$3{;LHLp*tfl^wrDTh&I~&p_sSHoM!K3<_fQ8oLfFBdbHqRQ7T?4u3v;>?8GQ*aiRx$tGz%?4{mEO7e1$"
    b"XHy|92ETrsQIb)O`YK5lLvRnCaBnoIhHl%uR^LpghiW^7<)9xoMES7>WH2KM4%U<~B@4|2Z#3xlcIS_6(`mgTDIYqr`f$!)k=w_W"
    b"@2qWbN%VfICYr!XE}-dx=7Gr{j1CQ*LIfKFE5dME0-w*GUy!oIP%%CSzdK%r|3w~7_I{XiQc4|GUU8B~RSa(d^8|}mf&{@Az{Q;q"
    b"c#Ck=$KWNs?2y&8aE3U#H1)kgqH}se*0%;@=>{^9)07G^XH8)R6IbZr0<}O-;aXEW2A-|fh}r|7huJ0wF~(Lt%us+@HOaJ>O)gx-"
    b"_7pfkqC7%%yzqoT!i7CATrxnrueRGyx%T%DyAa0C&q;%PHDt?vL!q_C6~|b!Y*u0^IC*E`ZyYNY`c)orcW@o^-zzU9<q}a?x)zw?"
    b"Y#x(aj2EK(Ke(+(>|5MUP1IP1^F?$llk7{y__^w>*Mib&{grgM@|Gx{f=BZqX`-%x5<&Jsx~C<$Ho-`b?Ow0$T&K(h1F(&Xt$sI2"
    b"&wU#y@vHK<li`1qK*C_)f6EMOZ>t?+T&#^>wL8e9l{$%b>>#4mBRx}a`|h~iFSyXul`VpCjin#ax%X&Ze=&c^;JW@g#ak8pg!1<T"
    b"EnwSD5Cyd_b|XEOuvUb&$czb<eG5Gk7*4p-e3WL9LSXtx_wR#*L>V5QiEmt5_8q|0%=dB7=+N%?DGC4eEmV|y26GrhZZ$pjRA^ZP"
    b"+2_s2ZVRRT$+q@9Zym{)=gZ5+hH@<1P(YUGEA+Wy9Mb;+gt-&E0>KpE$)~oVkQQ7CjC@J7l{bz*`Lnq+aE=X<i?+r8DN(iR8Yys)"
    b"VErFiU;vwJ!H!Fp7$^7|wPZKqSinGCelP{8-$Li*gCnt&ZOyLdOf=1$=n(}gV2%Y(8i+`Ml-qJho8z576rV5+5jS$%vAFn-QC@5|"
    b"gvBPGT(+g^=^$G3(u5F9^4P{%mhA>gAH3g93C~yZz9od8@5qFIbB^XIxi`8QiElqcKR8f2RuC=Bvj3Nz!S6MKuPR08$K;8XEZ-J6"
    b"BRCiN%S>9*Z0z$o&mLj_P?&-;4+}!yB!hv3=w01&_Q+yQ%Obp8A_)zDexA{bH$0|dMCy3mxP(d>PSN_!C~C;v<uvdqR;hy34&P~3"
    b"N85JP)Tg^YD~gZ49HQ;Wr>A9A>ODEkADsa8OIURZlTe!uqyNl+%Q;JE+ZJ(W>~C;UWiWT2VQP+Rw-4-w`j%)^gL~^&XQ1*J&4k4_"
    b"{h1df%qY#)1ld>sP5B#QM^Qa7<`z-|{@>q2GMj{3At6hQ9%-E%e{h2q0ymvB2BwT6J57ok_#cmdN6yy4OBlu1Q%muGowarALa%~I"
    b"UNL6dYRV+OuKz>lIXyraZV7h|BR`X}a#QmoW4uLlIIrl<YE(7Ey5T5;$9#1&<@i?jk#-2#wgAz!>jaqwjNm4ESm0i#-?3*!9avwR"
    b"vPnCX%Jb^qB&3(CbF7|p&$s`zcl$XO(qjZAYLJIgo)mwsDH?={DvXPJ_2Sga`LpW28%Cn}cBZ3%IINpA8hGesEq<$sI7*Vl{%R-6"
    b"Y2db(;Q|*d2ovR|F@&IQe6&FEkbQF;(_oF`_h-DznR7LL(dL?BQh~ZC(Q2a)SBa6nR)s9fL*75*D0e1-K@JuabRUbtW)gV;(W(d_"
    b"l69GU3?4~+LUs>iS?T8Ukef(y*V4`n73J?CdP22G{l#!8P;L-|#F+7H3^gIw=RK1K0u!YF*VT;4Oyz?G-q5?4DQk`Lqc5*jbpj2O"
    b"KsQS!HFz#oa^8Phmw&he=!MK{folM1)1*0h;3CN_w+Q!6C__Oz7Q4S~9rlSu!sJsR==k`H7t+;zm*(XV<IlEJlhy&#0^1`c_fxE6"
    b"z72H(;veeR95yb{@};3epf2qt;KsO}2a#t2{eaKrbIEz_8~rv$hcisxi=8EihnA_bS+rB6{d6&5Ou7FR^N6o__r=7WhFzWSD_PMD"
    b"B`Y33GXjVTEq=${?J^q8)20dyIl||40Zw}U2FimWe5nPQDC9Fqmw>I;mY<KT9#{43%5Hv}5~5d9fJ86Ptb&b6tGnQu={)Nfj#g@?"
    b"QRYLw%8eyNmWaw=zf3YI72IayHV&InrEmYTn7l~z^(HxSViC?&e;T52%ZA!eQzGNlSrr1!E4#61y!(34=9TWM8Mnt6uHgsHi&AB^"
    b"z#wD_H!+HF1NhUczi2@~v|$OzKKxIFDXPda#8>Ed^b_$=qesxWZmR4?d7R-FYWI1&FKoH;*W63!s`hDZlSlW%9Z^(9W`r<NESq(d"
    b"$^Z*`d>+e4HPu5!U1MDay<dJn`tax>%Pxc70tjCqCOw%i1)CVnO*jo!(4zGs>1`kLj_5&K4VV4?lXStlvHriC<TsPTHgfY8lkLti"
    b"(e0=ym@_f5I}_VSy~O~jl@t{h-V1B(bVFMPD9p<-(S2o+*6;w3M%Uu?^A<WE=u`J}`DTxnWE!DsK@S(D8*+4@*;NksAt<qLC6iL3"
    b"ziDfqNKWpIV^gNLYc0yPOmwuK2jRlSpcmlgdX23I#<o&E&?~&bM{p$iH0X|xo+3sD@1ZJ08~C1uY)PNtohTC_6}ux%I<W(DATW#5"
    b"tPzNI+R4Qcs*W%EgZlR;XCh4#g<iz_I3BN^2iNjjFEkf<ozj^8KutmZjK=vj(w0}v!-rTti7Dv@7BrO1(!)UJ2k>*F)lhK*^QzRH"
    b"={G{8<e@Y^hFp~v8Cb=}gtf7dgF-ndZPN?_=&t3k@g^xDW7^k`bKkpFc=Nj}VL`zbU3%Pu#PD#ToY=M7Tyo5s!5L|tAE^Ya|7;#?"
    b"{;Lfebg*Yh9?7NDqs-abnRbqCoSkKEkI~YvFbwFeBFEa&i{G#PUl`mZmX|;{Xkd&*GjBU94)ll2MhwrbT@0+ZPr(Y-<fAxuBpL+e"
    b"GpRM<eN&#g<uGc3<eJ@3$HqFn;<0G3j2rDjBu|>Zfxn9m63()L{3j(ry}K6Z_JqiV&2y$XVzmw+^adh)_sd*$#?@^&<T+c+dR&%v"
    b"H`+8DBpYx+(GvV<Q8Ot?l%&BEh#vMPwIlV;4qLQHzFFO3KP}Il--M&+6p9@4vO_!zPS-j<ja&radaZ}U@R50pq#}t+gz4cZQ3*Rw"
    b"u!$>8K0J&YFOr8lpgWXsQ@aGpiIBz+Vv<f)HIAW^hQR<4m8p=jtZMyaeM9rIFm(zosI!iMR@7+GK&HfPCg~Y}EK`hm6sV@_Y(o|w"
    b"`aH-Re;+K*Vt7E&-iq98OJtAiVygPP*W#m{Ww8kjM*O0Q4*d#&hvP<c+7Y}~Je^ihne*L52D_vsz@CWp-`P1FlcfsmDfV*&ceV=K"
    b"saAlRcH4lMKYj~BrOS#rS2c6_;<Qt5^OA8W4go$`nmk4%h3IJG)4n*YPT4Ly8mc88Ohx$XmhSRXPfO>u?9h=WMA{nq6(L@p#FNGL"
    b"E7IUt0_Agv->&>ZG2^c?*G_q}(~SahlE4^m5|8gGa35zHnO07#r?Yf4#pP`~H?DAMWgkpwek(0Cbsd_)5y(Q2B-9j=Af91VoU^<A"
    b"h_P99`IRyh5Aww`oA2TpXhSwcGVyLI@ky|EoF;;eZmPkT4g(Ag(eu_Zdo#Re&<lDCf1-&kyn0&Ll&87?s3O)F{YhaIgn&fP^Gw3j"
    b"K*T?ftAa=ZOo{)6@riXK!I5)8XPQTYN)mAz^;aauJ=xA>2cYmqjs7NnF!vP^m6Ar<zP;iX6I}BkeV*l_pr{S_$^LkrOHAAm2E&^w"
    b"NT`$MH0}3Dow`@2!k>a_HSG8FV41ne=L4~vi13;wacrxJ!lmmsAsqm)@!%z_kdEPqQ)gTX<<kVxtw9e*Q*LL+E4tUUM#(BYp?%7Q"
    b"O0#dEMf^^rw?p#0b}yI>?Gsa{Bl@)G7=rbKTUoMO*B_PU+|lTjkDa6WK{JCx#3D4?N*0YJl<Cu?6d9lcXQ^UStNjL-1s`PTtYWW("
    b"B?8>zbgd7DqG3w;HQS)YQC8F86BF8B_S6R*UQ#(Y{uED#xB7_$K3`wN2e_tZdf^(}*AiLO&n}`CINr$mc42#F<=?&oX;Ox`<hdjA"
    b";78N&xH}=InL8svGsql$iZ=)<GCQq2QrxQN095fNxnnVgDAEi9p;IaD$<QJ{#a-PBCOXSN#_y4vV0No@NcK%DH&(%axgMR-Y=u83"
    b"ahQ{9<oj^1V*rwH_{>hi#}z+6Do-nR;_a?{L57$Z?$QoNLldTkG}!18kHKT1PmG1D1T@45m)BjSBCA&+OV5u*x^#VoZh}=z-VK?W"
    b"!3NFDn!ZmQ@urEeEzAismjxy3Gx{(p$<Shn2D(-QDferdm6%sBnGCqB^lAcn=l(I-B|RBf_i=R(PrQSY_+_bj!%Kc}TBFUsu4zz1"
    b"wE4~Z#A`!ob+JhYuVpJWQc&T_ee$WP+_#V8XbDFj`B0L+{{9%0pyJbjS{TFY4F}?>$66Ox!?96hjAQj&NqOQE^Ve`AqMCJ_&%Tg&"
    b"a2k+~W2+_24<mZC=48Lp%rIj)f>7L{r(IVkAH#LS<|63GqVTuQ5502Z+Vd~>8>|tWwuVHfPy6&7L|%Bms<mGuX8)p6i2g9;F-CMc"
    b"^7@K2B$m3GlK3ajBl%#>1>5CpOCp}%@w0AOz56bE@1w9uI&j9<YMVK~Th+TPi)F+Mjje$W>RORcFZbLD*GqQg+IqcA40E}&Jk+16"
    b"Cs<c#I$HllK1=sx)aNvOkElY(cJc&rG5LZe^zB`^0(n2LOH@uoogJ8?06!uyJ2ED@Zy?OWbWcz|CS5HojNZDt4W&lAzvpjK3$?eU"
    b"g8{tD$RoFapiYyx&@d)1?H8TO4UL_@w&HXg8io;x=5gTf5mErNc&-b+<V;@XXil>CKT*~mf5=%{_y!O(P0a>hASo19q&F^z0`=;x"
    b"k;U~rwUC&qA}M=jd-$%MJG#=f%Z>E+`a09rnnN`MQdhh+(*<3Fc_4qWuUVuIn11dNX&Fv@#ZN5l!VN~*WmiQOcf167VKy1k;u01B"
    b"`Du;ivQ;a6kvb^FXx~;^IwNL6tXB>`wvRzhSml$#CIcmeK$=Id6yRqzU?<+QxK(=UPldARJrpgGYQyM|lh7bn<FGbJy6VoV%H3n{"
    b"c?BE(_IRVib0?BXYVTB{DYzT>Mo#My8Rh1i`E`zejDNkUU)E~~T!#(fuX6n8xMJbi>hbR(ROUcmeX<8#Us$$sZ2x`w8fL8%X3+I?"
    b">2uvT0eTm0DE0|Zc6T;<C}fhIcB&#$SX1I9GoSntZF?%E$AH7Ns;qSNO<|jd1an{pF(bs>a<Wli*epp@Zt?YI=`C?FCA!{cE8RT2"
    b"+q+UYhAw`p4ITXjRy2!fX~blqC`)Il{Oh*Tod?8Y;H$br++acwh<h|VU+?>{{opikDw0N*V#^?E96ZuLjWQA}WBW3+%U&tf>_+n;"
    b"pGXijbNx(=Z-~k7`~4r#u%}=;4mx!!P1EX4_K(4&@PLZ@NQX%f&x>|U71kLo?bk*Lx#p1~H*Loy-JwQxL~lPrALq<=BXs@T{BVVa"
    b"2PlF=!Ao>7Sg`FZ^DdH{QxzQr4=lP&Z#`3-!nlpv0vvqe51pO^V73nJD;IM%pzekb?A^)8E!1#6hHbZ-q0P*YY3vA6;7#`VABR^L"
    b"nsSy+3bZ6^qRl{U2VM^9$^n58pZNWLsR9#U&4Lm#@$j%@u<)V{19L>yXAEt&qm1Bm#+w==pWO@^7w`|46=euVwb4rEU>KrlF{@@n"
    b"O}%^9>0N_DaONnTxD4-w0nO{&O9J&7{vM8nG<`~*clY03ajZUyO$S74A~8VKU{$*(V9iuiN7oe#A7H(u5%>k`K}aNx)4$1~+zbZn"
    b"h^VYdEmvgeufeVfw*zQcSX@m3g9UDaM+$>T!GT@!3$V4=g~W=xXcb8SB?wmXPu@a8Z?fyfNQ(nF`kxg_@U;M&O(t%t#U%fH8$qlT"
    b"gjfwW+x&UwT?}Xg$z!G<n@aqu%k93|e~;pnk66L1_#AzQk~ZNjXrQZz5r;|&`B*Au4<8}t(v3;zzb#3sjGBtynw}#cl7A52o-Y%u"
    b">BJw7aWh$s&Ck3A6&!tam%wsi0!gau%3jMuEg>|AhWYx;ZQ-^I&Ynm|!r&}uP*Lg0ZOQC!C2R937*QAS##@8%I8@XbcmW++Rm>qn"
    b"^c^;-Q~Hl~J9;WLrF1)98&J}N`5_KQ!(<1jD`V6^2*q^d2{Fx&-zI?dUIHJY6tX-Z1Zbl=K0`u+^2)bF><M51z?&w7t-nj&m{DRF"
    b"b65CLEg+U0yO?&uDSKk@X$c4}5O+v<3#5j5Y_ND((l;(8c6JPG`qY>ktaARS#!e!8zQON~HPTTCL#tj-?no#d=AD+#I>kl22jZ~#"
    b"y-`9;G!zSx9-Z^C1I%g`ROCaNs$*!tQc7-OOTEiZZa``9`p~!*3F6GLl-RM0B>4m{vmZO4XyF#O%uOT%hv0VoTz<7qRQVBPxrIp9"
    b"zSl>589MA%7MVrA5U)fmz!$$B(0qjlHnb#$CtY$+N@*0st`!@K>aAISn}w6-xE$0A*?BPGdw_~3@!qF>)LF<I^0PrfZV1J;pp+-$"
    b"LtWMR5i)65vn5}EBA9NE7GvG5)T7tFxJKosR{!0ru*O+Aa%<Cwybh?lJF66c;&Q+u2iZ~5iUeOY8AYLZ^O0~x6nSThrwzr@8a_!7"
    b"XfzU~mcIc*(bW^0NMp{GWJ^Qh0`Vur$TtXiu5%#<z&Jw=+z4VO5tXkr;_U7adDOOJ1PP}fEY5SZhcA{k4?)X(#?0=vMciq$!duO<"
    b"4()>RspGizVFxV*_B}SFjKeZjd7<w^Vr=eDHcLuTbZx#pVFk%Lc$T*OC-W8Bg+r8D|5RCjd3?E=u6=^MF&9@$I?iQQ;d<!Fr#J8@"
    b"=rRD|qR}XAAC-&oNci20GJ^{B{8lw`x7c>k_;n6X$k|8K?P^(0!G)^lYWP>O2!V<OJPkkW!2XzS&it2eUJD9=jv?&H+PKNhnQ}UR"
    b"u=<|Y{X@MuS$LDob%Q}F^U4HP=%&Tl7-X`Nz;-Kgu6$PUexG?qh4aSMI+x#5jK^rA81MuW@y}r;{Me?{?_a`ElmOVpfPJ7pw8xAY"
    b"`*Jy>22ca|BleVWZF4*d`A5k~Ilnl6h9m)_ZrU9r71>hS&64=5TCR^?hzuX^B9D_5gIyhMvz#7RxlY)FCx72gmANKqU82pbX@VEL"
    b"G=a4U>>*|~^w6XeOxdt6zmbJxV+D<Iq$bg*&m#`95K$J0^l1ohQSvpZ|Aa`kB%Ys^fTCO<Jpg*B2&|tb#UaU{(bL=VTTMEtfs%*+"
    b"1u~pBfaVrgZEC8AN|$Q$jx7TH(l#}e({Iw^Oia}!c+_#y6L!kk_alDmcoTsMxz;~=^Xd+G7WSy__yb8XcN?1h@7pBS{&N|_7phDa"
    b"4WmNzRe>=v>|MOLaLS6Jb9c@TIvChh(W$teF#IPVVIkD@G72Oc6&#IFnk^Jz4qv6H0+j5k=K)mAJPykdVrYeQY6N~mbaStJwG?4d"
    b"XM_tq^dW~}5JCH^lB@X*QM$oca`+ZHJt2I{P9W}wnXVZtVV7@@IsZkDt^?MN{?;`1PIDYi{s-PG0^)R<t5>yRNHmNp3tVfC9y=$1"
    b"*TCdB>uh#t+}kuzj}?OceqEgC0mrPrwPQUnB!5MNcU?@`wt2QiA2$IY5IjMhpC!e{J{;+M>NIGR-^>E`sLcv*q`+nl+t2ER1T{Vt"
    b"Ea?Yr^5+EZEu@VbO=T+W^H8s&fIsS;8nqgyZ9uM#{#Cn3U=3~!BJPi@1KUf6U!`NA6o@-Gfz;z`+c;-{4@zxyuonj{nFVXJKv$Z{"
    b"rz$xp{o(V9OTS}xA@0MLrvVzWaBLnB2z;33tg1~wKKVQIu_fdh1xzldaNJ^AqZXp`xR<W>8R9~b3d5f(LLIz4BK4N)e8l+KK{_EL"
    b"{=KpvsOvE5zwWL#S*YfX2?7oQ|I*4NwN3`Bgv-UtFO(-r;Ho^;X<M<IL5QT6<nYq{vLb81e%qz?)Yx_Cq=KF=Ip6+J^4>O3pQ8_L"
    b"uJ5_p6AD<t%sv}!?OlXm{Eazi=&4m1kKGm@?T6Z16#^-rc=-}ZXJfWaG&PB5?GKL^bUvUx3JwvF!&kF-uH*4gS!7eP%m-Nlf;T=M"
    b"PFXYK;R{fq?hjpb3ukhXPzV3iho2FYZPYHn({rSko13%k@5D3Q7|q#bgmk25Lh7&2pq#C#ZQ@_O+<1}x1Ym@#T@fD>aoFR8#Wxr6"
    b"ftXJ0fnYJ29Nr5ul2J!@Q<fCkfC9@hEV9xvIy-6%j;>{8t}2sPWi6bLt$6@G4)}DKQR9MsR&%{sy@16W%4Xu@Qqpt~+gK<03xg+t"
    b"Sq1tNGo?giS<?$>zqBqpybbQ%Z{J?%-9Wcl<L)5cNOk^5&R01gLNK2Y?aNF7s8xtm_>}jN-kGAg1Yeg!N6BX15$L6JUK&|oHw~!V"
    b"6^d9C>$`Qx^86BuOLe@GHy}+v6mu+ua2wrM%5X6&q2!lg;OidFTrVr%)8(v6CLBP;!uLT)rU&T9{)YV8@dwW>wJ@#>b#nA(?z6(^"
    b"pSm~iL7tMYcb}AaVlge0Tm}}0EnaZM;|`LQK<6_#)v%CQjc9=0n>>Gd-CGjp(b8X&BlI5jR~n(sis(GyO-E*`iKtjVEBL4`^>mb{"
    b"QBH!YEqs2_vC&Fx_+_G2S)V>QiIdb4Zd2Wo0U-o#qreBpunwFfbl<Vb^PP(w@}BaTF%L~dHg=7L(kFXPn&paFN*>IIk4MxwYaHNl"
    b"FG1mPMoN|k10b?dumo69RtX{Qqr@t*fhUPb$J6QBk(HPZS$<{HW26c9{Ay*;Zwt8ofWF|O8A(Yn&d~ElH-$hq4Y4uu-^4N$?bR4n"
    b"2T`HQtVF$1;Ac`pWsp-$wBm6t%5Edx{~vN<ISfdbsN!#dESMhApkY?Ze(}~LLD!V|FVA?LD35CqkkudhZjVrRE(b0lz)%!<UA$sV"
    b"fn&!X8~95kFNNZva9SFx1J6jQ7bN>*>__^~rEJ@B7v0+k&IH47?xt2FCxSBMV+?+vEaS3aZh{RN<R_8;3#mml)l_^7;lpI#d-Ug2"
    b"jg*GqXignV&f{AEANXbF_f$~e#bOUa20g>EcR?wup=ct9{KA`m{pQc$oi4|CF&;aQJi4xR4)K8ZpRM06$Q@t2{8d9PTZ&Jxm*xMB"
    b"fJLwP&@&H1<H=;_!Wi{ZjLHj|xj6RDnDAoZMYAlI8lx_f`+!)RD}AQRtL;>{f^kxci3*KpKp&y8Nix1tqiffWr?>wv`3+(rrc^=`"
    b"6}bO9%y(1y;yRy=sk>|s!C`f7;)B5>UV?Ya7<h}#FR@(QMyPV$iS8U1B|!Op4K)`b1b;i^qo;~`&<)0|@a9WkpmQ&rSRzB;+$-ZQ"
    b"mO$GxbzVO^|HrLD@K)s3(oz_j4V^=?>TXlI^rruEA1pYV=59tGDd07c2zmzyO-PIfFUrs^5j+`s-yN*@u>P$9ZNl;I7-3IFYHQg<"
    b"jDiq;>7(wr%Vf=@ntd+keP1d)u}RoWy_2Q%b&K{J8QuzvPi1OZd-UbAeJ1$GurW8h+eX1udfvq_ylCe;T9aVL_g@d`BWS*jJe{ji"
    b"!*gY2eTnX0#l+F)P}#d6UcP-+37>NPqPnbI)Gu`iCl`>SN^N@s$^~CL-Pd2YZpXhIGSH19{|#`jJbDv`BhKGie~)6r>6!<qh{%;z"
    b">2*QB$?MneeF}NLNUAF#!?BH+=tE@bX67s+@5$tdS5`@I%8D;y(*1Y-U%qNq1GU_#cS+s-5P|5(CjDWr73%wQ@E{^Q=8svc&uq=)"
    b"78a`n3MD`GTZ)BZvwV4_=hK(g<rIBvu3W``86(-9q}r1qwAMSQG7$Z769aB541$8vx*`Sm%B@Zy(3Rar-+4>3G3QV;>c1SA=oX*9"
    b"LPTRBTrQj3#6oS|(m2wPg!O}AA|pCd^%??=(%oZ1BhGG&=}qWH`8D%pd<Y?=q2ckTc^r$-!DEYZ4A+z@kP1|FNFd2ZW+CnitupAd"
    b"h>=syZBdVk<mQ;M`Oyyjdw<YJaHF@Jkv-T~*ES#H)_j$1knG2w%>2GO5I}qiR<9fDQ+nu4Ax<gs;u0AhIEMY^NndEzWXl8}_c`?)"
    b"p^Pwrep8{-EF5(O>3)SB8Q=NIe|Rm*v|)&uHMTbtKR!&ql`)WDXGungGjZaZ{rva}X4ftYjFnQA?c_O%blrg<;eUO#8MTSC>)TH5"
    b"KsnthaxWKW-{=u@SN;1*j^hKP7*T#U1xo29h^q*|tLD&VGFX~;zQKGxy@PPHc$gwlY!$Srj1Cf;xLec?yx}&<F;a&{4k;M5mh{1-"
    b"auRfh)<N~<7@X_fh0U|2|4S^+u*SXf8_<wY0R~vD?1f7L*M@E)GkwakGCvb7R>#tP(pLv9&9`B5Rd{L35ikYm2EzO)uPUvEt+cS%"
    b"DZmI`s~mAo>JHr2)Nw&$KXPo_I{WePZg)2<qK;($^i3h-&p_v&P+h7>`_+m^#tw-GIV8$9xNk!TG}PrMyfAWlt$X_Zff;pPpvhQi"
    b">YWNeF|h4?5CtLctT<DyTCAp>Jz>-(bY-0^Zcg~hM~GC;r_(!Op>9J7FLmE;hc1<cC3f;;N}vO4yJJxT7uS=v#1nK}nW?ZA5v_Ru"
    b"*mwyT;v##0Zup>0%|Jg?iK1ZbjTHFB|0Ow<t1&%PAJ_e|t-<37YQ|C7#yH7QObXN0Ek0_cdE~ZVX4pc9scF3ToNrUPEgygWKE1}D"
    b"w#&&^Iyl`&foOX#mbI!*Dbu|?v<Z%ueV;17tOZ=+{cpHPwo18WGf#sB<xDsKXVm_E{iHQ|1N=G|)_7vEKq`}tOuX!nevbr;LFy3="
    b"Se>=z<!f%iwzjf3`{|~r@gBKYGOBVVihK|S4G_2=ob#N>P_vd-*-?ou@IzLX3!V?w4UfJ%U96KAK*~fGPaG39qY5n*_hLq;mlCC="
    b"U+QJKbFFqc8mt|*oc2u+JO&{{IfoAE96Nugjpv9I-&IX6-jtk-)TuioSXO<g^c-31&#8dfW*$Fl{wLK$r-(kfH7@9SCf*5jkM`4L"
    b"0;yaS%1)b5N89?ekkldaDORPe)}wO=1H1e|GeiI`hl|r7q0QebT-5|!{JD+s7)=RzVdtP+zBd8^VRrML(`p*Sp$RC}Q~~Hbr{X>G"
    b"1&MnnbKE&o+QZKQ6XM0yCMMCX(lB#(_~8h_Ok73LX^=0w1(bJW#)xw=xzNIKFt04NzYAa#CVye(*0@WT9@wFv<HG5)MFW?v%~g2w"
    b"U!yrdd;*``(E&yA5I%M*lr3g^IcJmH6V|W4&Q&hxCC=jX999Br-&q8xdE%C_Brkf#72waLaqJpgNQKfTYIlv5UG1t6-si}7o~p-4"
    b"$?LaQVSz;K?CQ31)vMV76AK8H_7<QdJ`xyHIrNK{<d3r=vpAY}iPz!Q<*z`%fC1@k1g6ixm*cU~np6mrI1NzE&u0#i162T6N$17$"
    b"{sNv5ju^FKfaF4H91TA+F|;Qb-DCwsfI>5whrCAF*1Osf6nsEn-Z`efxfKDV06b5IP~*(p`8=%5?h5CtSz%&4vO<o1%pu?Q{A*-;"
    b"pU=stJEQ@nKh}z_02jU3l#pgDCvJq%+F$lvsweXL3nG1Zse-cwnC%2|$`(HbhFv*B>?ytQypbbE;FXNxlX-8$OK3NJC6{)?;BJN?"
    b"KL=n|f1n*pz(KCq=L8lQ?lMbB&w+X3G=W!vV4zxp1Lc9;KM}ISVHROME#sy4mWr$5>M;aW$Z=9xFS&&AB0nOA@0A^TDto9kqZ_Y{"
    b"ZMC9f|7K(o$qshbGXkTSXNUn@Hpqq9l_hsD+6PLG1gb4#&GTJ|zLatnO{j|CN-2E3m-)_Wp7ZPD9dB3r8cO7LIt{Rcr*^C=#ZBY="
    b"_;<a@keT}9Qyah#68s@Ntq&BCh~97#G`K0HT;Qt3GA*iG{1)m;+h>R43%WnlNgqkd3#i+14RtW!e4!zlPVJ8l0JZn2?uc!L0OF?T"
    b"M7f0fgq;)R$~$5ae)Br;Ixmir1g^QUf%+PeIa$^$I*4W>q*2UG%El=6yc3rnm1~cFp4$!gAfO$Oo#I7t2Z=wE4{n*1IMPG94-++{"
    b"=Je7b#|o`MG9ZLpf=?mJ_Px$Zf8zH+2z=EG?)K%RX2ca4O+7~|gxz#W%tD(kzJsi-ht0fUIw?{wwq>u<E6adnguY|FK#H*KCkog>"
    b"H4Scfhb6DAU53%x-u%7>sJfv&^uTLs&QfcL&S*Y{-O(c`T2wE#aiV~L+}-+;VNb=aDv7|#bxA8fr`*w(>+Cn2Y6zWz%rZH7^I)u_"
    b"=7A-FhZ2OKqT*wpa=lcUGz**=cYzN+LlF!}0B^{f#-ir7AgY5ZP?4miH{wYn4eNFRhBK5iDo~7ihR$A4`RR>wkHH!7%b=pGsK}jz"
    b"XHLoJde@2oA1||mbg*_b*P}JW4O?5q<n393)usPN1;x&N4iCKrvo1a@zCsq|+3E>$NeDtMo>-reC`n~u)M3uXS+*mgce=hnIi1hs"
    b"2tG-<1u874DKBgYV&|7B#L&zcfKLH=uIt$)mf#lNM~dfb0uYu|pn!Qd>f048>U6rXhB@0Hof%E%i0aNsY7tW$c_8j+Co|Eb4fVW1"
    b"Twr(AD1_j+?RrwL7A|a>mxC_(XA&~9)&$cDUQIYDkYeic-04R#8V^GDaSflbtl;i$Afzqs0HTWsHnl0@F|ahzKA$@G^RETx27`HV"
    b"H(9{1-uPTQkM{e$dj>yg*9r(I;+<`cbV(tTY9yiXC|-TiEH>7^2-izVT&P3)<t;BYL}Y#{PKh!A!e>ls?BG2^JJ99c7L#of9%a>$"
    b"-`%PMoar<%I~Wg!DMih8$#7$*aTi)hCf*8%XW<_f=U@v-Pk&GG5~`HEsKE@(-`$Ax^~Bg$40TL8sXae!Z!(!ohO!<zTo00~^$jBc"
    b"KNQS)FqVq|V^N+kQp24K#^vt{U=8%g*5q}*ijJS{{V5d@Qr+`-o{mYHvvfkJfJ^NK<&uQg2{)X0-FCpK7zuWR^7ZrKF%$JrFW=i;"
    b"bhL%<GcG6gPJ6cq09P`;hB^<NtWl3NzuUp?Cr#O0JeF|<9Vfci;)fM|3Ef0#88|cv?yWnUhLdLBnh5mH!2UIofU7}Qzop5<b?Ol`"
    b"|D=3{6d~@>)n^Se@`!I`n_fEu2fwlPRvAIb6}ZU+LIwuIs3>*%U}I^bZ<dCQw%;o_cYk2$RktIRK~;tL+Cew)r-`8b?cw>{%{H~s"
    b"`UdniXVo{S=E~>r{m|P0Mnf{*d&4st0<i)ZT&`~|;v>Tu)fm_N<rX16wvnE2qi4BRpz2S7orOmx?zCL95oSWG&_h4x7>qL}loFEn"
    b"d(`f`(Igef(U>Dvvz+8NMsk6(4mWnh5MSJLIO;tx4kLo!;;>|Q-yOhfsy12x@{z$Kd@zRkJK4Pm+N?s-$!K(n&eoDk^WPvNqQue`"
    b"fUu>ACT&p;V(cSi%llq;{M9Ozve3;{7kRjc;DyhIzS|S?XF{7{w$tN)Q;r%|O(*IMzD*}WM5t}?B^Sx8A0a~iB#;k`O0YIg9vcv`"
    b"&e#Z{K;@d^#|aS*{Y{_sF`?Qors3O_L&&Xs72sDd@-L^gdhJYB1E06*Y%u(8_o35nY<fGk0OsA2)WyU=)e{%%yomaNmD&e9;{Tjj"
    b"x0UG65jbo`VTtA6`(rBE0t%p9$|)kd9Wxhl`Z(r?oKh-*PRd}}aZ5{*3o3~vl&~1MBCu*c8sv#zsclyT=EriuVe**#V8{NgFdez5"
    b"Mee%Uajjm4&u8I3b=)O==U^s#^ZhCRZ%Lca=5dOZ4fuv1Ude!!L#7bhAAoUBSFA7b*zxfTmsc8r6(iOuyX@4pOc7zr#2^<WOoj*X"
    b"J0&r1Mz!f66f*N(<kWv?T9~&p)AM-vX|35b|EUG_J*eotB<(nw$<-V{`JSGsZrdqe_54L7No7a(g`VFb9p?joThI0k)78kFTH`T&"
    b"M>~SvykDqLt*Y&OlHes6p*mLJkbP`SOmXu`icEFMbaA!PV(M-{bpL{0+5}~>la_wB{E-aD*C(OQt|duXPHiUq9H@TXup+sg^W9if"
    b"*F&vQf8}b=EpKB?_i<ARUeQyT;ER8I0SEXnJiP7!6Fp&~A^^Xx&@}nH{wrD|g@Pn-`D33i<SMPQ;u~!+a9uXJ8;ETTk(=Xm_!*Tq"
    b"H*H&3=4-P3mPKw|QJ7%#4{_$VV2=^9ilxqGYYzE(7ogwWgkT((u@2gOd<`~T7{#hJh<+nGT88ZfFFamPLdRw1PlYDz^0ccgie>xi"
    b"WZI~(c=U$&cv#X+(G|RvOGKVLy`=`A0qprYg`%|Ad4!^V=$1iML*BYm#Rzq)<<0JpCUM<YZvW3lfX;To941-IyY0pSn1$FjaEU${"
    b"ni(f2{qXa$L2<uO$=$-!6${uaqCYvL`=SoQ=FMEydBgxSEv{=xtK&nM70AO_UeWyTwcCmAk?iV<j)7K`tPDT2816s(AyNhtTs*w8"
    b"?!#!ivgTCr_Tk*zwPFn~!vJxF8+UzIlO>B~4YILauxGKV5^g=hir$V}rtW2(wnyORodXtbf$jVgGN!>@HRO;rAQqrDZMB&S0>x$K"
    b"E!EhYiU%w5?I+&~Kyc!%;nnS(v*<=d*k$|uiHDyHP;}~1z2Iw)j&y9wYX4r30q4HOlf%Xdn%?UhfV-VOY4|PMmlUY$#!RaU1b@-U"
    b"N>axS9Xh(0IJN@DYw20^M!2?4sx+qX2t@XWXJZs+R@E<8G0*E{Rs)&$O+g`ns!$zDo=&)q+xkPN;b8NC#=>Z!FK`s$Xgw1vYx%t<"
    b"ALMKS4tf}`5QYb!WzqF3p-p?@0AF1aP9s9(u**&Y;;k6yu4`;|ey%GhMnEEA9^~#Ot<+L)4q;~j(@1}vK{BX-Km}iH_3V=COH0^H"
    b"=9NWYQnOW<&~Ra}UjaarU)9NwX9#c61gM~7M>yAq&tU(6iBjY!tr&ewp5u&cZ2nxi+3bF@1JR7FL%YdtkChk?gCgEFFnDeI@u7eG"
    b"L>_}%&_gJZ@$=Djk|1NiHIq;+w(n#<p$08H0i9=}*^2D;pT0SQq7$HwwBwa4)@GX0+a_qD7L%R^t7$#l?<R(bOb>?+B5;waYE{+t"
    b"kXifqK0mx~W<^=e#$Y^2yG(~e%U&PyQ$Ky+h7V;M{D8}>xV35?7p}ati#c{BJ?8A1joc13h%~%}KZ`h14{Li@`PZO=hc44gbixTK"
    b"p1$PS$_pp)z_*@FPs3|FPf!->bVWx4|K2ea)463#Q3ZZ&S*&)afpD(7-AjN+_3<$1TAj<eXtVedNrS*4O*i9%E@9kB_mv{|<gOIK"
    b"A-0_Yz4zDk%8)78Jii>o$Ytcj9Bit4?HU00k2b6_7Lq9@BD%sd7rB^+$-67&U}^k5F@0MG8+xJH4zKPLcrQOHut1EIn@znH05A={"
    b"&Qw@kKZF3X-a?e*BJB%{DPyp~(CfI5V+T1eV5NwX)7qS^BsIs+J>9FD$2a1OVbm8DYY|`-)I0MA4?_x4q3xA715i3qrfmQH=nQh-"
    b"2>YWXSMHeot@9b46JwvKKHH8ZfrFgW3J&!2&nHN$cJzu;_hzCv_^m)eDhHMn)3g)2&#u{SGFA#i?DiG<K^&Gl@Li#kU5@qd*Wr6Y"
    b"8_bIy6vM&A^nAB@^tvjRX2wrsJC6F5*9z?2)YqHK`XzxxBe9~9rr$idsK<)S3yvi+ttKh7nDd9*qeQcm8VZ6t*5eC#1-d0PXc_(W"
    b"x2Wpu?%G+sg+lCm9%P|UTS-igQD*mfzT?F@R8X{eX&p2uUZf4$%phcH6D3+{lpgv9&HUycK*GDTWmABzks>p~IdMV>;Jm>nPF6>8"
    b"1?h^O4uZFo=pl_xe%zU>W|aAO@$pJ5ZB}QvCU#d~hpnBe>bB+7Z^MV$Y0k>9QA2I>L8H(L&fEGLaRcfzHUFji#!x^6lAZ*}=J#<y"
    b"$-VRR@v1HMrDLj!E>u7f)tl+Rx~-t^i-oSMrE4Nv=;9D>eyTNF%p65oFIN_T<r@H0QN1l_<GG$!_5_BfzqknIQbq8sPLaZ&h`V`^"
    b")(7mW0cio{9&ax3^}5G>641`kY=Yh~X*2hlY1wflt&?hz^HTst&fc|o*`aeGwdc)Y0Hetg2g>i^ETk#Fq9>h&0u(oCMCb)eOk0IS"
    b"QM+2dTF;(FFgiki_YH8B0x`aZ6K_JiFk2mRI=Jdyob;_BY0w~QmaziZLq;k}2m%zhmDgZh((XxY*I5r>`0Vs@E!1ZS9mvKC<CnV}"
    b"Q6v4OKpZq~^3vT=)9Pu(Z)E6>J|8ZgM*rL^zs4n9M8Df#dC~L3l74Wqhd4CCr09wA<8+Ntj=%eZAiglbB#Z0P<5kQB1&7lfbuEW$"
    b"NJN~qZqbFd@)=}8hYJIjAtOPp5b~*}PZp+f2w3L3peLe&OK#>ch@#9>sT|YFutD#szXM{)HZ%X;HhpBl9jyF0LtSqVAb}ZHx&Bz?"
    b"wKXEeO|6e+u`G@I{DrFCcUU>)SPX4@VZ6bzOdk#@L%N!NHn4JAY|*+)7(y%;LyYQJQ;F*oKvvp-gvvd6*R~vFqR4YQI;3h?M26<c"
    b"gzgO^m)g}6?Aamd#Y)sSE;tVE&}ZeL<NddFMW@yX5R3>+re3?Z^M9yg+Ay?6k<#&QoE2U%si=TnG(l_KW%eOqg*SbFwwJnYX8XX1"
    b"`TvSV>&^<!Lk059KK!^ZpEP~|CV9}2;DmlR@WWj1UDg#eWsL)LQ~|WWTZMpEe!>mBWA~xV(x!ugiIkhO$?_MoUrzN5M~4y;ioI3{"
    b"kX~2*r}9VM@VXT#msH*On3u<Y$^1@mC`y2k%`GN@YQ-ObNXKB-HYv1N3fHKy{%Nh+mT0p2DKFvYCYUkrx~z))PVNG1qc~|Zx+oTE"
    b"2imxjmb-C(y%>yI=?Rng{xt5mC3)`52HtiI3a6@lVYnqJ;)ts84(WP92Nt-Ms_Wojd<@xX{Y+RiaZ^;biR5%C!L*LR6U+wDq5kQ1"
    b"0z~bZmB)Kl%um3M$>hCi2JEWr$6}{bl&cZaSdTDWn7g<#jbPCfhOOB2ApZE&eo6Q_SrY02Dd56ch>}+HoM;$5&Y=HDwA2B48N(T5"
    b"Q6&F2oslTNE8`G|g^`5D?~7fh@6-$bAcL>kHxP(LnI(J~nl+T^?fD2D7JlwO?X>f39&oz~G4P68ts<OqZi9k8hcD0P3Kp8wt*>pK"
    b"hz?l;gz#h6^J|X^qqOMFf-t0@7p>-)Y))9cDBA<B=Z2P!f07f{-|M54^w(s^IU!5Ray~MlwFmIVK=(m<abU0E5RFUss#OwBnDy1^"
    b"-FL6J=jpj=Xi0-;X;Fg$U6L94eH`FpPHwUW^G#{ab!hZa$og|tPLsZrIvb5H5wp4E7u$2@pUAg5*be$10J?r{^GX6*RjElOj0rS3"
    b"L$@$Z=CnU{&F<!ZPbN%^Uj;o#0;l)-<L)VW5vo}f^);>=K{Dg`tj%uK8@_8g&jr4T9EEA@tAh)LZT@r;De#S(TIMto_dx(n`7{0?"
    b"#%}|zXvgH7@WwT=Q8fOc&7y@DjFK$FK?gau!jCXP&^q=!;?*Vo<CT$azWa&&H=kr5H*xLjCK*E6C%Lbjpp&iW)8nMn(K-diWSqqP"
    b"DrZfp#+UtP8onG)Hub<3RwY8?#AZT?oF(k>ztF0L*H}>_B@SYJog!2nLE+d9YHhm6!7j2O3%_jVTQAl}qG^1v;Zaj1OIMAmny@(E"
    b"B3@*y!XWzWz8?ycY!o*qhMT^ETu_y?Ye6pkRmgf-{uCS(tiCR$I8N2-KHkVF#X+L(<iW#k#MvO6$yr*qrBPVVsWjf~-?!Sy0EA&D"
    b"U;Ge`Ev7mJSekL^0JKS$F69Vp$k0K@B5yGW5!<8;)Jqi~bdlZvOktJ;ubcHaOC|E_FAh*~XDp3fhk`%9-+qC!{MYJ@JjxCPA-0yo"
    b"bDf6l%n&wJN;+*N8F%PehKQDAcg{1r3_BX3-qsv8bEYxggyKRAqN*SH&iK<<iq96%8vncV#Nz%?y8=Q_!>?nt(%%XPm#}RcEk8-?"
    b"+y+uXp?bw3^0dj*81_2}(h%%<P;QE2?zxwe)qg*Hdk}jF!E@>}oJUDvo}`}H)|iGFq(bH?)k(vdP3*2!&tsRIm-W?WZ^;1u<f;cr"
    b"ms_j%+%aQbnxg#0R7}GYKjqGk0wWh0spBy3=|=(-mAdfS#iJ#-A+`#wKD0^^0UM30jE5D1(q;<)dV>b5U8VGl)JsNZ=L^W@Uu4vd"
    b"oUVaKPp}<q0yRF6R1$k~6B$A9rkUgz6(&^tWqkEgHQdaWm9;Yl_bFLqyv3><ZnL^Ac7etJ03Y%KOBYkSEW8+mFPyAif@YmrVRuSa"
    b"Ty0>%rY+DJDn6P391mcyZu^rQ204lAGtp(8p$K6*1-lhpmJ1U?vC6M?mm_)!JZY9nNirFRi%I{8l1zl?XM7&YH2{TFW9|Tb)7)_>"
    b"I{N#NYpfJ^MJJBimcqjnxjd&+w7(C(f#3+gX)+)FOL{L5W=&a%KXs0bENDgu)2mea^uOdVkFg#&EPYtBmIm3zC4aUuwtXvJ|4m^N"
    b"-fVB^phmPYa!P#iahYFyixx0W6lJyBOsX>%_osW~n@Esz;kSTqWH+r_O)E$55%;^e+tAV&459Ywhby=$!d1iHR}W8OHwZaytZZ*#"
    b"r6%*pM+&lR;4F`Lh-p2Vyf*KM$u_#s)s)MYP`_18uM~)#&sC+f>;VnE_(+!qz4O+vD}4;kw9c-WCzEIprQVlQ&qA<C2to<`L-xsG"
    b"9QR~NRmiR!XDRht+XhWFgWsU%A(dbYul70Lz4u5#e_?HU3`71BGEmPq!#qOqFY$s?&osfD4>8J}@T^x$98x{aEy2o=YBt)rizXS|"
    b"!7`s1an^pL<(*CwELOY>58YN^YY;s~Fe5U6vu*68Zma!VGiD&?2?0(Mvg$>G3;_>FbdR;J{M&j!2B%bZ9K6IJTZ=)!`}fMzp2{(W"
    b"X*^<V&|5PhsW;!8E$&2$!e$(5b%_E`01F+v9ZqeG!s>(UyncKKnP${=MFK4YQ-?)^6(|YGb0Z2U4e&K6Kbj0d*GcQWA=?tl=S<zb"
    b"Xqu9;?_F%y5JgNT3tsZ3K~XSaJO-E1UAG=65YJnHDE9Qy5G0RhFH4B;@2->?zp0P4)co^LW6c_Z<YO0E(zH)Hi*%Ir$MAK*O>|Dc"
    b"5fpts8bsl=6d#_u#H+|3@*av1i`Jb`Vab-*biEp27Vqvbls#HgdR{q4+CK^KE0&zVG{>#hUdjF-6YSOhtnXDfV6Zr>*d@{kCa&^4"
    b"ntR=ubg`nEq3X$s^hF7rf#Z;kndo>Lk!xc;Km5ghdHTBFVsth<?ss4ex9W{_96;6eKXhIRT*p-pKYXLKP%@h`o;zQ*OMHDriW$W%"
    b"BBlHKUu;6$f~8^R_f-dF_bv0$xl>bW8k(}6L3Kp=q$6!R`Y);6^W)}cv(offuq^=giDJQjkI@U{0wTD_zR$=#<sYG{WW*V2ZWc7g"
    b"hnRBJ1@h-oaGsZOZH$^vGkBsG8`JJVg3YdvGY#U}0iN$DjRCR<39whWF=F->t;`=lJ<+HLR!NweDAwB<3OLuFru5^@^bdkJ<6wy5"
    b"!hOVHuN^L6hmrHzqLwGllt5EfY@4|)N?M;@Z{opr&1d7$S8FffPG{GuTwGGq?zyf3iDZu`wskzb^E4eXW7g@a<8rrzBm=6GKJEYz"
    b"J)VL6GjX$OUifJk+;ZXr5fXfb7`oIR$gnC?JPvj?a%X8p%;l9|$<|p8%mQ%krSPUdG3<u1Kfy^~Eha<_8FL)r^c)uWe-WuW)3G=r"
    b"#HA|d(!6sA$-%<(_NiIe)seJGA4(iKtS&bn-mY|Gi5fP=`G8bpLr0y8e@i#)H7;petcs;9EDZdJz+)vK**~8SP&RVOcIRCIjv^IT"
    b"mhQj0rWdp8PqeWz_k60@@sUs6GVg<61wU;&fF_y3W14F2O<Kmlph-iXS$Xp#lvwcDF*IWuTnEX*CNm!DbGUq64?Ou$`MmczGZb8n"
    b"Fd>wf-MG<_crvQ_q+@QAUt`DtR$R4_wz%6*ESa^><A;d5@G&1UB47@e_XCSz6MNE74FXw7Q*06fCI3ypL?z-Kd?uB=*nah}NXXdQ"
    b"^W+@tuI}B|spSzehlogd`~q0qt>*zG)DO)_7`LV6TlO})Q{;xG2~>LF+N_f@P`7H2mol&9jW)jJroF+4j8N~=J*)yIk<|5)6Wyg&"
    b"7qh0c#4>;B*jbP}MYuFP>i?4&@%p*nU=Ecy@n?34;tkAqRbPPIWJ-&4C!RIL1XA5+7-B;k4!%=MiG@L*M#4GcXvDA^APFG_HuxvB"
    b"_Jof(wT+`sc%mFigC0K36V`atuqC&txJwk4wpqd1xwMRl7O&K0+Z+~Jnj(J^qegJP)AJ4hf#)R-CJ%LIrKI?i{f|^PuA4cqk+7Az"
    b"C4;Caoh&*S4fl`l<3YoY@b9+moPQ?%I-s>3`9cLVWd%eQm)+gV)NA1{m|qF2WwVwqu?pk-ORlJAbE4UoG#V|In4aDhQy3q78q#>G"
    b"*1J5yaIywb%{t1nIs5U51vyK|_cdw`eJ&?CkBKk*<o{XbCxOAJS5uwO`WK6V8uGBSSU`vk$Lk+B;@G)bt@ltaL$JIX4zT`6Jcuo-"
    b"0>(F94ObM!Js>H$^n~&=n_*Q#c@44Gx_d<nv>mr9YL9mc5hQN-C4h?PhzvmL=W%k{xCmMBE?Y>21d)6K6_mqxXEf_H^T6`e(UypH"
    b"yz>uVd2j~Vb?YlyGyL*FluuaIG!We2X{Z(<sz}_#XTANdmo1D{)HuYg6wWyGL~3*__RU637XA$diT{Lt?gYO)l4cfEzdi?#I_DMR"
    b"#PX?Dp%rqs+TQ!PobDc$-!2^4;=_fUX>Ydc@2<w<gpuG*tobKiB7yauvFb4!e$GG$_7tV5Po?!FrTFvFL`<-E6YokL#h1lrp{8nN"
    b"S^fPeA8p02(b+X*(q8$Qy=wH{^66A7qnXEn&h(^#iB~iuw<j@qvnJ3;mm%*M5@>Q`wFS_PE(a6#)p9@X<y$cCkTVdlP`4}9N9Sn7"
    b"D%9x`4+@?Hpqd5X1F~`s`zZJ~_?P!aIZ!c9*FFlJmIXqQ=m*7vIfKo{_LeCkyCNOdSUteG()b}v$oo`(x@#g0Pr>|@oza4M51}t^"
    b"P0_OUCxz=u7M@qQGeCSU>C*O;W)sRz&=kB{?H^dYX$223#?kEwIhoB_kt3vD|KAfV0|c}W>X3BqUc3W4Kr^JkxqA;?+`Y(i$h`Ch"
    b"RC!Z|Hu%8J9e6~LpHf}+8-Acel>>;XF;@YC@{<;>+G7B)E@SpByhWGPb4l^J_+iBJ_t#;`X(Reoan0nqh~`_}oMs_m<vN$k{*+Hl"
    b"gVD@CzFdW!sWb~%YZ1wO$#u(zuwKh}V#Fc@yvFd=5;?m&@29k@;pmJ1@=5mJ#c5G0PW*Z;+-ud`EJ6Q=`{eNw@Z{<>hW$Z)K%ncs"
    b"Ys>}gRdpF6t)ogUZHm}P#W%hx3q6Lio;m$N(NH=!_A_XlIia{t0w6P|J~iGPf?mVK$jx<&nZpHxDCm5VK%F2t!_XKF>(@bJX=z10"
    b"*(3xd{?i!KW*ZS8Y}bcp5%<IPk}3rj1PA;K`S^4!{3Ky3YwGPTM=l?wpMzi5XP^6T5KVk3F@(X5H_ZyIR<0Ox>WiP|M(&BA!;>d="
    b"raz$}LQI66p3D))c@z^sb5V4|ZF)rXb&%V<P2Y=+*C$uKRZ|Q3wz&iq<AuQ$PzghRtVqNLiD>!&{**i*XHdmslv0`t$nvo-g*Hl>"
    b"_96idPlb;U^Drz#KQ@qD;&m=W${EYhK#cs-jn@S!)Hu_#Ue*|@)SQcQf<~Uds2hf)p>6pHDcXw4Rn^}01Ml(cP*m!O4eb6(b18cH"
    b"Nfk`c;Q&~`e+slaLvl!%3CnCHMrIz>D91(y>?O*W^^;Og>y8OlmmMP)uXn!7D&a*)kXMKL1;x&`*rqQN0=G<x?k!jgPEf<w{-rBj"
    b"9xM03B+>B`w2!*4vJU#PoLSC!13_#Ib0VukzaZgraqHa9BCI{Hn&dN~y~!#ZT@4@;m1ybf@U8vs8?xU3=x_~jp>U{EPkUvDY>cOD"
    b"Pqy|~%Kn@yYGpbqp2Fe%??7)No!laJ_8=I4dTGCU44X$u^KF4vk985|OCwj@#z|oF-QLLM+Y&m}4gy7C8_`|CMnKSFC;_%|YpDCg"
    b"APe|A%DD~Z?&o)l$hKrKUi_`K5$1fY@_G0ns6rpv$-ZQJz-^&vFaVjMhZX3GNP|$96F`<tXNP~4MUTVkscRB0deStEa17F1@{MZZ"
    b"u6t?%ismiKycPS|z%x*qo+S3c&ruIlt7EtDp)EZek=2!kAz37GN2k|p6`c)gwOqHoERu-n%}>Hci8X~@Awmg=hT)gbQ&8}u|AxR1"
    b"iy%?2Sld-$;>t;Ib%Ha2698w;dR>SeA;lnv6vhd385lC~xMzPBh!B6O@Xq{7XDri$icW?BTFG7U{MjVuF=@f7EHw~Ztvzwew>3GL"
    b"Ip=@IY*Nd*B5Ou9+6`L4EX~JX5rxl9?=8B}4_$scVd&oPj|l|gnwE&l&a;HIku>^_S}@gJIvDQwHcPmCuiQ(v4}?s+o2hqJyd9qQ"
    b"!>df9zjSij(<Y|SY&sSB^$Bqxq*VnyeDe6-`V#xnrSFN9i`L*lz@3qHKI7Yf+&&B!3#aEkf@h-e(!X-qyz^!d7l>?eK6(NcVBw)!"
    b">#+;9r#}39?{j=5qIWY+@@I;8?8~lIt*Lx5@w@pJU7!FvqQ!-Tug)DvboF#SslfVnDgd*jkeXZ<e@xaB&!(Wa$-uJjNb$%cjbQk)"
    b"b*)26nRI)R9?N>147~PL*&04MuH;*7=VVZlYoG+$eY|F01nPXuSn4aN&+-zm6is;zm(UBxP}MxtC?xJ`yl@vBJw0)4*_4w!nr2&#"
    b"BeeRk;4d&cz}YelgvWbkYzuFP{>1}KBm}l}kRGU^IaZ0yL5%8q5ux#ai@e}9Q#NG9*FZw%JqiBt&@27tE`>U0Hk(p<CmUs+b<>FV"
    b"y_xVRJ_clTS4d{@SyEO2G)Ez|XEl$7FCR5eFL@R6<cD!NU0^6xQ|R$^p^6W%E<Nj}NK*7ni|G4v$h^X3zZ^7}DSa=|Dc%Hd?LmA#"
    b"3X5y-bN8ON$^hFdyM+EENX^?0pQ4-iMaqvAmXS3Ra03-M;n@13xRmMUebAod<dMd&)e1LoSG$-DV3pchg^nr!pXXdgU6nU{qnuDm"
    b"v&)kVXZ?=Ci6bYGK;RqDWL!-6eOkvl<SJH}?YZ6yy1r_(i%D-);{N&UgrzUwh3f;ymT@-ad34)RhjD9c(WJge8JJ`Q@j|)O<V7wv"
    b"&*PqTr<ki>#95KgWCDbf=n*=6n8g4#BKh_nI`GZ`0Y>#u$HMOKd*I|tBQ*8ipuNkdp@);p1|@H%ivu~3>fqJU=N%dz>U?lGz<WRJ"
    b"9>J=%nFm!_NnY$`%LBkv%uWhl#UR=lB2Rf*$-KS-=7X_Q&qKwd0ZKb>8&=29y=tW<IkbnbbRp68xo-UYs1i4fGa=OD4jmfI@khw8"
    b"$3|xj^8x8F=$YHm;bNNrnM}9?%iR%H#oB8DDTtI_3$WvJHgclKj7|#xx`5}V=TsO#UK0LN%s7U@wrq|-y^6ZEqD<oVq6dNr1oTZ_"
    b"l#4Nbm|dYvlaVM|cTN7E-m2WdsmE*We7jk(x>`259^(eYfcp8)jLX6y7=7=QzG~9ZT4X=n0Gtsfa`WS8iA?m<jjG!noeZi2aPc4u"
    b"T|uO?Y__8TgywpJ!B=$$W11}BG>gETaFd1lVJdB~gEToll<e$R7WIGx7f;yM4Co3^Tz*etJFoe9zc+{xHnZRt-INaoP@?;ejH@<#"
    b"?(s6#)^5z2Gv)pvisLrGT8$BT&)X|OgTrhRz4l81WkUqR8{&xgk0agycKBhUnKPEM@tuA=$wA?AX^o#1LFP;92O84tx&5e7n3)kr"
    b"#O23(W6Nch6uiV6MAuyyz5;VU{lUX^3i(Hezp6;Qdx$dRS+3PXF<?e84AXWYRDgEsf$#IkNk2lh@buDray!!Kb*wj?RgAH|zOSs)"
    b"(n@eXX$YV9Wp9Qe_&|FNH<1BTpcmRMm;YIFr*)jCf2j|?A`DaKXoNSLQ37-o_@OEtu;vgzY39r)drRpcQt(f$e9fXMmvpL4e#Fou"
    b"(F<dGn8@qoMKnAZbl1!DF?u~DEZ*y)uYSnt|Gw#C%=F6hV1CD*!rF5{9CZdjFd8-rvw70*yMGjN#2U;pw3Ma<^kP;|ng4-g(+yex"
    b"rue<(bZRwN*MUL@;9MD9_0fq#9HGX|j{5fSYk$kCiZC$i%XzXQe$W0ArpB(XNNqWHK1nX>qSe((VG!TUC`<F6Yoc;$wQSk=T9fk`"
    b"Oj}Mh;`RrggcJozj=kOd-+`Qs<6arIY}J<Ms<;7!1NC<$<MJubDHY9|GTroaR7fiKgy6LBP(m>5P1tk={;8j$GApvxf#2ljNUi!r"
    b"8>C}=e5c3b9~4B2k&aSZjM9F1|A&0`*>|V%42d;0-Y4zbtB~Qz7zvH~#Xwxl|DumwnAo83&<cs!)Yj-)u=2;feR=mJk0Xw}WNe%V"
    b"=|GOdU{(wWd@g-r|NEx##iX<dJxkrXtuPa*a}eW0N*-|GG#&*d%M)tLpeK{Ov6hg1aTi`Qc}ki!SPmUp`~#K)S}SHBk=#H}A7Kxz"
    b"yRN2b1DjU85jJ6Z&cobojem?ggRB@kS42ojXts%CxAaGQlyO-&?XxW6f-BzZFtY0(xWclFf;IYn@OMX1JU3-l(6|QTgybKRf_#s%"
    b"(S`y;&InB7b$<SEz38UcgW(DN&f4g0#8GaK@DDv;edYpDxc?JjKh}msHxl!%hu|YuKcc38lk)QvGSOS0<=1S^mlx3{K4|sqAcp2$"
    b"qs9tnEu^E5T)xkT3P3DIEK)h8T*rsRzPAui>c*hi5!GYg6@51@Uyp)sOczq6$$Oxi0?G=}=gp((ueWW|w3dE*=NgD5*MKv-TgpL#"
    b"5hHfWr(A*7kx?OEtXR|(QjF#TQBl9<i()R7HM)SbyB4~=#_EL93~6;6Wcg_2{IZ_0>?X6+<SQX~^I<4vU!$L=T6b+0=R1u<Q@WEx"
    b"Ku!PX_^mD*Bz;z=6t2j60%1lloX)y#ORHsg-+=#NR%#B(M7y<#FZA5lb(9EAeSMc}v3Ar-?C!i<gV5;5ii;;xsqjrTc&)eq5e+58"
    b"?@7Nyk|HCiTx<iysnG7r>QMIdEwb;pQ5S21BGNH=7%MjJ!za3A+q@X38kL4DU)^`6>u;c<Z{SO0FPz`_Q4n#^I4%CQ#xbZ^<Huwu"
    b"J1^BX#~tjeDKm(h|LRcG-<GX@Fdfy*EiT~CyYTE{k#8bzx7Y17fGTR%Z274cBXK%HQqN3%QTl)YYbTtT8g+;hGXKg_zLSTHr%h%y"
    b"Qu4gA9Yr{YWLR>Lz(1-WzYYtrH13xD;ymLgNIei0{NZEDXl}zofmo#yomKcYL{QzUQWv<VI@c0ya=RTi^Z4x))$zCetoJQUigM50"
    b"%0wuBFE*(xL<W@GojR2IOJe}#9by(m6Ve%Ul`tG2<Y0^`AxvNJ)l5Vz@G4BstVmDUKScXHpNM8HxvYFu@&&a~RRdGFZh9$G%s%jE"
    b"1*YWY($0}>a7fDTe}78NY6D^Ujl<4Aw@P)@_su;+g83c~i7inI<fP6jlVYF38xB-ma)~qHfCEtyVWBn7bmBb1crUACvNbBiQ+39E"
    b"%h9onLQI_2gl0E{3-3lHaBNdiV`}lCX+SRWoy0x5(2_)?gqD{xmrwfM@=)54epRnLQBL3a=Un>w5bzd08ypi>mr)v=%&3}&($D=H"
    b"Qrj8F7Ymz^etp{}q=N^W%NiA>m<h(#NP4rJt~N*_^>UEXeX5#Dhkgx$Fwa*Hqi<qJIigv-#4F~HlubY4&wPrRadn)+B^ldiaEBac"
    b"68mKQmiQI{=8sCClyQdRkXG%UJFb9?nGhQlPjZCcZK#j{MatdH4^!l<HuBICpeISRFnOoxB^trA<Xm&t(hnPK{#F5-9(RscGmA6+"
    b"$_Rj(;UM5;;SOqNSs0RJ81`sa&8V=4YTakHkpq||g3J}>efmf!+j(>dlT_l9$kM$%hP(|;i$9d5Gp*z@ZDGyFWqKl2Xbv|ZemH^&"
    b"`Gb$JYm;~a4a{}ypLWF)RP>duhK34(-cLM-&aW}85<D<xaR`VyfABU^GLxitMQgd64D@1pF}cm5z4>sic?k0X4&m%MVdYfGKbd!D"
    b"3*OHA*6hLL9I+c^q}-R-+KthTO5rwJ>SGJe1KzaAXK(|QSx^bFi}gE^z)20->Yjl=@n5U|0p*!#pK-KZ=>sS@wnXxn&OwT9#>0Q9"
    b"3=IQH>tZEfcBOqpL8s)X#2*ANt{TI<*L4>c<(<su3y7s;IlNKX?~2vS{kv&6QHIMIh-B!}Al)XLk-xF5Ge4O?xYPg(-#Gbz^34|o"
    b"w#E3pPPd?#7}qJk%Vc%&a;Y<{Q-<FHdT{W)YxiksNuA1I0^ZUS08a@MKeWu)+|(WiT{l_#ruRh&1PMxmuAR+9PvO|ccifENkpggb"
    b")R6=b?rtW6yyOBlIDKatR&%@&bT=y-9f5Faag8@cekFmC$EDJnAF|IN7d|+PwH6EFDjvAgIoD$m138h&=>Xf(6w#P~NV+}mYk1Mk"
    b"{ux;%Q8p^CJuDp?0s&G%b#^If{hG*=D^r#pS=KOK_72&Svdu`D8GM%nm0`p7>xfJq=%HG>IqEOoCHbLvm07j=ZHH^NC&^c>t#XIz"
    b"KMEz6riX)SSYTN{7+Tl;bC4X(J?63Qh$5Iyiv?ixzNmIG;wE%Q;@|ZrHcfJ!2bpE7MSi5(-~>c>f%JMbE<$2ziEz8%$y_nuvtqq^"
    b"4ciCaWI-N_jNYqF#0DHH3Ti3_qT_12AL}ru({?MmaZ>Rr#w>u7-LC_H`CHLfM4TBLFD>(=lbc+^g>=o`Q*+ct9rkunqc?C`O&w<c"
    b"g#6T*NZBav)O_I&4b!W;!2!omtUr3|gBC_CR%2uu#uA$&&2*`0(_bOu=XHDxL;$w#>lu+X{S$sdYM{8=%pKT-bQO!PiH6T3H`LXL"
    b"9iaX+;!Ace(N^krlluQNodtdB0`ClafI~28S$**-_?Rq1BrkL4(*>k-EF6hTPir=VT`=8pL`_gj&GvIUZ;)^u^$vZoZk)2MI#2fU"
    b"ERDoJbl<cb#!4&YOZ`k8VCkP}&tNpl`ZqJH#{mQAm_j*A(oRlEcwpKG{@n;lBXtLDZeI@CxE*O7#`4t%vUIM<-QQPzrg5a{4p1dK"
    b"E&5xRx*pdR=+6v8`)CFimMoo-Y!19jRvClKDKl$zo{mJ4iWvcwID*>LPddo7Wy;3T$T+;EG&jQBgDbyE=s5vu>uYTZBkRX}PR*$%"
    b"BSMt<W=dUOOp4)f2%-TfE=-;vw8Bzbty)<fUXUf1j%P!C!vBKrZAY)*T0M+pAJgT>W_EDUWX2>UkbV^^=C1#TEU&uva)*PR<8vJP"
    b"=0bXjV_z_~`bWqoHHaNu<R4j#;o`Z}%gDqL=g$C$I_knU&<&6tZ7FKM$av+Bc#VR8BtUjLSiA1^8G%DntXkQiSw3&)W|W4toA0OK"
    b"1|F2htuv$W&9^Xf;uEj`)VHexoT~lxp$GCr%4OAEtwhe^e8SX!wnIJ{qw1v-dSQ$R)<gjuAjYnr*Cn)E&^URSkd=Ur^db8pklner"
    b"rtJW5eLO%rPCo@Z<elC*^A(2svoNY$MXu&d?H9_CA!*KvlYJJ*Sj@GZvM;-TYRW0uUi=_wd=dp$H(vguB9~!b&0f;ATG@`lN(?yi"
    b"xH<m<i+SN})6FEl1H?8SDO0uVQU8+K$V%CJl+{yB$jP>R?=ZOJjLY+N-tUQ8Eh#KKI6hT3vg(HAlUH9Sb|qGr*eFKpe+t?j_94(W"
    b"S>6t*x9NhXcg`58yQB0nuJ2(3VwTJ+rAZZXcOhMx49*l<q6aRZcKH+lJqcK@(mybj*B%js!kb5y8ecIx4^G%690>2_U<3Z?CJn*("
    b"E+1UV(3&7oj5XJ%>Ml6Va;LQqG`SHvD7QBxZE|h}=VLm+dY*9eap8+PrKK;j*b@I<a`iiRXw)xh;W^}_ufpzh?@=;wnIk$t@dPk%"
    b"9UR@`2mirRNuXE-B0DKz8zwe)zt+1Q$(0M6#9{i-ld3@*JyY0O^r$)qvDyXsTv}3vWvH4%(yX)Vu0N0kgQNo(*}au()@yoE?G9{m"
    b"`#ST_4IG{o4k<_kGvj+?AieFf4E$ElE5|YZA0-21Wfd04WyNIK2!w|aG^8e`T$!+2506=lV==8&EJT<ZCpEl34%}<(J}%<l^AWzl"
    b"#>A|tH_WUqyUI+FDH}mbK?$zpq*Fe_n%vqj1oY$(&0gO8u=Q!x`uW~l^wjeg=nD9;j+rXo2g7RDLqHKwJ;~w-=_LEUIM3DCGX0ev"
    b"OG>ArpKQ^AN{C?rpMt|(^L_tlT-RY@y!I#hw8)SGHav@7mfDS8Hm0?o;R)lc%&ESFgV~|ym#0%xoGeupWLFqkwE~OPoY^tQ?JCh4"
    b"k-!BV@d~=M?kGpqQN8t+iLUgMQSO2PQpHPgS<rOYK`;w9a^z<T1B4GzCD6!5lq-m+o(Z?C2tvb4qm066HL?4-)nd<)^b0Ao?(f~;"
    b"-l&oMXB3e@=ua>%Sbi`_cupe8E9q{_|LTSiN+q)Fr9dZ@EqI!8bNa;NLp@qNQ+<J=y|klVmq0xy8HA{SEHce|U508A8|1qHEX#|v"
    b"T%^h!VU#=FXu-gqM`zbrflgD8<ObF5>R044OmaEt`CDMXP2oTOGWa*a&A2oWRsy|p>ASSzTA4!$x@x{1BRe<Go37wm94XPASVKr+"
    b"+}y8?&A+=;8c7FS<`eJ^-VP~o+UM7(U!VzAEGHr6&oJVRrcVmt=f<q*(Dz09_$9j73d_#g1dg_-UU+3TJRcQ6`6l9ypE%u<67pZf"
    b"1xVpFhvq*0N4qvka%Li)P-omQ$i;}O5$3si0qEld%?ibmevUa$_t#X;s(dH+y&zinl8nK%hO;h{&y9?AyQMtOY6dvy@x#4*vjCQS"
    b"Wj~m-A)@x<XW{x@X`6;WhB0Nh!*Co)CF!Ov`dg8n@X@YP-e5^n6>%1v3<{c9WR%~V17`w!TrJJvc5?;0xHwW1(q3@Ck%~#w{Ow}r"
    b"H?SeK^6O{BlNQ`n^-VHdTkC747?tJ_rV#%rP234!4S!AhrtU|6Ja-DQQFClcf<2p~983u2E*B<CIOV@~xLx)TL5@P?v2{vAzA_)x"
    b"X9}6=CiBzA?`7`gaII_9YcEEO+&?PMUUN(UmjM=Q;+O=?*1ue!(jMJAV?eJ@ll)GSwkIeKn`xSK`TD$lKFrNYkxNtrZd(PaxLty+"
    b"H|BMuV#8ZjL3EXnFr`C@KHoarE;Yl}#qUi5aaZCMEiXRVvLh)@y^`GiR$MMn`ll$%Afetoz3y<N5;Z4z0UJYQkIMCg%6e+SDlv-6"
    b"fIk;@J1J;4JD=wkmLXn<levI+VMLRSJK||S@C?b+9Ky5<f!w)Q515P561dK@?`Q@Ox#tZMVz?(yMGdg~AUhE*7!aRq@AGl4E8+|{"
    b"Vd`U3w$r#eHP6=c#NvSyrcU{RSCd0GJr89JpXmiXz|kWjLuqT$WJ)Lob73f0-)Plyw5W}MEJ}`(4t*Ii>$+Pe)i5jSwN@g`Ji7%*"
    b"XK1GfBKd~QX9H<P^pWpFzgyN7$tyG6a2buwW*Pf{aF}w5T(+=%5*UBo3wax$w8s8;@eHn%CW|Nvsw$vKGD;aQY7e8P9o3kE{0$i&"
    b"dp}1=7`pn|7so-!X3k2Lt_B%(;1!)eU5Y1}d%eGTnVht}BCA?BL4l6#Z;8(w^-7zIC)e&js5Kovyami4>=oRS&r`#ZF^Y+2k%jx&"
    b"MS@*{k(Rjiz{O<7xy<D_f!*ju&Q_IUK)>}#!m-#P{IhE}yN+C&%Dnco90HRbFa*7Lzu1Z1f1Qpcvo<*U4D;Fuo!p)kZ!^ies8*gN"
    b"$?A@!e~dl2uBY;NS6`RtA5T26o0LK2gLgNG{&)DzJ5@^p^L$H`&9p@RGAFjs0O1!fX0|FPZa?peVJ$W3NFQ(_$8*;{91Yr83LC3h"
    b">Zv1rLvY`e@=<Q4fo5gFYX&0eGqzGP5gQbX9*h^b_Q-_fw)gXH5Os!er@n5OUYlTN8I#!o>7po`?B!8nQnkH^-5NR&5CsO;NKJ}{"
    b"ym9q%!RK9E@dV-e{X}kDLb7`fJn<Yx#XzKsUfJNSTmjy?kGon9mag8_V|&(+Z!2=#A-XU!n_J_m8c#iGNx+!FcF)>B#7lnr4xwM<"
    b"7|2%+C2RahnSCvuuBGLxYmSj31W>eSr%?L1Av81Ih46IKsVxJKUS7eZb9#T^3;IJ_GDn<T-YrZ+Mmczd{%M!<sL&mRw%a_b;hZ_F"
    b"VQccW@tq%Q#o-vPSIrCIK)7ff;rFn+p~`2UvXZ6aBAo{*_0|pZuy@Wwynb+T3Sn#Mphsv9+pU;O_%s#P(BLrgL^t{s(MIJl5iVzg"
    b"$yB{UJgl<}c70V2a7u~{oYhB(UNf@5u=r(?xibLU!pg)NgP0%brM>TAlRgM&80qMfJlEuXA&=H-nwCPAZBoVB6Y;D*uAT$r(WTdO"
    b"q3kX2enkuLndm{x@FXeTH~V1&A*S@-dusX$x??P*1&@#$jC1ej!erfvsnnV)uiw9XpiJ>Py@*R!a;+*RW?Q|{JMQ!3Z~lNNfuq>7"
    b")HY6ld>1}9>$s$=x3m96__$|TwpBC$*4F5R!*2kLz=gOR;RdKRZpv`h2n}pZSaWt@n{KP?=x(w{&Cv?%;oi6_IP2$Wg6}!<@0L9x"
    b"PU7p%JEkq_E|jM`Kz#F(e@_tCj0JJn`gg{vACSq!jbZ;`WlNqoi3aD{tlZN~Z|@9jUNlM8RrMZeZZ3V)r5^!56e%RWe#>Sfl&f)("
    b"3Yq->?x2Cb&@`)xIGx4ra;oKiDX;^BA*e<%5M6I`Kw}E$V&77O$*iNuqCMI>@jbR_K)CqY+=dy%lx}<vqUkeu8v6Os0z@B);fy3|"
    b"yA!wT%@Y{QT~{_!At?}<^SGrjii<4gD=Fx&V1s0rvSL2hrRg%Eat#3l>Izt2S#<%|-*@YHPu31mnEb{lR!;~404rd_Bp;97QT7bB"
    b"!(v;QQ+tI3Hx@WhtGtZm`w)KChGHr3&-)so3dn749c#?=JZ1phyx~!#uFO&OIEu*hOO|N7(@X%4(2_upNPO@H;T82fe*+Ldgk`ao"
    b"^2-%%q(bu6)BCemF$s!py|l4PAUIlW{H29#`=FIel-vh}@MmTs{C`d{F4`=C9q`o5sDoe&f*2AxGqSUjw&nA3g5j^ZU!jdU?9`Xk"
    b"giQCT81*0WXDuwyR%DE^lYY^6@^UVAWfJ2fgXR@4(8$Sy-&$1_d@P)n2#>{E^qIZK2{8DUfg3S$aGG!w46sy<!~qlpkkcDooO%ex"
    b"hZ8IfCH5ITaqM~yvJM>Y?C2oiYZ6H#HaPP<A|$;H>*ceX7W8s*yScR4(7s3(4RtQ<b&(@MIqQuNE#6k#aQlS$=Bzj6<CD!lDy%_I"
    b"G^d^*d@N%A7Ml8;E1HVL&)kr-Te{z;LJ)_>Yc0N4V<HZW1=LJ5U?25BHX~9RZ21)pm<vqceH%|%iM~bvioO0@rWpj@s<Z%3n8**L"
    b"I$)8T9!5kD@o}<bB%=bYb|obS*>Lj4N__t>cEV_P!AGx&*&8<!-xyjMti{!Ey1sP>f2v4wfl7f|42<#ofqCib5Q?td8B|o82EDbG"
    b"fN7##FCARkrnoNTN3-Rs4+wJl;dtoHCln4_nqV4uUf=k|C8q9nD)qb#{0%#lnf7vSa6$F(9SSxX;K@@obKQhCFuuw17@+OI7#Xx1"
    b"CP&$vPhWdnAfI>&6pJczH%1=Uv`ujiLyg2sNh0m}ZTeWeHDZ0I>yo7^*Op6rFa&#9IJQ|R+Cj!7$O_pW=^#wRh-dwh1TUPo*44+V"
    b"#lEeuqjh7iT~$#V(ZjHtMzjv4)sTC8w|jGsv#1(tkUf6?L3=nYRaX^+?p*ej)+@=cHk9s8RtkhwU?JR7ai9g_6%J$_?Su4eEOlEr"
    b"fO{_+(fcU!8>STj!<UkCWP!h)YpNgnL*_Eif1)C<v^?m4?FU+pQ*FJ3HH@am&9!mO2|qN-VqXf<bw&(2m&PgyiMp1j?O5t}vNty^"
    b"uuhJ#47qGW+#eGNna?sYp(T-^o2O+l=qe~W<(nc}V5VF(DKT-#*raD+VW`!KdxyyR90ej4>@e3f`*IT+9~r!2Tp|-4GLy~mJpRB;"
    b"YcL0f6DH!F+9qqbIbaye9VI<{R%Q&U31=^87aw4QZ0BCuOQMAQbdy#LCp8aDVXPD}4T}pxw69(+nX!iT7M-I$mmRrby!{~W=scWs"
    b"B>58`ej+ION%jU9iws;eSl`(>db;r-o;oay`z=R&H~8WFl6pe(1w5m?E&cOL7`RRgyH{0pRVpjd9}Ys~AM>uL$Me*6{$Ml4JJ>y3"
    b"Y*jDORK`(A%w`8Pq!~qxNmAPZ?vEKcx?lRI%N!`jB%D9od9br@2R#Od6oy>S+%!}G8Uq2XuGpq4+HI+Ps5Dy?D?w5;eEDLcvxssR"
    b"_w3A@qWE;+c;b$tzTV%2A>zr~7yVx|g+*>prk!5vZ-I2g_aX2h&I5#M8LY@Ne&pO!k%#;NL$KOD2~Rec1N!iAO``TW8SxHEnS$qm"
    b"W^tdf1vHmhsuGhF%`T<^U?r9Wug@8|-Q7hp#umk|DW}1$7e%3KYM>@W;iH7zo}=7RNlyM7R9($SQ-vFXfg$gsle*p5t_YLu3g?wO"
    b"85~+h=~esclWptLDNmbt0ZOtRB%Gkfxq+%IC!;4dK_|%zW?ppPE%aK5M5LUU2(5=I?mzEYY=s$gzNaM>FS^cBk%l+U*EfJ2q+eb?"
    b"Un#2BbM{g_7=Kn&KOgtbY|7eEVV*1fJSpFD8b|l{6~rSv0&zMZ*_uO={~Cw6peIs$tBU-Ae5GyMUB|Du{0~CQc*17Ppe9}4PY0|8"
    b"p8z1%g`MB20vs|c51uJ0`Djn%P@cK2jL@xO19L41o^U1C1zit=R1&NNhWk{CFnB#s!ZS87*o02$WS`;-9&EILtu^?lE?hz!ARAAa"
    b"H$0;Zq=ImZv}EgMMRlFC(4WLq$2kb3xkO>%=VP`<_oHZ6<>##LhR;?mC#aLn=DiDwmj(zLNuH3pM0F7C%bhRgJyogShyT*J_;{K_"
    b"*t-D(W>$b@JK+J;7|Om&l;6p&!|`U;*IYgF&x8Y5kwO~X^IQGBi1<x&e?ESJ!h*@$xJRSrFsNggX~UM^1qz{sP4fo=7Dt4Q=K1NF"
    b"KY`fG=Qg)q%*1);Q3DVEEpXgu6Lc5F2RA(^!tJ*p=<a49>M^|ikhFczhafnzKLRyH$105`dl=PngQh-)N5XME3W(@Af==?LateRW"
    b"6PW~=Mi+Hnx<pjG!tYSyiBvJfJX!+t%aKOo@154)CFQWiHeqonAEad3X{V%-frRv$`e{J~o21WH>lD<fd_b?ks{-0^5I9+>c2fC4"
    b"*r10O->g;q(j^Gi^bU~M5T?+=gG#vFFtVxrOR;-N)>*{^aWr)ds42UEK@o~*uBRI)oW}YWtBDcQa$xM~X+&{@6T(wG|CL6L-r0eD"
    b"u9z0GS2wO^v^b+{u(mBVSa}Aye()nNQXGUo{$)uOJY66Qv~xyOif^|~<dg465WX;c@oyBfd(5BZTE0kQGgK%<Iwf;U3ry#c->H!S"
    b"IPup<xM;@Tq8=AqRih%5>B+<5mG!jhdn3c2r@JZ{{@R{rTPQ*g%X28JVwSB8r>T$vf8`T6h54Ni`nOd|4eAgND}$ftY)}Pr1f$;S"
    b"t1qBlb=g->-2exRy4us+#B>v6h`*p!<j^p#-d4z(;B_t>tWNy9y{l(JZW(HF6*gjdpgBAYNl6!JrdjUHDxVp~s%bB5{cP2yJhnN&"
    b"mMy9tCNhX5-mn%7+IZ6I1ZHL?AzUr-XV107nXo~l^a%|szQTgL)u-N`Y0;Su51u2*onl|mUV!P*N#=~IjiOHyrigKAr5Oy@raJkS"
    b"$_x&hZ7>L7OjXXT4tZJmdSj=hJk72<>Q^3LWAb>ZfS=KlqpfwDHnTl_=IKwy%`sT-V=>H^qaf_YOpN<3=OPmFFX+y`^IrB*WY&%%"
    b"&ANUWsID+r{n;tbdLkT%Jw*ja76M~q83cJY^=6=`>VJlyZBQ`})b~fa;LxntXE?l<&5%XaI;KGm9d8R^FYNVu6#!`(VzFU5Y5w>?"
    b"@Qb7b6&<ZBFUl5i^npy(P3l=^!F0Av2dUoqJanUqg%vZ$j0F7)lEG(I+Q={q2d9{(XI$5k*^JA!3&ZEGL`TP6ih?$Wl!{a_?qkaY"
    b"j(YKlK#SezYPCA+<xoDh8%)>827u*=&@7);(INm|pIn#5^HJBk*=-0_tq32Ts)?08#tP;N$a@kZE0CswCa1ZNdMn}K7Oz_GwEqd|"
    b"nVhtqQf9mk=P=PdsS%U`fAIBNH=dTPAWS_8%JrQVjQalBiEHR&(t#RosT8g2H^^r(k;up~Sn3*-tgvn=sKs3iBwV>j)Ge{<i%cS_"
    b"cXt@<m>AeGz;@c(;EE<1i&icF02b;%T!_;nDypq2KlD5xFtDH?{arfqCjXGv;8;9<DryE}nXdI_)3%NUOS1dfD5?yQ3iC=8l*MD%"
    b"@jHhlr(Fv~eSocCei3c-O8$V-H1@t=eIjB;q9;<bgdq`jy-4c+gl25ndBD?uq_<0k>M(+5wtyKhl{&nkVK!>m3&%;hk4q@K7}m09"
    b"N_`uHS`WXxR9evr0Dc?JFPvY6NuWhsAwzY_=T((Y(Q81{o}D<|oJOF0D)zm>7|aCfe#nSSI<gn@UJaxAJ@mdHpnG~&a<q@HJHRYI"
    b"KEZXD2qIf5rEW^yfGSJ@&vcav{qk)GeNJeTq2l;TRu#t%?yc2mj00m>xx;m?<jYxs2ubXZ<QW_uBU=yd$_l7U^@-4*GDt@4lpxWY"
    b"f|YRDH+0GD_vE|HzNFpe7Z;JE`3id1nWIU(;7+`y&?|Ov<s33~WseJ|4{E$Pve%S*(>y1Lvelb6CePx)NfJk9-6uRL&oA|sg!x2p"
    b"id7L`)Da<NX{BkpF?vS%SHQq|n$?B-aN=l7t*bCoOcN5i;x38aoY?j^YO4ly@B3)*=3MJc()S~fwP52m1`NAVntYZ!-3x?CUf28w"
    b"oWn6plo>2xAR|@bgwn^2|AXVvkZdqKM&aR{iuwi;fr7(HBXbu6T{c;>2X=tedzY^4H07?yY;GQgrt%6#WAtYXu#07f%tI}G)<YwJ"
    b"37@Puv#h1zZNf+6v~G%*84Bxzbf}z%)}6$GVe6ltL4e`3QOKwI@rpCCua|e!9$$QvBhD9`$hyZL-lfI;)PX=SZL?+Voekl3d}5Dr"
    b"O5ffm$%`AqMOrfu@fj|VmFyj;r5UK!ZI2;?A>);q(kZFMd!Cmt0h&1`{`)}?)*JD5!mU3yVz-ZPMq2O^Z`q8CRbO#*HmxQ`P%t@h"
    b"BwvM9B542O9v4UPH_L&nfxs+gChdy_p2`{4*yN9Lp(2@`!R~Mg*;vv_m%KC{z+=_!KHK&#nAmq<9?||U3p79cWAlwKW#?ujXqMeu"
    b"C4VnGLYs>qi=6)HHYm6$*5RF$SmfxHvk{r$WKZ-4`8lTtVLOkzZ*8Seh0FP!-XT{$SQ4bl96B>a+2W)&O~U0Xg5#8OthS8Mo<bs^"
    b"YBw``kg$)^1)Ot(8c2L4j1(Xtsci_l-2UiJxhfQA>v`+%WF>3~&-N6`+kBAjtL^|`N0_;)TwiO1L1+Hr3{iVNP`t?*g~MHu8jF*<"
    b"KZS<7j8-PX)w%xSbs{|iA;v(0jk(xK9AwbejMm++ln^ES)m#$P#;=g1xY`LL-#vbOc0Wk<a>=e5&dG|TT@l#I@P|*J#d>2eCf|9%"
    b"-e4yaW*`97iDvsKHlK1k7zTk=(7Z*A0``b1^+`;=p{f`yCdoR_IlPzqa!1&lF)IuRZYv$EBa`xew&ssExlt|G&$4nmjIySNs+@-C"
    b"!c?Y=)^1$!WeoD5O<JM3^BMH{RKxvj<`zhToaIX7xpk!LXh&4`-BtCzr^`o!eYifVsmy%72>dxQo%?zNYb4(CVVRk{Pqtnkw40nb"
    b"EuXOM=3L80>K$LTr9!@Tv$#erF|z4+`U^=2mh9i_yU-mjDk>(BjPa`}B)3nvw<OA4%jK<y$Udmg9R^cUEHcwjdQdNYdgvA(%e$dz"
    b"6V|ycm)oP{BnBD=mKfAV9at69*1)(kB>R8n9U+hUtm>+WQ>>4CL!}Txsf;04gNz;W)VB4g*`*EhmJFCSHifswRd!D~gs0L6+o+(-"
    b"Uju(=vt3_7(lu;+^Si5YUw{k`fENQ>Gg5?kfxZ~GDKCNS-Tz2nsf_PGF&sHpl~Yh|g1)&7AIuf#FTqQ*`Gq202)|&<;%Th+udQC="
    b"?F??zdi1YALUcdP#Jhvi#@n|(U}RRlO(8H8D2BSd8-C$j@w`ku0@Y(}5mCoI8!n6!d|;%&C$pd2eDYg+R?I#HH6kf1cln*8U)z^!"
    b"5L;JaF-=F=U4l|MP~=6-p9QpOT%q;+<qMNcKJY}}8omg4kHoiXhkgATIEC%j*McRFcVkfNEG*1t;Wz1a(+lY$zU0)#6^?@`aZw1H"
    b";eV5sZ(;tX5|?6)T*)MIJxE!H)BU)zCN!$|{EY3UZ?U(=j%K{;+Ch8!hP%G2vU!BFvk5`$f)(}z0w9MvjxYaymeVJbc<8M5FHk1$"
    b"VZY{kSVBu!CJTc<Zcd+4F})w74qul{{cd#J#8gvt+^>p@7`c~#I9??bWyR98e%~yPLZXH=6(r5}E5B=?$Q?&kn{@LMvBR0;AN)K?"
    b"n7M;HXouedw-z{gBsal2^uJA*|Dly3a-wsyGgx#m_3dg~j)IVUHaBu>t=dGJa;Wd^4hPH|)j=6jeo*Fb*GM=7R<k6Wr{DhGLXMD|"
    b"u)%G3kNhVY1a_QTFXM4<2s>@Skli-Yli3BXIujB4$!s;3X(asaIhW1s6zcbR!oN@7UGE$C`D2JQFK(2+yX>3W-pj@9p9|%f()w6P"
    b"^pKh?5$H9_*#uE)wSHa49hD^Jz=GAU@$beD*sRw_1qvP6(VA=z%EoU~V0G_jw92+TBw%o1KhJC)BfhUH^NsdGy^N+1^LWoig?7j}"
    b"4oU9ZC{_vH{6`Ii4wpu?!GKA?Lq3Ei(61!3$jt8#LB?6sOW*QWf(SV!+*WiE=-E>XFWH-OsvoQ?pyfUCeaWX`%BSs{9S;dPI@^GH"
    b"<6@Hj^3iq$DKn$3<<001v!-jn{c-FmX_RPJ;K-wkXEGaY&|?Gt9WtUH2&X2~D7WTB89&jR8Xu<-(9hB6`Oo$3WL`c8)iK-vtEOs}"
    b"L=;6a=5XSxSymh2ZC$P5rLql^>0bn~?NyKi%z$>n8^_;T!iv;-mkGHI0XDy2NxjQ^4d9N(LeVMbQ?I*O@R!&l;eu+UHY_^_QJwwb"
    b"_~!glTDgZw0|V`0>&<$um`RXt;0e1pOkg6@0UolZhIkEg@WgzPpL!?~!Hf;G9(#v342>BSr%a(C$$}T=TzTjflk7pVxAjSWPbBYY"
    b"Mgv9d1MPIX{jyj<h36v5<=HstKb4ITa57)M`KNHO;c38hQ^|ACzz+Ez+?Df;Jmb3WfLve;{vTO124NkaPl|yMwe`$c=2NheZ#rTK"
    b"h(lHyrINLum&Kpk?=UIIkcvKx%nayrHfQ!x<&*&Zcch7UJDwAiGn<Gdt2dK4`#y%f3wKoF#{%KPGTli@^b&C!o*?6-X-%b1do<r~"
    b"JG!G+sVYVqI{v$D(_<Mn!q52@4av$xuhnsMssi9c7_Z0sd;O(QNJGr?XvH1)voQH_e0?KO0EU$16jDbcVmM9cda;5Fv3G;iJ*PLV"
    b"&#sXa88zghSswq6uI=z~u{BP=L4F=vpMs^B2T_|+Yob1FYEfGBO>XFskEE@Omr^Le%@U3PHfY>IJ`^S5L@~T%ZY8a)frvUyFbfZL"
    b"Ki)hucy6SWdbAd^5pY*TXJW7b$7haaK2S`BwhQ3dd5}ly^_*2p!nK^m!o$`0Yr!{FLZ;~|+^&6zMdN`)AKK!Dh8~O_J^l=x^h-Kh"
    b"hOiF(OfYc>Od)d@c~<0$&|y5T-<#8dW4(sS@&~39B4WT(?DP7nZPvRYCCk8uAX@GuA;lVMzO_~;GR&Sk%t_UV@vJp9Uza3*K@6wF"
    b"hzU!6IFsA|^Tjepd|l{M+yySNRLn>SU8`u`x50O+GEY7n_*?<)!qnM%Kbne-i4nax%2lFxF$OAKXvq=stO7?{l1npi(dwKT+k5+m"
    b"!<0_m32STq8O>qR|3$v7Ygnxtb-nE)s5-(a>HL{-`mt4u_|n(oquRJEU$s**>|{l}Y)^O?+0KylcC|mQC~x&{H#a!WfHbq4n$e~9"
    b"YyD^4P<jb6cvnJG3n@07@~R!P5^ZIC4>J{@DvdNiND@`{7(!d4$|r7W-~mM=_a<W|jxSz8L`l$Dcetzl{ZTzn`x!x0siQ92|CNF`"
    b"N{CaT4k~`%%ag7{BS+ls!6dmK0d!1+6bdvVVCVPuYJ|sX->oqOA7a#`iYiy%gzted)c%Zy{({RZ0jTM>aaG42j{<osy=d0jK~0Bo"
    b"oVRuljSGa#=>NGPERYvnRK&vs2tM>CH?)Y|Io%9G+TbxzaFB9nIr#n1C(yLjn2?C$kYnnXRVdg73p2ea*P&U3^z=yK{fjy?&ndEk"
    b"Ex|O)2fq9NnBZf5Gicw;)*4SVfMq84Pg7sj=Xsrf%e#-?yb8Edjp>S`@jhk+#L$1@<ZStu#U*@i=y8V~r;LQqZBZ|JN-?USQ6P}<"
    b"z?K1nhJm!?h+9!b(QE%zHF+YxLW9uNQvmnfh2l9|{PxGlAPp7n_rGT5xU)W0nH8EKfbc@a&JNTRYta`^WaR3{TDjy*_JXNw;$b^<"
    b"kx)v5w7;L^!ez5*g^x1IFHVnn(xFoP=4$NaGrz=T=x5LvYk3HO?L90qSq&JPSKn#V`yv4?O3MR0w7uG^#j|QSYX6e*ToUN56`L$f"
    b"Zz5TL9mCj}alSld(EHtqZ{uKCx@LdO6PFxn-XTq1eo&RubEI~lGUe<9YrUIl35UeWZHE2#R*eD%?7SpOd<j05fx;!Yymn+<LeCP8"
    b"qZaP0!gw0mreptgJj>sj)a&30Qo&&ZN#QVTEt*RTWUev^s+Wb6V79RUrI4_Y$|0-Hu3?%%W#%#Gg)lqRv5WYc(rLa+qL0}8MCihI"
    b"=rnGH6ht#*>Ty8@LTMe8!#axbT;Fn%AlO}S>lBfa1j;}tVb)awqB%}S3?eEch5Q@tY8xtC`!zQj1;CTSCOUAq-Q~BKD2)ZU-tFZI"
    b"eDzL;WdEk8WyMu08~3h|u)Oexdys&vbLBs5J`J1EZ~{=h1*?o8L!WHEJOr1r&SJ_FaNluiJGbUsr~zsY5uuTp@yuGhfD@K?$$~Uf"
    b"=jpVGXhRYb#9V_tXw2oRo})&&IEn3JoJ2*~z+b@dyg_dwQfDE*DKha2j}(L<zDv}1-N(Hmmtbe-VP!Ts*zJ=NUu7DyolKeBON@E|"
    b"4K?ot8RjfXdC(vB-yGd%m9ezJSisjBA>N!1;qH)-grpuWb7*@9cXb$l2snD2cB3K^G(P(@pd<$wQBXahB7>srZ=WXKUzG*B<t!NZ"
    b"<!)wUVFRuDr!*e~?-CayYkr@MI|HX4fTk!N&s{wRn8pDI<g>i!8&qH!9eWTgG*-s!a7JA*Gj86{|CPB{rVX;@R*OS;Gq;5bLP(cr"
    b"yTgShlD}Wndos^be-3v2C8je{M#y<uu=;V(DPe)CCkEqWo08lUfLGt}F-@F|Q>**gr^E|Vog!GUaaU8$J5P>cTHVq6lP@C)xtm#N"
    b"S-#Q58FNB7wODFNUKwD+#Qg&WBA-zztPs(Uqq&3xnLi<;YD;)^nxXW!<0D9<M@`;p`@*+c^N)N4WuV)QCdE#Mi^4%VQH@&@J|$@1"
    b"ZdoWjHVXM5j5|`TCDM*rD`B|fjc_;znqGR5dvN?MXl4oS!2rFiX-&coWvBEY-r{yB@wHeIWSb8P4U~&J4S+u=9Yy6-DE$i|RYaC9"
    b"DpKuY>v1FDd7BpzZSY`DvkfXc>}FS6Ef5Y4c%Xilws6T@kGyA)Ec=;So+s3WvQiaWNB*98RHXN+@Lj-M!`XyE5dL=GqQ`Z>@s)K_"
    b"$OsLiktkm&0mO-fY9vADZ!#H=-wneyEO4{28SpKoEtNRhC6;~tx=zCg(*tzYTjDHAB8lsCP604?488CJW{m5`YNxWU#%`+}vkr@f"
    b"Wl+NF*!2H6SnuTRz1<+b!mANYvFg7MxkcAt5Tj#0nI#5m1%hI3dLGt{YoHI>06`8Pu2GnuNJmOB{sE8y-pVvbwJ0M5pte{HeFHR>"
    b"ATTI}^UEGk=b!HUb7dC7238uREqy!%LLO{JtvNmhSQdx%GKe)_pnd{-vp#ORCx1)U<4J*w3V6jpf;A0rHB#u$%n{$@sQ7qc#$2Q~"
    b"x#MUi`C!m9kb_H8Ej_HVl&T%Y<0Fs_0s$>u>YV#<H<lrxOeOO>0BPD{7iyRkAf@t=!1YGB`-m;Xora*X0g(S7(Ob-C?g>dX47-T8"
    b"xRVY}R2^x7Fv=>B9o*Bh8UdRCY3Ln7+8P3}vj@hCIp!9)75zZ?gUi{%gaPqAJn>iM%trmCT4mhY1c247qUs-DC4mn$H`Gm{m&>%N"
    b"4qv6DH5X{vA(WGRvU=+}(%kXX6?iAx!#cXKe^k`q`MnO658Zh%$5r)KwJ2TO4BQ#xQ@S0K;U(Tq>=+KJyPz;~mXg0qYR5L0i?kU0"
    b"0<gaJ*lSo_zt-zr8|)GhE3Ca~#7pyRL<iKZ03MqzFLTVuw5$ntKtPuiSikh;CZ+UPq>ZI8or{S7_7A^f1*6b%eM|SlTB0X89X{<s"
    b"_MW4t&fYA2Ii6><1Nfmo^#$Bt;KJZkU+IaCtZa#1px}U5d@dwBTV+QR^)}PW<E+Cg28CIAYxP;2Raei(N%{VUmNq69Ko9=~)Lol~"
    b"FNZTto8Huaz4S{R^Z9=NH8<6C3-Rh9^JoYxt5cOMSzZrO*x}DCN-NG%bh0eRe=xRKx#5Tz;kA1v<`0cdI5=Vw&0CQBVsDa<oNw~T"
    b"R$%QjG_bD@PprmT827;Suu-R{89QdQyAw^WjnrgYP&LU^w$3dEw1I~Ediw|O=*aY#q=YjvpYu>6^=Tv?sD4_$?X<Ba30$YiP;>jc"
    b"cRdtZ6D${FHl<NN&Kc8onLyONLfU6z-p9P{r71WYNrdsV+?4J?3jLXFBrvch#73vm_epC*A7InD)<l;koKDlgbGG^Qr=|M+HTlk="
    b")Pg(rZI_R<CTz$Rj7?B@uF9)_6tm2uA1#jD+s)XK)P&cKYo>y}9H781!JK<RHU%)7vfvJqRx)nzoL8loc=AxTZGu1=@d+?FR%&F}"
    b"CsjGKKO2De8W6&9MxWs!B!BS_#1ecoT8=ZWxBE1xPkj}yXMfz<9cz))*G3cN2xD2Y$G=Hcs1`AOM3^sT_A{Xy&R12oG2tk1avUoz"
    b">il3g1?;e>_|O}&)h_-97KWejY0!trr`PPhuui<K87XKYjmAO}(lPK}5`8}O_DxrSy(R)IVJg`zEOY+6lTcgjhzzOsO-Mu@cT?HJ"
    b"T#0Z6s#DWy2uArMEs}=aCrI4<yE}Pnq3k$tD6K`*8lKW&8=@G{N-R<;_Wy&PhatF9k_d3x5HYo%F)wI55Pd0Zw^k2nXwEs6wcc^a"
    b"pkV!zfa}tXOiwPbQ)M81cj`vO90Y(=G^G2lQCUbDjrzM-ECu%}#kJnx<mQMA*qP7hUu1%{Bo*%e{D!nKo9sZ9P#u$xa|M&>hdu0J"
    b"pbcAOTMFgmY7cZL*+#LcFZAU{7;_7pH0hV>cwXqvHA8!e3Kwhx=_hbu9?nxtON2EVDu`;`H4xYAgIOm?uyuA5_nO{Nx+xWFO=T@`"
    b"5FuhgG4A%ulVbvudwM7x0E&#AnJ?Ndq=f#OKUo2(XbHOpYt{gVE`lGBTR4X2prs;#<4#`=m{t^Fup#BHvJLM$snvMZX(d?xX+-iK"
    b"gHW4q#8J##$({K4D8@Uugdn|JItzL1-*^fD8_kgmJ{E};G<9seBbH~tM*Vn(XLwj0NtqC%j<bF;4i1e&T4pum+e0s#`YtL|SV8Wh"
    b"Rw62P+IG|1;yvB$+psCE6ey{5Ro(ebM~hW@M3{(mrc-D!Cyjt{qnL$Riito38|?lfhr}N@QAb79#4Ib1U+42w>(ExYUvSHh`sQ$$"
    b"x<bvNV3?nEw6n8UbJt?jiHXeI?0I&HMvyz4+6Hhf#`N{UZBF-H$r?p9Z4!pv17t)WVD}CPD5sOD2IQk#IJiKO73BDfE%=beeN#7#"
    b"10HFPP{Vu&G@?u|ss|68qQCikmct%fzi)pDf$IxZBZwg+z!qCEFmSSMZ{*P%-paq*(-d@YA^Y3i=cSG4X!KMU-KNRd9iW{*B}XA)"
    b"-x5VD5>BP52J9zlMobw)_sPr7y`U~A|8*C!UAW-ipoV%2j5527KKlT|8=UwGG@`x^$;0^Fnicr7KFIPNjD~0XX$n`rv-j<K{`>}u"
    b"@O=aH9X11ZSNT@Rd(?LjG$~7lz?zE`konG^H8&75S80p|k#(Ezk9b2@)zCOn$9RuJ&C9E>lgtlWcar%r!4H?C*ZyQK1W@@`v#YHg"
    b"Vhk1yLxoKmKQ36F{ikw}Lhx5KfPCx2#kV#wNnJlK?HB|8Q(>mixi55;i2u*dah*QKq74sf6$Cog0g8abhq-^X{Zm-Lf<yUZca&C+"
    b"%@zYyExN7$I<5^haCIX~rVmQsU?Rp{$=P{3@ULKU>|l*y*jiX`E3KBg2{{puxx3hxo1zEi_S*8YY((VSfwKJ2Wf=!XZM1K&1;u-a"
    b"%QADlZ>YV(vw$$BW&#Aep(Wb*i7-pHWl#)N>bV+$g(u^aJw~&jV``9ABGi+ll8w|Cp<g7J$>|(%+ItJb4m*U$C6TMtnI};PMH7vD"
    b"8JQTQG7SRzaG<C2GvR_NPb`<pmkeuN($>sx+*#tW;v3vEGXcy7nGQAou60Yv^_)unL~A-Uha~hT{FYGpZ}7(BD}O8a&w!7QjZ|W}"
    b"h-OHV3<zal;6LlHi6pVUN!BEvBE5~k8byHe0wfj^^h`29cP&lIdMfOCD^k*S9XZk-Hula8{4R~yAsxkY<nT6MmR(ijkKYbLj($Wa"
    b"GT$NqURHjNFi>Ma4WZ>XRG=q=hQPdZLesy(DHfw<b;lmLf!R&o72-N{&>N53EiB;wP!L*XPC}P~M@DIADK4#w6)qYp0rPLRvM*1b"
    b"Os&=rxDw&g*Gc<FgPrwIbae`&8}koXSiOr(Z&j>`Uy8uZPk)GuKDSb-y(30OAVzEPTTTzc+0OMr?_$HUXBNxCKSrP4NwEE~^PhOh"
    b"No3RSk2Rp-B}MJp=ZT(g;99>G)Bn^JLMzc;dl><djv|}%x$%!>GpP@`8b1)Ya|EnFfZq4xEMpyHp+&RnbcinffD`rwk2x?_`^bIO"
    b"gi5{Js^Va@97XAOD}9)5vxNp@!9t+fWpJmJq9J^<xU;OIx`1@zOq2-C!hs&a1@;Q_6osK#3!T%e*kYXn-G?LjV&UDfT2|~}L%*Vu"
    b"BkRz7!M*>1HnOVeyW}H(3@;+`P)`BHm`l416=Wl3gauT&yDba^ZCMbfWJ$1gdb8l^f@a~<au&q<f&HIWrFEI}<^WW7Q*-gtCaF|C"
    b"btw<$);`KUoTED43^4IEA1N}!>K*IpF^mgKsHXRjp^9Mc!H`a8DE(koGQDoDPa`Oautf{mF{dj%HjO^!yb<6fRh?`sp+t$gVSKP+"
    b"s8Sg0<QXQK4jbmE)M%49fwvQ^uwX&|-r=!k5$6?E)U>=2m?{p>ZCiHBLziqf!=uqyOiiV^1wzSq;ItD?nKb>^X&AlkQ+z{Q2ZqQr"
    b"W+S8(3W31G;klIcIwOKHN2_J}7_50EQ43TkLAZ9B4Mu;sj$lZNlfbNZ)Q)$J`*2E5sW3dWf_UU6%_00We!dCq8kr32f?3-8(1nwM"
    b"CUU9j<!(D#6hT3xit`vjATF9y%`UMVIm*j){?#k5M)6k-sn04|gk`jElI%A6^-PH0-YcVZ?*KHU40bh_0-<+%D&&ALSU46wI<aBu"
    b")fJs}rM|0Vhy6BIK!U@QZUYLlRAiZj!$zzhX#ESn3A*w9!pto_5yIHc8$kKrQ0G;usoDGRmtKvtKBvEc<Bi4b3|ug`qivaST?4M4"
    b"5iBK7!6B!WgnpqK;V-ikrplnS147vuX&UmZg%WB2F)p@IU<>0ea8^piBX_?vwY@hbSaE@++oRJ;#Roi6eluH*rC-EAV0a8KA-&lw"
    b"syhflq9f5rmm&mmdDgEXYM?H*FprYNWbyv{KNK!!<k2KjNhwX>OElzP#g>`4vq=FlFW`>5FuPe{S;ErCTva2oH9D{$2T{0Bxs>uV"
    b"CpD9Pl|cm96Hn;=(cl*ZXg=CoFV#_|SB`p8nB>x@RuJgJ$#ABN+L{wyLAzghwaVk=+xPw$s5Z4=qzQekeab@kpssuy%T!VH1?i*<"
    b"Ne=Zkl{d2Fyqd!D=%f&a0EsluP<#la)H}4BgtX5o@$Z9)S2Ofsr}x+1bzWQ4>7kC?IW$DhPhS{|-Ja)_(`}GT+yb{{vaWs?$c-<="
    b"I>~+jjDm+vbmj9D_1SG%NNDU`)JhfU!&|Ukm90l!zu1IIdN^0w=ibrh>6g_ozrHsDO3R%nAsnhFnnG}4kTuhC>c_6UE^C3rQj^|X"
    b"SV@QIpbelU(*?MA{fud#zU=$-vIZkYr)4dxvGlT-;7El)M4@3AyEpx*;i55Qu_{G0<mUK#-#-(MKUdHR!Rqd@d><W!lgMNs3w8(0"
    b"qjX8V3Ee$?Xm|E6IFgfdi3nM2#vph?dZfT0{Dh+!tdXEvOKDj3F9=w)#yoyL><T&*a_+4a;9NU6cj>v1UV=(~3P1#x*Q2|#Ve+%X"
    b"fCt*SCM#3+8~aOcaD(+Z4z}v6=%atkNPJ1)wyO=AN7v|t73)Ac2Y=|R?H;)y{otBkHN-Zwbt=b$S&-ijm~5<5wyjn^;qUqBVNG|X"
    b"srA~#6nqoNH(P}*K~Sb7Iep!se|{h4)%5@IWzfcCZe!jlU;lmT4D_@ue_X?Vcn*Pm==!Aew=8L6%bfc`W*{B;6~!Ge%Se%jP(q=;"
    b"-)q=c+J$J0HbDS0GAj+cWQ;8yqs>bcxyfcF4yk?<BDCimM;q)RdPs>;{{{EkMmE9&gN1~e1Xu(^xN<8z@u@Y_k6{e_BJMt{nf=dj"
    b"@f&e578k*X18hwp?oS;~XjkkOb?wVhygP0aEC~U<)vH|Q{etPrT+r41dB7F~>5V>B$0>6o%`IX#+8t~<Bsx*3YFzVl?rCIPNo3{}"
    b"ekTf&Yo@5kN(`g)cjS)&b|dEl1oDoY-2^-7G6P1_nsoZkcXxL@vU7h!u+@lRlULpIXmFO+D$*0XANKrWa=HTv%Jg~z=GkjCEZI0;"
    b"Kyz1MgLikY*{n+ygXB|10Hr)g%~K~_23#JLVi#2;lzIgBSIBknd)K&Wp+$_LZ%rW&vFV<kcCXW0bu;E^EJ$<!#G{nULyAIi-~N?c"
    b"<uQYN3=WuB<<BQck^J?1rSLR&1}GzX6#6OrYv+>&%^MmJAFf^Jb|9x@Isf%jDs}Ta`yuRI>$-@%L9G`2YbAYq;t&5&HOQ>)wSWH|"
    b"1)F#L?i5EpDVrC<V-XK4@`(QY>UPSZKT=%8r1wK6cr0;)Bm*xRv^EX3zo=sPN+5+%3Ne-(V#R;G39YYxNI@#)4Afd@S+-00$yOsL"
    b"$;p(7cz0;>@fo{aHr|BhXsF*vGNJZiBz4UR=4T<b9zShz1W!*wlz?IZWOYPZZjg>#(!*PRf*MLFcL<PJ_vgXOWI~RpO_9pMW0(r#"
    b"oo$)dfXnjH?nnbKT9Z~FHOb)kJMOvfBW`PD<CE_HG$UUJBPwB{8-r<OrPA`IgLwV&TsT0z>DVS<i>NHG{M!B&v$=OSxqICR+sjNK"
    b"_r!Zb|Ic4htk*qD-Z@K9)0Yl9c=S8kDjmkqqo;Q1uFlO@?zw(get{DbaTTgvF#NBD(NvBQANZ7cw5V=W1_(HY(v1Y>UlG!eS-NwW"
    b"y0tJUxQlx3i5W5;ml2L~Tx<r#BFNA42}@#3;O-)1?UmW<j`wsAuOd}T^lc!5CA2b!{!FYalc)Djl`@R}-qc9}FsKl!`Cw>Bp;%TY"
    b"=RwYDR~YQf9Ta|t3ScFFOX!(|d}+sE23^!nsjZRnp1{`~;;5x%YEsDf#=uGhBgB9Kk@I=>(qnZsAKbgWpA}XtLY;QtPNX@J@4KXZ"
    b"H0+lrEE_9{Gt%MahWI1WlDs%cflIFvXop!s+iYN>lKKeYg@3t2crjGBx%1B^$DE!+tUf2YO}poOaynep)~x1n&PrESp#qtB@u`m8"
    b"eyiga^Gr7-vE<3I=TAM7pKm9r!iXfb6P4sV>QMA49w|WuYO!>4aGinbc(5k2&;8R;NHG=!>8<{T7`Wly@AGZdQTY%Z1w9}Wp&<3z"
    b"+q4+Ux?W!b0S951`-mO05xB>6e1=J)j9En1Yr_#~<wrD=!$1Zt{ic|^FM$4JI7#D6L`Z+wQq?2_7_zDNk^+E=nmmdVluEA>n+jl`"
    b"by`|P8k$V|H?f*i^Wt+d-`gHR*kb^;nG1!Q#6icjRYi8a58#~oiQB@H4h=^E#3$<vG^4VM8{tZ0s0XmDL}l0tPSW&|dJ9ewmcE)T"
    b"YVo3-&dT6bjMAFa&9e9Qbfa2D+)U~y`cT_KjRwEvc`7|9$7IAAM3M4&8m^igX0O}hN{=RXERdy18sanY`!&#P@G|d*wonNcW?VpJ"
    b"?Ece*;ZzGvt3G)}DVK+~cvm5Qn}y+l?nPU1K9w`u`jZX0u!Q&p;5gpX`1Lj@lhKqZaWhfTUn(%);(|ii!Tq|=uUiltb-|vNIvP7*"
    b"t5FU`*8{LSNiAEf-KBb{jjJrclt-2q<0e#*rNiz`H2W4IFY0ZS0Qu782lU3suyTUoegc44Yt=E{fbsnV?KvEHe-lKA&!XK*6quy8"
    b"25#jru2<WT8X<`c(_DrY)l8jD)9+4`2&|RYs?&{MM&A`Sn^pL#nWk4LZ=MO0Bt%U!N6RXNIZm19&8Elbq-pdi$fk{(3*?)&wu6RV"
    b"=q*UikhmNZC;;3oMhvXG(t|M<Qn0sGXDtUUwEd5Xl;%L6yaQFLVS51hUTgv>-{dR9Z|Xo&KplEFu09`se}76itqXcq^IWQ)cwo2C"
    b"19<q^9=rGf0N&Qohy;W{vm)gqy&ycv5JvZNkP4LJ-Hg}75G`0zrP<ec@WwDD!1**QQU<siug1RT+HM~U{egr0znaY={}61S!e+Jh"
    b"@i}#~ahSw2Zcflk#IUj}SE5Hb1>(WBBSH3&<W@2IWAM>!KvW<myqs`;Egek4oo%=}v|^0HALrG0fhR>8$!yrPic-%If2iz&7MSPC"
    b"F~T?F*OQxJ$PzOK>o?b{IJT9JNaYGwFj947G$01C8zbLhY(;LImJl^8Yhu&Ba*czatj}N2DQ6>l_{#N(eGMK5-0i%}1_+Z{-u^ps"
    b"R+3A@-78%`|I&iWDJ^;2nUd_)5{t6n36jWt=_f-60WI6%1)UE%&oX~Dl^(m)dkjK-#}iafYQ9jJ>8ZFk^}&hRk;0y1u{r%jb4l~r"
    b"4SPV0JKQAEw;x?H+LaVW<jw|zyA`%*P-j~>-`*VlPj@jytIDSHHX^SP)~Q=69O?kMjyg<#L`%W<6+7VQYcS?Iaz+}`I;nu0?@EAA"
    b"BTgo%GC#%K&p&504q;4>J=Ig{dEy`DPwjD(x2c95(Uz*&eP1_?FN5GCE;K5DsG?&Mb|MWuGu5$UFd#meKEF01W9@O;y|~0MoeWkE"
    b"+LjQBnvp2SW{h?LYertl$>jr>33oWvLv=u~IeyUjS$>!=97`2C(Cwx>ro6K<$$ljg&iV^jRN6^YRLCny)+TgA>nhdrC~Rv6-uR{f"
    b"<?mn?cgG7pxIa>?&PsrCx}@6=id#Q5<ccXQtrNbThGE}`I_zfo>a&9y*#xmdcQQ)d4az$ry2K(tIt-`o9fi${k;ETY5Dqb>hbLwM"
    b"uk^`cQ_*^`RV<Z98Rf8CaRc1?0Yf#5<609wRxLov^gO+W_VV~A+-ncx-&A-||Fda4b6kQ<5PAJjc|izG>yU@UIK&mv`SCzD{{#}*"
    b"#^ouLu~u#JLDZ&9TjAH`AwJUNtIS2km6e}?P1v$f@1H+aly3HOQ-|HaDkR;1u>CLk&#~PgoGGyCN2hTSZny}`J{o@?GxZIs0?}lX"
    b"`WwixCA+4NLv_C5Z&Ykv6<)v5iPJzbl3B?-FRz6s$;3izm%R?M9Y(B-Y(TbAsl_sX%5tl{z8hD!&P3)iMDwaMviK9Rm0j3sZ8o+N"
    b"UbdkkNzM@8bc$R<$RG8fD9yMBnAt>hti+_{qT+VU-%b+a&CD^JjW!)<yt@iEHJx*wxr#z}{+MWiamjbi(Ra+XfV$_YXG(OKsMf>h"
    b"26XT~seT%Af9>CNGWT5EW`1dw!f<l|lDa+;45HIq{yGGa1D;8dj~jhg{o9hikrFqB@|vbh$^C>t(4o7_pa^OEE@OMb1qwGCgKcbE"
    b"-~4~bST9yt(D*Z*c6UL4OJNa08!ns+q*IK3*bV=rZS1t}Th1ge0s$a7G3?~F=Ty3*$9n>%Xxk%ePSs*b_j^fEo+Tfe5;nk~g9TgV"
    b"8%3hA<^!KXbKcq)S=>=zi++sTjzW>Y&R>N_RBz@7#M2f9(BS8><3xL44T3h0SkIqKlL_GY!JGRMcH|TkBPcX&i;sGqleBRy@XnlG"
    b"ruGcxvRvjX3hurVn=FZH6EmoO?%$b<Pt-#G_YQ#s&Ppt@IqVRL1~N(6HK`yt&#{R^`%nzW7$4u2?RQUCr72MZiYOCQp9B{TL0k*v"
    b"!BU4D>|CZW<+iQM;Q2y0)#q7TT)KvE&;$KHtBBJjGG9?}9>PLw%-Q2rO?fsWsv5xH+0}kq=Tlf+GhK-!<v2=Eh!Cpk+~L?wVxa{k"
    b")!QR5vq)b;dEy55p#0^YFoVL5Uo>jraWWL!n?;I9qnqz5R}ISpfkMi`dONq9j@AJ8g*_x0$?V0*48NUp(~w7{#wPu^!PRrR6emW@"
    b"A=Mo>4G%m+zwKp-<qpFu@}wB)%id)US#NnyF~`DAgiz*rT-cH-MWdRoOL!Z>LUB?+Y3o8`y+r+9FEi|d$;$kbSr7zYW1j%bh=;Gf"
    b";<1e_S(WRR<$4rGXfZNeABXJ9xbIP#ZJ5|lynU`-Y#&-b>+e8~H(R*sa7i&l-f57O3w<wa-cSWEeq}KT5vtmA9Qc<2L3Rn)B!T71"
    b"a%p=uspMme(RRe!C+ljS1+>^OlKRTwDqp7b+ib>z={k7mNK!gf_CN1NoF`9{C}z$lOd*?jR0$7`_WWou+9mEjOnGfXiOm|6-b5(Z"
    b"4nmzB>aYZXnUAyDYQ2xGEhgav1Ii8o<Aa(93Y#7p<nlp{3!Q)}as#Cgb^hFNW1!|X+rDPXawKOT@q-!tNjGmetC0c|4H#F7I;rxa"
    b"{v~k%S-c_HN!9yovDxrMrs`FuYsN?0p88Mia#<m{e&IH2jq!XE)u)?TTTX?8RFup3vp6bu+N2GT_#?^CmRnZ8ebV_$2Z}w^Y#u7l"
    b"{|DN1Nyf?ck#3krF{l_!_#f#UMepW?9cX`Xq0F_xjSQxmf3e8Xsl(MiF9TMNqtO`go%6gZg<cDF5H>O>pDqmbg75>=A-FHnSU62="
    b"6>B!Nu6P^g0M6oZ{@41MD*;%PmA%Zm!|Oj2@5HPFm#AK?vKX#1ynweoqT4BHL}<HcZoI}=HJ0JFj4C}1m}P8*Yuz7Dz7Fb?#p8h!"
    b"v-98oOc7CGB4banfn~gg`ok4_M`c20=*G;NOp)R%cF^#I^hubmRISY74dsNGGGC1D3y4fgJMrW)*-Mkzj1R^CU2@Wlij@ki!@pg|"
    b"QeDG0Qt-#FiMJy{z$};+@Ol>OR^Nl}U~A#a=eSz8jni_dz&tVc(%A}fmZ`}oT8te(Ff2M_W|7=TB|!d~jYW^sKx~?IOoq#9X2I3>"
    b"C!bx`Ajpm^3eoT+4Cm=TOJP8Rd?GvfKn6w+KM{v`A8eB@lfw!!A+MFs04iYKpRFr^Z!diTe?Caf0sWB?avB%{b_G%QiLz)6)9fy5"
    b"J3O++zpJ!oIK2)Ov?f2^=96GID1RT|4bUaA1mwWoU!$TiV>$ieYApu~uaUHdiECYH1KvdwV^|pVU5ucI31Dp-!90h^(lY!bo|)NC"
    b"41rX5PSm9xsnVAc4a!E$T;tUX^WXFE<xQ1@spiiBh5`agcenN`AgQbQpC0N>66641g(u#mPhN4Q#Q}6v19EI2@1+mSJ~384xu0ca"
    b"Fx~w{yKIq=v}2UbQXIo>1?2{Q6Xx*a+V<d+ETnIwt<W34z_~%p8V(ZDpOCVWS5->W?6XhCL4*bP*~C|3=UHs2$N5rE4tZu#VHU;)"
    b"H_(PH<_}wk)!gv`tzj65vf8wEt6~@POA}q9+{7o7_#2mE`_(l>j%b`whQwKH6j-(LKKNKW`neQk;54~qL0Q+8xtHiV$(cbjG8xWH"
    b"K}f!2;X#bfQ8wa+d`qm8y1_|qI>KOhvTNh+Q&`_yH$u16n)I+w1+!z^EA>K6n)%RE{<XHiA9<I3DkcgUx2s`)-KM8}b=f@s8_1qO"
    b"*bKT4)TPQ&yL41kq43=FL+yH!b&0s-P}deQy+h;J?D-heAeRgjwyQb{k~nl6&nM3&(V-?0oW`3Zo+!S1$;ukRv|^%3Hb7ePAR(8O"
    b"V4Mdu8Tn{Gh^@jOt5YT2ZLCps@s3C0X;`-vdUDI^C$hFQz$%I7b&!_sP1n){5__0c3h(&#>uR3eXo{nI`SjSzC%CKsgCBZKZk7!6"
    b"bx#I?)OkDe3@aw>1D7UES90fe@m;BA;FL$3X0QK;4klchm#KWfWLaASw*MC31j!Efi_yZu(3Z|Hh>DBS@7f=9Lp_FqDpvY-`cZh^"
    b"X#v>W<MKf|-|GaO<!u_#QV+ZqS#snX&@7o=#tuA;TBV-Y=fs&Nr1ac}0H0{^e>1pIsKm}aNEiDGbXVzN*bdpm(R5hTP|EkGhC;*a"
    b">0J;*pUd~UF-sbwZ2z_|E-ujW5%rNF7B`^Fsze94DorwN9%P<h0F~gKNSG=Tw&%q@e<YL|R3Y#CxD?5}P*v1Kn$>J1*mIlDac^&("
    b"AtcKW=->fxV+C2HtPj9H-1?TCK$%z@le)C27-(pmP=5bh-~@Ww_$i|Xe~yh-{=YtJ5Zu%~RsEy%`1OfK57|TQw!n@@mxcSWcO0K)"
    b"n)v_V@uRclb4)>y@)B4jf&=t3s<J6WMhSePw%ep1JO#{W^x`&p%Z2`!kN0mR3!^VBa?-Z+)2Ag16O!r9O^C;bb8Lu>rIUV0XKmY!"
    b"O<U)}!p8(y4(dC41`_6}jO;^qB4|jW77Rvd)bB=anl8`61w}icO#VS(nL!f;@Wd=<_Sewr0&78oksLVwB@?sH%CY!)_A}4I(4ZOp"
    b"39+fQzb}=NKAYFvBpyCFrsLz-lg=vWrSM~Q)xF^}VRZ}^hHkhVk#04pal6D+)*XC71xW7<fSPqr$aJ80G0crN7DN+BoAxD|i#~J<"
    b"Ik!%F?N^NVW)p6CHF>d4P%Tc6Pzoj)xaXfhu$yt@XLRy<&FB;+jC$?G590z@U3pZ7(f3I{k!C_xczI?bNW*fWvPPyudXw|0NZfiV"
    b"R}h?Z@7>N<aDO=DyTFSy>kkW?4PQm>+8qY-U?{^S`zM-UXj{btlV+U{pMO}fGDzl4;Xz#g`e{e<%f+}9ft9(+WXfVy{N9whbD@tc"
    b"A+6z`lU_aOwo%koR%4-G|60QrkKK)jUFDYy$G<a>56=W8>xI<!Ra$spP9?!@?V~QNTb!}jU@40QxMr;pqBZy?O8P1C9022QFCE-m"
    b"?0(y>O$ug&66@vUEsfE>S`piZ42QtF(W1rF3VdH;syb>ECwsCC38^aJUP;vpI@<fXB~FiEpcwxjj$*L(up)3#Kxc@SJ^O}e4kaLp"
    b")b8~&{Tgn_xouKw5q9dU+3~LKC^=8;PSlh$8wzTP2i<1pjKaG@T|7)VA^c0>elX8h^usAtk*S<=382n~Vs`|mI9!j;t!qdj1jcx-"
    b"tHf`CO6_<YZlRL4nA@<iUz@U?+2DB^rKh#7Q<`~bu+?L}+^(W}p4DLmI`wl03ErJi7@FC>ogrW-m^4E4!-v$CvvV)Zn@uO*e>OrA"
    b"FI|-F;D4GnXwX5;Z&9u&L(xNOR6j`SJhC-5-dI}vDAwBvpy_^2@cz!7>FfcJdno6Lsq_G2;O?8-$j;KBx|ETYczu%_m870vb7tQm"
    b"A*%lf#`8LRhDLi*mU=4)<tO}{w~DcPhgSO-9J>UoF?q#!Lk<x@Pc*eE@+9jjDw7U(4Jc8v{wf<^wI&~dID`LPMlL8+r_eO*>~c@i"
    b"iJrnn!3{oqNd4R(@DTq$ch?oFs5k*4Ej8n?_yj)G^4#Iy-7}4m6kT!a4b*IEQYad{upz<xYkn6Xa<7){9}CDBHGGw|B<8dLrXp>I"
    b"4D1eF*$!Syqy>NHP;Deer!qK26|NtqiMs|<P9;K}{d~_~RvJOZk*E=dALEvl+2f_@3b?$CGd~-SBBdk{D5f?WS=fQ`MgjuKdW35n"
    b"o~HRr7$Xt!u3{Wq<w?&wzr+<Bia-N!^L=ByCxg@(-EY^xLAQ59{(jmH_9*%{9~?EBDC$@U&L?KdZ#)XWH+s_x6x>EGK6$a}yl3cU"
    b"%l#&a&unWubgKr1Dyt=5k@F1^el5F;9&v{o-8f2ZC<}Yv;<59+>9VPP0B>NnqR_#iZ&Xd6P+bEpg5|F4iZmM#wfg^z)IY8DNa@QY"
    b"aLnBJwJ+rB{e^PzyRwv$7t3*=%8MXW7urGLlMBGY#nz&^)DnmjTX{T3Qmpb0-{5Q(igotr@9ILXCD_5_(>qGtH6J7OdqU`{=kRbC"
    b"E49P`S=yc<)%rtGWo|BiWo^;|xA`jhcIA!kl>aXJ1d(UB0}KoJT;p1)Md-aHG)c6VfzG}q{yYL%**{Drh#^L)&>M|PW7}KAkn6a~"
    b"Wb>y&Hzr+X3>XYw8n{|(Z{C&$z<ihWM6eT_1d%41+H{CGx@z8$gFl!X{3OBGO8%O0kU7{ohcu*{o1x)oUNT6}4(fN;q79!<(iF=H"
    b"ZG%)V(PD6&qk~^0o~Ww}CtII&?1O@Ukq->es`?wU$dFn@BX}6AB~AX)EQ80S!i~UKnGd&CaCuB~tA9ldS<;n9n(nLC;5s1VgRW{="
    b"G#?jt{#8^!c!6m)azODyX#OAWf_VdSv!T%V?a$Pw*i`4A)RDgb?(!PfowX3w)tQs(uFkK&4}Z)LtV6GjRq_{vMynFY*KJ)opJ|Yo"
    b"dB(EDUMKH5(s>7_zXx}l-*uO$BOlTEu619|h-7P3w9=?M;RwEf3m88if<Wjy#ONJ|cuDoBEAL0dGMH*DWcOt2yUa>1pOB@nAMt&o"
    b"1<M0JQ7|O*9mIXXYn_SFIrR25z?Jzr+cGfBsy@qNR4up&e|c2td4qMhn6>>gHf%jo5J~@8g{#Bo(@!mzj;2pCdeL<#d3;jZJkF`x"
    b"hvMOoOki#s5TJ!qOl&|vAfF<iMf<x`2r#yi7*kbBollMP9AyrrOo)A1P#nwGb3NO;v}kCs+VjqnI%a_A-IGJCH1KJmL<y;f^YuZy"
    b"FW&>}9cxQKMRt}IPWc5`+~=Ql;@jg<3F!`JfZYOa1{g_k>4y(Q_s+>-uIWV-h)iddK@n(xy`mH0_$WEqn6?1m#9<ankbFbrTXH?a"
    b"+h)B=EJA}mWO6$--bbNkQdZ-OQmR@$9qW^dR3-c+MrJCxkHp11PDxRXLo0+d4<F!1Tb(x2X|GgH^ifKf)j?1^vg5@>;zzVygZr9<"
    b"JxXMzuXYwhMd$dbm&j{=G{jSJ7r!(Pe0Oq`R%}wzes8lKwLq!N6JMylZk*V7Yk>pqL5-8o3FQv$2Nm*8Q@U&(U5_cExX8onwK|Bz"
    b"iR<9?WkjNaSe*lD0I$oes2DGlE|WueMdKf(bK1cBGDxme?u2D{u{Yaa^%o@yx0IUJWxy{+cCgoP3Y6^r4<Mkm)l$@poD?QsS>S3@"
    b"r;|i|h>6F*4vx4Eb_ASiTpcluQ1Y3vdy$Uq$%#BQGJnwq5~ImJMov5a&)hQd9vIIP%0&x$=w4QHGnAhavu_VGcRkxF%Wd-v^BB$K"
    b"?LYDE69cO@hc3jCN+4!<M<lf>u*f>7H_>V4H_RL7`m_CEvHwOuTJ&;>e!XI`s8ZfcU&UHOYJuRPMU4Pt?O#y`y5~<b=DEO#0ZI7J"
    b"b!vO0_elqXnuac9Z3f0qt+P0<k_18qW>cZ0H-OZ&YVV(1F(Y|j+^c>InnWP!gmGy*JFvc}<D4um9&^zPOpi|ffzdlfQx|#O?%V4V"
    b"H48K*a##6Y+nS4HF<%fOX!EIf)V0znO%YuZvt6f}R-MCEU24v>7&JcUJOpv7q#Y%HiqTa<JcG!kz+fR8a<{M|HZ=_c+n}g6XtqMP"
    b"WeLM^>2<9@r3DT9o(UNc?^_f883nl*z?y{E?w?VL4uUxZ&QAD`y6}Z**6*?EW;<k;+&yr#a4EULJRK`w=&I12yL2*0U0yX}iD*yh"
    b"QtJlWkuhURf=bsw5a!zxwnriAP2dcGpV`|<pb)Gatbg3t<ab62A+7qB`#dd}Wv7d};QbOjq%%9mvVrGx%!1G^)PJ3(E#q2pvbOH|"
    b"cRDFH5qMVF-||p!cKD@99(YPmJ1VI>l01M76rnbU7{b&y4%p+PW`$j(iw#17@s=jFozKTfy3xsr7D_^>E6BwFxK$TUoTjeSn!Jp3"
    b"Qwn!g;RoQY!~<sY^AIyo6|W(kgzT>B7)2<w#)<0)Au)tnV$Q)W@V6v$2MqV9IYNQ@;{7Wb5hkr#N9XX*ln-xWP-`k2oVB>mCf60T"
    b"`ypi+#g$h}B4l^Gx;G{3EBCrK7i{&o<kYpR9tXyBqlfmwJJ;89;CAM{LhO??5HjR~t1rY>;D1TfBsAwNph#pa${c!V-?%^bJ;uUA"
    b"pQ|w?-+$x-+1t!AiLYK_+cP%6NEr0o#%SWTz)+0fLuY<E0+k3ic-z4~Gbv>RDk^w=rQk%A9sD71hM(BO6m=#*!)-kzJcuUxTF;{P"
    b"rU(5P)0e0{&Pn2OkmI=rEk#VV3#Vof3;oWB^(`H)u9rJW^gKZ4-ivChH?;W>_n-+stijAvs)(A7)Pgv~sAa@Rei=uf;yw!zh(U!^"
    b"9Msk1SKvoY!dElWn%U5Vd&rb4@62sNGshReJVnQ}S7%Nwk2YVmtHwSHm1(X+xC=$~YAyE3`#N;T*AOs)Ktw!MdY=at)&lIyKh_ct"
    b"d@cyNX=<JT==Rj$=~MVW*V7C?);TQ^Z)W$R0}|;WP^#-n<2`MGFr6!klYuQ9+rzz|$iQ=lEKd@Ok)AUwKOil#)xUG0FL&go>zf1P"
    b"FDIga^-W6HRxGBlk_hI9NkUAn?<g)k#Kh^yo!LzwY^*dat9{Zy?{wsQtxP$YMF#<~*foJpaAiML@pHjN)=PUHaW3ZhXz?ET2S#L&"
    b"-=LS6FxBC3A;3KkP?LE1w0_GpD%y2X5Gw*Qr(Ed?vr;h4>d-;IZ)xXL0~wYu{``h}ja@HQ#Dr|JL6!ItY<1I$O$l<b!5Y-~Rl&Gb"
    b"{H<p=VbYRMPc_AKB)gPs#k^UM=z=@=RAAF`306+aXL9c9qLlYpe?k%v&ihg*0q_{Q!RYeWv|e>jOx~*z4xM<V$aPNEjQsNpJL|~|"
    b"YEFeJDc_TQA@0Rp6$0yt7QSvWLgw1I*0NU0WP2Nws2R`aL;)pXGQYJOIke1NqbZnB1I2YK@tIqwQ+D-u9h_&(u?{=WE&62Z61e>o"
    b"La{Oy&1QZ18~HfAvL<FVyPMU5w2n=-zY9k^4V~E{FJ#DzFwQmPy_ZpYa7}ldOTj090)8Zx-G+=%L_cIpb;FV$R6z2H(TB7+qnRCX"
    b"O{WObfw`Ix(jK{{?=4}L$|M{8N$h63s`_`_W5niZTsr(cScjnI;Bwt@$$!Lg!<pK>;xGIKux}Q1Vsn)lq63<qk#Uv*^oS0*XTvBJ"
    b"EjW9V;c|_sLkM(g8}lIeYBV{GBERzXRcnwV-_8g9OO?s#)(Y?VBJ`PqK(m5p81-N|%uY8K#)>X?Fqc@TT-?mu_qVTdM{g{~n@^>^"
    b"#CMf!WshqO%TXrQv4H8iL^vyF3Q*E!#1_X&WfQ!uOHl^c<zRj>%y-64#GAr~^ZAcm-&8m(n}gccbFAPr+v_8HHO`8IrDS{4p8Up?"
    b"Br;nnkJ(|AQs=GNnxa9`k7{_LJ%%0Y7{!P-G+66Yg4z;jrqU5!Q0GHzR+P9KgsaTtAXFK5SZdau>iRT?abxc*I%8J6S2z7wFEUKT"
    b"eCs2iv<BhP>2@_MKUHt;OTe-7)<g+XvA7Wa+j!~iYGG}8`-7G()qFC6L(dBWk1Bwk$}w2Y`4>?x_DHU|z-rcp+{8j^tqA3J=rgV#"
    b"m~rXc4Vv4}1uy!{NJR}*wOeY<*_2}LyG_Hkq7n&RObnVnrMv|mNgC38{b?>bsL*tAwAF$Bj)2^!57GTY4l9x0*$AH!d{&w094Fud"
    b"{5oI3k>sm;h43_U*G!G;o8GG8Wo;Z>Zd?!%Cn>}}RNV6dP2;LP5Hj-AEyS0YlaQ3bKHJlG%hINct)%EF%iDh%WWjgy$td-^@`O|2"
    b"So^dR?-MEw*m#qnv<s=i$92NK&T~p;ZHRG>@sZI2*{Esh3WfaTk&uw+u6M%-m=sCUZbsHz7p39ty&qCJa^DtK6+tXGQ#xUPM%XOz"
    b"24ZjrDye42GsY_JqCj+|H@P)!sk3ASc7*otU0swA9(sET7kNHub8=(<Fc7zms;hkx3UpOVf+j9sDZ4ZdWbyL<w6}0wWzZa(C%~b)"
    b"{f{!_9c-f&9hev#D|lH?jJe+)n3I@_nG<V<+qmZS<T>3R_}!Ve3Oa^D>unsH{q7>cG;m;ac~+mLZw8SI<~2sYo;iggV%z3@WSTiF"
    b"3NsMH;QQ3)Ql5re*Vmd?!{_MgDCf!3M3nMjqh9Z48JsOSQL?xXwgY{ktHeIpY37&{iTX7WTQq$;ZnFSlFaGs|(;?t^Q>I2^*aRcD"
    b"-#yF@{#qyp1NxlKMM13aKWBS6QIEKXCX)r5&PIrqD4`4Vz^IH?nhk5EeqSthgEeK|M{XYi${L?2YzKDU?Aw<%(wm)l55E2cYck91"
    b"!K$o3H040GQH6$Tv^+y-uohk=4}oRh1y_GT9BXJhUq#;hC+P74GxfvPZ+2yevWVD?Y||4^f-yRZsA(S#QgD3soe0z;%KII5{(seA"
    b";-ms_7uRy)Td*^@YZWc)9Q&#CHJ(nDjWJt88~r!Nlyh#pxp?_jG;|Jh?1N}hbc`Yd6zR87A>=xJzUdZ+e=l7<O{D?1>Xju$YV^en"
    b"qUJFiUkUuV;lcgwA>}d3mjME6lr$w+d9-Q^Nw35m?tMuG-8JuQjw(|3OYeWiwv@`1mvyS&(7)*BFl2Rg;J70?$sLyB$Vl*h4cNck"
    b"Ozsn&H)6lqacza!{`fkg(S?_7-!umQYvJyQN{S7gs!3>(T(Nf4rAlc#Qg3}AZTA`s&k6?OBAC_JIk`J|rPVEEHfGXD(5ei25TZ|C"
    b"t4bV-xvU50$r}1$l4VtDmtg}MF>&-K>2&1(LGsKik2ti8RJOLrKI8~Ib8S4DDYf`2gp*Ra&(_1aMvGoGsj#0HzNZ-$H|Z!VDikx="
    b"7N-$Y2_C@2o$6q5<JoCXj5gQOd(Bpluf!`k5$)l28;cL~;LAOVc|&_e4kLOrO0<jrsE?<1Y@VmLeN?E~Y|C6!_>wBFOesPQ!L)8l"
    b"*6Sh9_hD|-`xN8=rrnS+8<k~h5*l<$rX1hCIb^M~ko*S?y}F$<F`x#eVuMwqZb+r0)lJ7~W>`Uk%8!U)JGs?GOypkCPG62V@{GX#"
    b"T1b*c6C1tXY3fN(P%O2xU~wrC*?5R71n3m^2hg`s?P<b$PlDU!%UdPdh)f7pE@LV1<PwfJ*IOYn)iiw5MqtZqxsJiENmzF=H&Y&s"
    b"WPeIUSDal@)Q0@&b*}?GWjt4&h0JfSN(4F;8^1B>-v1tD<vDTC!k{)E)&sD-x#g$PhzsnE`~>jx2>tGTyP~aPx{AZwXfZ&6-0hVf"
    b"q4*w>;pS=#uRFO<&9a_&!Jx{DLsF!8SBk$DD-yr8hJvJ)_dfa=_o<u{xt5A+jZjXi^8-@3P365fRm1|Uu13PUM04=RK|^Xmw^sN^"
    b";GTAT<0k41^);5W$8?jsl4y}ru)mNM%hu1_l$GS-i&APB3TaTYpry4j&kc{Ce<~{a_*ES&w*0e_sN3^KU2hsjSP4IN>o%={AhDGQ"
    b"9x_L^)s(yq2~l<7_})luh9b~AgtK)r_DF+RJ0`wlx||q`G`1o2em;X*)+I{2-K(zu-Ltp0Z|o#+e_mwF#)%!57xdE7mGn)sG$YfA"
    b"=LTQUmkZ<6t?)5gRs*LBasDgX%edT6s&nyhhs2q+@@IdVfAL;}V_A)0Bji8&vRRZDn9HT(d_1a5@PDC9FGNuZurDpmIXk~fSdMa("
    b"0R5lG{FEIY2ai$CC9f{NbW0FXQaWW3;KPeyhp4MNpA(Clkok3}bzE&(gIj0DmQc#r*sLEW6^WzkxEuUrHSlJ&%(uOKb)`?J(~LKU"
    b"7iJ%3(uxe(_i0+c4x!BP$t;bAC8HHFxUxg#;BEbvBH7ex?!F*~wtA00V=NR(&nHZd=c;`+?@qs)0K-66{W^0m;uAj?3pz)fV`?OI"
    b"6)4I@GNEpIsY7h1&3%$HsbdrbnNE@n9p%e!N2-nnPwkqbs5+%;#8ye;>_~WOfID-NAyLm9j~7t`LVPGgudb$8$n=Y17qVpM<F#OS"
    b"w+7i}I(WlmzBg-P)XcOq2BM%`-YXe|avgJd-#s+17KbpBujB}=`8>)+mqn`_3X8ojD>(U=dnNE-vN=Lt{gNV0u|J3YyKxJkB)*s7"
    b"Qy7;B<;$JRTJ1H?;{aFx7b~%SzK?~w?wwYX!8i}?IQ4d=h{^)@(0+V>+k>M0pUciTElCV<`*mW%6{_?CIzFKW>q`tL>x|N|yx>fO"
    b"(2-RH8BPJuCwb4Wm!c4`O};V9{y`@2=UPgDNqRIkMm2K@5-+)dfG5M+ed`dS3|FM5_a2IaAOvnt4p>ivU>IeQ3dEgblDW9=wkpB+"
    b"=@2P1E)y}vA)gPO2yyyCBS`1uFRppSF;XOUMz_6ed?St*u$nH5t{Y*QY2d^_%B&$|sD~lJbX5u*Y7Jdbf2v>C0s1A(;f~88nLQ(6"
    b"bx9WHN4a<o?=VSmCxK36#E86NHF>brsrQ6J6pI{*9rwm@_9V@MNxXPvRBM{Bj1=mu>jbFTVL*2M;EV!mX7YGP(+2_7LaLb<eh|5)"
    b"MHzg_zS|lRP{QU5Z%UYbX#%Cjq)pdNm+n>g9BZWqK1~UGGUb?Gw1ZIGc_!uwAXflBQ2xCY(NAZ7*%7$h4F+;pB-k6KQ=iwFv;zoz"
    b">9!tz6v~KcqelBXFC6{KnQ&OOxUhN?0dA)fR?AK5^G1#IATn1C$ASG6E?9VPX>Ni0fNMKZp0B_=m4ks?EfP0{NM!l7<VoV+J71S9"
    b"Z~I1YVelLf=mTHC!xt&_HJZv;^(=($q^83M{Du%B=I`I4E&br-c|g<bFvbbRHQJC2gms5txM8=l^TB1w6yTdum*_aJR-FCSVd#ot"
    b"1vV>Yd&Kkmfkk>c0e_r}C~biG9QaG<o?y5y3Q~O1y&60L5t9CdJ1<A(a9@)<&>MGcIO^dJgZa;{#<)amiD=FdK@V)9U5Q#*)=Bgl"
    b"#FtQ|&lH*OA2?{@ua4(K_IRiW6{^+Nn@!6k4LWe+=bgAK9Yg*I=*~}{+2L<6efL!{N7-IXMCAV1LSEP~jFTDY;-v}2ySl##H~QG;"
    b"7Sf_nFc`w2g4S-zad8k+#*zDRB-#GTjNMV(fi1zo7jpMzQvoEPSp*(UGLnJLGJJ$4uPrB}XO;j?5mb3_bsRu+cQ-v4x@n7t_Y2iN"
    b"3?JUqn#*a{?$QR+>TUztCty2^8LEHumtR&5NOmRv85k`@2F!6HZ^^0<jsa)dyeS!yf+_vK7>3^cd&WMdU0YI)LomuoVyt00->X%="
    b"4&^{J^kmd+Z7#92kLV{nPJCs{@B(uav+IN)%7yY>A5d9-iDr$h79<~PeG^w|9_=^|390D)WKLJVJW%u#c#+1JBh5~EEzGzWxgRDS"
    b"PQ(e~y$rkj#9D(KqWH~;9UHr<*e3PJU7$C9VoXao3iWv~kTPEjjC?y$bvP+`<+>R7X=@CojkV1PtqNIlzc75c2p#KYf5o<-GqVVk"
    b"h*X87zDi>+mJRC+M81+u{B&hTe54B2HFI*ZIs4eq3X-nPSgIuaHx$$!iaJl1z|!`vquLlT!kSS68X@CoQNES_<}D2AE+R0y9-?i+"
    b"hE~i(z!B71&|bj}rdnfs#*f>c$3tXbF^b{2`9$_7vab>tJ|P_D4zYjnf=Army=n%<3tDmV?D)t4>T2p8iA^|VE1e5_vtC1O7r>jd"
    b"M7&>SG9o}=uMG*r&DR+W{4#4So~h?L`vre)^)b^#cXzP^AJY_->QXr)zPeVP>{`@~zG&cSb0}-nfxZYIdor*#E(D`TK}D&>3t+#x"
    b"n?EIt_nJ+odQmqQ3VVH%+xzH7orH&;pCzzk?b{#+rk~j2{!WkeR0nLrcA>guB?|ip<?{l&9xIC%OiR=PjO@64NIiBx(<|usBuO#P"
    b"KDVap^Q+mfQ}iDb-ZrMd69aO_*$}Bqex(pr;8l0E(fc?3SWvdM8#iq>2R7NOjEmEA<O0Iq7=K7<E}C^#NMe5h&lz8VZw;3erEOO8"
    b"*IvUTwFbJ)p!0G?^))G%?ncM)ZLuRgQ0Rp@|5}0m4c@^iH2$$zK{a50-u8S^0M0M6w9s!hah(N*a{!IV(j6`J7;M>VH3H99I5aCy"
    b"5$~N=9HYw=L7i|TP5a~d-1-tf%!M*pK3AJNEC-FeFu9Jt^-p==Mt1Uq_xPju_&Jpf10*GHa2iP2wh%P>_%eLV@A1fX5s3ymDdQ7`"
    b"q|zQa%Dt)A7;S14j&98T1T)A<7+Po;Qdgb3(+o}fZi$sU+nen5lpA+-owf@66P}2QfOpTW)D8T0r8OEn+5H~A9wk^@=TA-PB1!<^"
    b"u^%md!YB+rav4p}<*V|o7pv(V{DKxw2>i}~QS^U_s=a23IBt)5@8tVc`&chJeB}Y^QfjxW+2?yYlkkZ%Mb(FhYd*(o@Lt6BV%{S)"
    b"gds3eUh<ktORYR5ok=;UZvnQnCf|I!f<Csf`in#}G{SjDO@0hKE_IU{HZ{=Xsmw)}9k`QieaoI+sLiRNFEe~FY=)A;_Sx*;kg8F#"
    b"k_#qjV9!2Hm94^7c)8TJRv|^E*n|GE1pN20eG8C&R>qk}|9QqKEa6+nHxh<cQSzuQPS(=9907$aXpAsYp)CraSzKPZq&|YAcu7g1"
    b"<a^3tP@rSojF(1OSet#p2S29*q2-*f2whM|m>FAr2z-seI*bEVd#MrCpU^BtsQ?qWj|8AZ5!;UgvfCTB1jqVo!vZCIYtnYb0v#NN"
    b"FhRkM#h|~Uf|Z2)VgFj)S5!YY=wBXjNiOGRHBd>Lf+@S>u@qo?RztXCrIC|mQ(u@x5v@!Qu4Z(1wiD^OsSM-zIw7Y*OM4#OHS0(I"
    b"vSWzK%0X(p`=AWl-`TiBA46=RWm}NVgGdzo<zc>GyJ|;yCT6mO7hVoVy)!CRX;_4T&))l07`gnIPQQq;lmGSl<15+M&5axT^Hn+4"
    b"-NB_SY)mz?6)9WTCc%$Ww>qEy>sy%WcWa=YD|wdroQVp8`sPW^MP{WC83Hd5ecRjC7FT&TP(7eq>(-+C^?HP5TVcbsQ4Mj?O)Lz!"
    b";eNf+CZfj$<?S<bMFhswBV@RUBp;+r{>#EZadJWcF6s@nD-P1-d8#KB@<$A+<>ZBjZ=NoJdOT^w(wpjNW@Z+9azpo!6I{|Dw|xEj"
    b"UTdOkknEZtVu<@tTZ<F!2Rja-iQVc7+h<4Qdcm527oz=Yo}P-2MXaCbT-A7DroJ6_la>#?BP1aS4bu&T|Cx*(qt)F#CV)A9nL9lI"
    b"C}HB*4$+mw<k#D_E=I;3tcO{|Mvh97Nh~|{SjIDACLW?D^wFcoLkXQ_NE+l;@+{MQMMYqI6W;nQvnofVS~9t0E%^KjFJBLC<3wS#"
    b"muor2qRi8+#6-_s#JIXxh2!Kxn_TyG(zeraHO}ns2A1d2t|Iec=6>6;iDZt#7!G%NkL-D3j9;)|r?jDMms=`oPggqeFUO*?*QVDj"
    b"Ezk*4+WY~M2J4ED)kQB+48k`t%u^hU&DH2+;VzGIT`=LKYJ-#3BLUK-9qc$O&|~KIL@u-hP8?deeK2Xh6x}JV3W@zaDDs>vxX5Pz"
    b"Gt26I4X+su4reWb^jE$t3+2hO2fbMIo{NSyeoJio#Yt+sD99>C(SsHeI9P;!87&Hn{F1G=Bv3lKa@nK7(~9=)&*g^{%b?fNeE)Dy"
    b"jV^68f|MuNt-RzErYcZ-2h_6R<Aq7Yuz2Y$$#ow{2%~6UsknL>K=Cj9lb9M7p@X^I>N6+^6Ua;7s)_G7c)LvS3hZ<i4H-hOmO>9q"
    b"5p2Cbi;;?vPJ(>y*@+jXFDUcEgVS9fqZ-d0y@2#H^#4njS5MGkY*p0?6@w7LpQN}(P{SBQgNW-)$iI61W)1H6UB~K(J+j_K>gsQV"
    b"zA}d2ovqVl$u;c4<7VB}=K$~iFC(Rclc;G!2WPb_5yMRMD2a46*T|I*`0^{-QZ)l(aaB<3CQ9y7Cx5SQZW~f)RC=QnvOr?{?}-E~"
    b"A}4s-KDGBH$Kn!qLUUw<9C!WMM+lfmgkGC6@q}<T!~Z(bt9)a)!OFm$(;i<X4A8yZ2K8*r+`(?B$HYTX89UoYjDI&!lh?lR!!J<P"
    b"gj40kf`g??c;885>+akQBIn2=jBnsUHq{2rBBd8o$Slxwn&3$s)hQ)SR8vFr_rG#|O#^M3E*=E}W%dxp)Py+ymxYm-53(gaA2riO"
    b"fv+EI@>u+hWF#m3?UHT2N>;90)@6aPW;4LK#8IYcsf?rknU~DKxb%;(_Nlqx*K(ZK?bHVj#>Bj+2;J}IFZXho*LZ%}T>VWC^+F>D"
    b"Y$ak4j$r<SgoV&sq{>T-CVizY<B6c4s%!KfsC>h(kw!GD^vA1Cj@Eo<#Y0$ZIPsZ&)1_IOfjpC<k|-<9(Sqo)&OTFoLS8S{PBUnz"
    b"RW67j2mKftCaZ-4QUxd*A3^-+E8g%h=3iUM+m<P($yZ8XL3ZwEkyK#C2sls9eb%jU%9N!|mi`rwtPf|Z%g}BrpX<3VIG*(|KS)y<"
    b"<5Ixc;;Y`9bV9dYQRmDMyXRevo^im<$9G!7lvU;15z5~z46LdT^*rM@@2eN=v8#~EVoVLP6<xDk#Pp%9`2Vf19J$N~nDT~El5%l^"
    b"ivC6cCPJWou@BDITk08tQiPUJOSMpMeMn~7M~=%?Ab_}<c-Y!h*!vd7`m%!fY(?fHvM>SSJnU6F3QcZ-v;kTuG$;DQQlec1s7iPb"
    b"=w)l7zh>X*r%62r1=ksheT<omF-P`94dEoTv}9P!0eAYCqJK-_)$P-L62#BN!+erc(9{g`saB3lBWu=+iyaaOu|#rmj{1rS5~!eF"
    b"`8$<5QwO>ffWmtoRPh@*{kaWSS8F$rZUy7`V`DBE#{j*2TdLKYP)%AQ8zXdxuQ9#lLm^nlgMR=L-*tt(CeA%Drp~o58X6003eRO^"
    b"(WT(%0$Lh$MIVb>S-Vk3q4sjb<(xrCe4GA~&n<(#M~h<1{{U>h{UDDETlZ*YrF4#2WZ-mEOBS>X`a*)U;f=U`C>TH2F2N1_;9XT8"
    b"w!=<t?t6epl<owrX<-|L@gFM07UbRPmiN2q>yl*{!@F4yI+zQJ*tq;f5xPCf8N(0&Hi@l4J{OvMU!lfD+>LuGt)v0~2fH3mje-@n"
    b"4NTW~MuiSXa+~bGSN4x&a8nJHoEFXxeL9zrJ4MZKKWx4FHU`5qYnU}Lu;UPKUG{d#bb#)`@uSPfiCuRD7c~7<h;374HX>2K_s%#o"
    b"p-SZn+J#_?j>S@E?vqcC17=ZmuTY-1**`p_!1Vq`sN4634UmE<i1xnC*5jeAWhg!r`>#)Kc~h_s`y$>U$$wi?FE5&7tW~9IBUxIv"
    b"i+LHkM$9-&BUiVtbQU+e!GhBFU=H9X$5-hTd?W(|p43370=hk|@)KkM9JM;r%Z6MhQbq(x9%FG~xZzi582uOA<^g?%7X571xPdgr"
    b"Da!mc(?(zNj7ylmK(Oc~^p<mAw*T>cY(%km=#TS#WahzF8}N8*4m^88y!|yw+g?LZ6oPhdUsB;$O169TJa894$0fRVT{0%7{3m2h"
    b"do`-2War;d`xwE-CZ_jtH@i-sr=ssYst=A#vC7TC<_Kh32ie9=R<fu+ZKPUjy&y_i3|tf*PgwK3N;GK7N84J>O@EMxIZ^a;f2LaS"
    b"ci%1V0@@*YzCD*Dvk<Mv4Xv+Dz3qnEYR-5D2F>Uq>fd0DtS+sd1$_Sb<S6S=O@Ge~NMa8Zczi!lUfc~H-4LzM6@33C;W!G{f$-*R"
    b"N-a1l^iQo8mW0Sfl|{ZBJ3k{_Zt{>#7(9DQ?dn*+u3^nx5Q1uY+lT=%AK{jvQc(eS^Ra!)zjfLPj^7R$l><J1uH&h_s3Fcfp>J{b"
    b"*~LT}4?gDv&OoO<U>bg=16CApBOOgnT3XxmNH}td1dOKtZ^d7rn5k41^rLznyGNC!&m<5J%e^6J>&oAw>lb#CK}*3LKC&OCk5R6f"
    b"OB_VWJ0wpdjPf0<ecGumMVjWjWX)CF)ac1c8ib&9WM(U}<z7B>yXA-p$ApBbU%Q@XXnrX%e}_nWwf}d>tBF4rLM&R*J@@?YYI<@>"
    b"DGV+%B0xjP6m%F>F0b9*+kg}gK}JkGfJ##AOAn=oC!}hw`&gEslph}dw^(OmKcwNdbopMc)A)<lYj=-*VQy*qfT9jHN;B0SwZ|1@"
    b"-F@Y)=IuV)uN@D>4^sROpKJvcK(zCaCm47c$(WcSI{p~Y5V2=$rVH~M?gu|K`pykFUqdgcR3O`81AR4RH!xhvm*A2lQKil1S`t<S"
    b"%^Ue2uo|q#WHl(gI3w)##9*(UU=$pk@XeBv@*b0O0Nupw2wm`f7cyae*B=u&AyY343&5rGg>jmuXtFWD(V%?Y1oTWPz@<DM$@f|Z"
    b"?F3#*k=kAh?)B|n36ipjnDa1zYU$G4DhS2IW+*VP$o&ya!-sz0BkCSmw42$ny)vS~)TXVR{TFN@9~@5{9K6kC%tq(Zo1vu$H*LV~"
    b")U*o<h$n$llNJ+bmJA6u;%u-F1NG$$G(^hNQh%wjAP0gS^%%$clLAiqDq!lYZ@FC1n^aY$^|W0D=4$O3?ug%^jm6nckv?F*L&*(B"
    b"X<@hCof>g0^n4`y9rp=-QHG=WexrX)=lsZyh~sL8yOn2x;tIVjO)8iHbGr%dQv5a{3fZ{yg!*{DZ6B$Oogr*I5c$k>O}2YAl^>^7"
    b"q(E4cL0)b|Y3$JUP%=ZL6+gg7l6VNY0-s;g{G!~}`s))#@rLhnJ3@2YTM8FP1^G6{)$-{ss~wtK?|!1LL%ui*+W%2-)K%7eHQ_^)"
    b"*6q9i-l}Rat690=#yg@i1H91rl17Vfm?1goV%MDjg+(&(ZRG?fA8`lCNU;;*hAx2*J?SS_nL)4_URpYA1&W0U3v!akE@q}Ng62Lq"
    b">po8udw%ovIrfW7!#rHO%<W*F(%cMea#WiCxPk1MYD$@-K8ekyW&PcaqGx1A_G1+FW{3N5RDqC6AqV|<vs3vu_nu>aelij`sTfBo"
    b"gd$m}@L{!*c_s{Dh==RttMoAWi+Pb6&({H9vv7S%%!}YP9I01`EUzTLy)0nnM&+RcurXL>8LiWND^+P_GYqx$OPsBq$AZ3Xh|+hs"
    b">8?2PU4onAu%2cxSbYLOS!W1lk=asp=e6BayZ>myWbtlJ&fvfWLVY={&4gt;u*)4O-7*zMaoKH{z#o1(jb?RZR?>U(Ls$lB_dLv5"
    b"D;DlIiW;e)uz<7qU5&3?bdQ(Gg8R;hV3~%{D9eclg_aanP!DuQ>6+5%+tbwAL0QTjT}vhcUT7Ddf%%Z_-nKYgN9;Wd!N}<%+$g_="
    b"Gs`{j%-7dEPC^gK>k7Ui1vBP2<xg?X$f?<8QU77Wo_K<f0R_cOIAwZes!|#AOmw;W^T+Jm)F}ru@xaFMSbg1WBywb^b9ZY|-fHyT"
    b"n30+1JjmiQEeD`zfdW4c7R_V=6qIk6RT)_Y16+2Dn|yPr68`NbcKWTW@^qi2dXXkEI7YDrq5I0!+{uF|(lT6ybhTxX$F90HAC?BF"
    b"K~W(1D~X0Q!KX_;n!A{URCpklQ1ngs-pwRyeYF~w5JboLImh|_FyR!yFKJn@nHRc$N?noK>|6HfuSfCqplEkOv26^L%ja34(+mme"
    b"Kku+BNmSby`@^dnI6wuc-bB~mB<7#5Kzk18R-p@C9zvGBi(mdO@c<Iuh0yU)4R)MDmk4a_d9>T-2w4%XIeF*J9Z43crrinX;wlP8"
    b"7u}Z$U?B9uW`f9(mSDdW)J871S7`t7M|qOo8`6DhhVl9zKlNl^y7!o2w&>G^D-*iJM902Tz5V_TIhff=q#1ITjSIdOYFO}HObQc7"
    b"`eN3xLJ}?~oAh?zT^Y3jGHfi)k5(EaJ~IJ`irrrzD`5JlcAU<W*9~SGJEg*zmsMcqR?Escfvm_6tPav!Lr?LOmsE+&ht@B#ki3!F"
    b"+8&*?MKBIg+sGH1N35?kps=GgM7mq?rV*a|4XMGMeFZ#0X+s}9{bTPSKmwO+9;&a1)-P{{yBPd}Rg?wd*41wVLo>G#iUt2Jq@w%m"
    b"Tyb5e6#mQ*LVO~w`s94%kD|99CJUid5s+hFgdtr<QDR}-htU9S22CH76@&1e7-qPuXd}QKlU=TJU@3azk6i`3G8TV2`w33J9LQKd"
    b">eNe&_lnQ+AIGgDaA(!UgnqZF#hIw#DGbJ|FOR|^ZxAZ=Wdpt8hfwC0u!Ul*MEEklmvc2Qg4fS#j#U+Bumg;G^iLNp0HFKFh`#<x"
    b"faay8Om)lIZb9~lg1jgwx6JF3;nj#Hv?S;)(_zzqD9k>B9Tjj{gA|ae6C)yP=qu3^TpfmOirM6+d4yMALponc5Cv$FLGx4<-JI)}"
    b"WtDmX1SJ5}2ph&&+-LOBTrgOsX;D9tU+W2@ph)s<!U;G+XlELb9t=3fNLfVC#hIRtRlB)uehKYRf^H&-QT_nABkx(B?`kbtVh%P5"
    b")`qPYmmBY#EAbo@*Z7J}7@ROVJ5G7Iq57*NX}K?8!NMG3gEbiB*IWvW-{EUh$c>vu8X6NO>l&hU&UEx--MQ%eAubU9sgPMJyD(u0"
    b"bnoV}p?kFt+km|YnsPl;LDroIU$0&E?nYKMS?g|DC?OT0zCKCs?8Mpgm^MF`P@7|}GN8KB+KDk+q&-ic=NKq2^uCG3b*$Bzqx6Aq"
    b"<vIx~z?D3FtgY$fh}Q`Z$CA##Z!qP^!ps~7XGC@dhk~HvlWd&a*cidRJcC+(QPGpgX@46pRtQ*&UC;N^>Kw8Re+<j{VSXdprP*Ls"
    b"aly%ekbk$}T<K&_kNI5xQA+qYk{pKPM^??fo-Cwnr5*dTFwGaM#11^v`NBiG(JXi~evd!p_d`+VL?nniKmjF!nM41fsvXh`fF&<F"
    b"CGS43SoLsZaT9HH&KS~tefcC~7h@v795-IvEfEsvb=`v&`#9YIh07{B3t(r$9u;&1wnlO2NobdnTxfv}W!+FoS{`{14)G)>Hkwu?"
    b"BNHhjV(h#XqS79YKt*NLX{u@UmOI1?TY?)hK~}UfNew=%E*!gFgcN!W#Bsq!XMmIjNwr|a_o1i{0iVlA@&%G&(9MwDNCVvc?_MjA"
    b"UfyK)T^;}>8-7FI6tU;H=S7`!xqBe=R>+YH4KbS4yp4%;ZsYy)4t;h_P?83VA?5C#mrWiN&^sxJMWs{TD9Fnl_+_jf-2XrGway^~"
    b"sQPZtMTBW)GX1pC_+pC6-~K9=2-WCACu9mUBS{y-DaW`z0KXk(($e~g6+uUA=H#`@fI`xRe|&oyK<DOmr9!Cv9<^b<V2uR=(Mc8q"
    b"cIHYHw^d8j`L$qvzj(9c>$rilSWGS<JnrNp#QPsyRhSlKr_SR6q&k~ofB&D6nTRyUr*{DM02bM|EWer2c9ZKaMvqkcwJSC2%NV(O"
    b"r0TZ7H`(Xk37Xg>p~kO>b+r$YRl9gY7&ugh(`Tyy{g5J1hW<wmx}n=rHhJ2#k38DQSx?&WfMwM=zXXa$T2Vi>t}h(n2O0Qk#!7p^"
    b"6G+k6+XzTkG`{*RqR6?=Z4*!545a@u>@ITjY^^F5y<ui$N(vxz^F2aTk-`$}CTZRa7p85pzT~!*nr#AB&vDs#s6F@Ke!877(phrz"
    b"wn<(a1yN&imBLV@ruq+~lw6FRgs^(FAcx2#u%MHr6|l8F2-$>kz%t5Q>tbvd>}yj9CLs>+uk8yL{)U{$+5r%GyQmT%rsMnZEfa8V"
    b"AK!nX!J8*3vgT6Z99Mf8Dk5YJuCizlkbXw~;;Ld`cHSJY7H&g}|2z<2{#e^y4wEM@2?e_{a|-~r2bqn#?tFDjW(jWhcSf=lg-mli"
    b"L<N!dq(1EDyVI3k%<2_8Och~ighY3>_z|CYepB9vaS}EA2uM@jF5J1BRuElT-tAQ#h+DDOcx7D4N%INSZ2;G@Yn2@X02nZr0yAT;"
    b"kcq{G5s`Z)r3hQ=Th2!1<*M)-THnO-t1@d)w_MaUYO%E_lc_%Z<}+ezIt;5Htr|jA2+o2c<In@C!k(?w=1*LTz?b~w$2Bi2Z*0u}"
    b"7+B9lqj<95#MaKZ#lJzTp~=QNTz$^=l}re~c!TQZp%9t?x^*GssW1)&WmcH*4g2ZVdN~pL^rI%TeqoQW7`z}Qc`-?BmxKEd6C|s9"
    b"?7}QR2HCfKSI`=8M8~d+Jrgx`xdMZ$Rq02?wPVtwt_To?7#%$2N-bgEtvJA5$P?MGA1g??!<;%!G?K5e1UV+E;t_oiFh$jr3Ju$b"
    b"c+5T1{~s$A9vT7Mhm&^HSZDIB$pFO1tmE5NixdU%J`Ot+j+B?sD`vkB82v|t*dA-5Lkwl_SDg=Lwp8b;j6X+Tcvygo$lMukUWOT("
    b"5c{NHI_i5Do+?s0T}uq5<sd-m3|99Yq6X(Hs)X2-<cs6nP#w-FyF3Ct`%bNb_xFxA<dWV_pVwddGs08cC0k05#J#<vLI)2>op7h&"
    b"*WB{sMb#>suLeYlAb1rCoz!5#%?gb_BA-Pj^_$r_+gpKBtRv~rLs#pX6y26ag`-%Gvt%*{A0pT)an&^2x9Zw>ZQg3`t>w*G6}t5Y"
    b"9Nd$XWI!adC2=i!NeO^N#z@|Qa@A!j*Muq*zip`;C>+Am6k!!c0+p~an*6VldP<KXoD2Z}xa4!Xy*TbAr#iSWIz4hj6X+veUJ~YT"
    b"ZDgZFwVD`!x9$5hv+#+fY7T5k@a+Jh-vmk0vxhh`t(~d6mtwReaAFj%ik|=a&m%$NZT1@Jo`>Zt9iK$K(?ZLw^ymAQPr&3OzOK&M"
    b"KT6}_m!9*h(6qQEk&HV@SYAofScfqePGD77%}U#|TrYImpd;p!7P?YEncdEcBmNrdG7w^>{$n0j$xWNqe`43~;#$JX3~MZ{gg!LD"
    b"RieGjx*=77y-$lSBWx|ku)%~mOeeHo)dnjiR?*LbF`X_^dBDQt2h1<L%T!1cGQ$PT0b3GIL_fd-rgnBM%b>Wm?>Mk1qHiet+7~*q"
    b"fnE*ofeaODj)HjEqk5TSA87QX*4HuHxFYi^fqB7^>x_mOkn;3_5ie-8Id?J2te_&P*YCZ51i01l2!wP!)>aRT{<?|!{^JM-oIGo)"
    b"m?X|(yZZOhBOR=I_X7?OI7y3+S8*bRKa|QOP^dR#Kk@-H_9rtL#PtS})FLeqTSED90mR*Y4ZX};<Ao*e5_q*P3yyk6GB})##WO!y"
    b"1fH8Rp`wzH3e?_{yNFPlXP?L&ud}YzWvDf9!Bink!ppuTtZWkHAFPK<@g0(ops9rQBN@WDF<$#RLdffa_i$j&(f(z%&YwLLjflCk"
    b"r<P(KP|J2Z|4iJ`gNG6$nA|#+lu{0>*^R>&zjjjPi;XhQVSU_ZrOmg3B8V@O@)~KVh*Ee_n?pC>6D_Z!TT=A_$PiEfuq~~pD=3n3"
    b"{Q`QQjeS?~R4sKJdvChwbWY(X2$?o$w!U3GkMmXIt2xX{V!UgY755HFo&H_Ve1@`7fzo4pIF-xJczk6m+qJR1a+B(_gExlM4@=9t"
    b"H%HnL5&5Qv7;=gybj;*PNbX&-!R*~U)(2p&K!3BNrK1xU&8heOKK)X*%6avjV7*lNPK_eLywOKQ$}GVd2)`q)LlL7yk~Q07Xvd|)"
    b"q+$V~8JP+avzA;|XgR9Fpm1rZxMpa-Xa=3ohTS$ICziQS5ypO-(?WIY2pmh0@JuPCLrdD(m5S*2Mb5jiMiD$!$#08YP1?$MXFdXR"
    b"fz%|!!v`YFTGnTAtqwSVLX*HS;ea8mwSy))o%?vDTf>iTBM~1vj)A<{G%NMr$TebkV2sq*hs&7>noiGJoJ28pNY7E`#sm(PD%k@J"
    b"7bBqVf6l3zz4ieY?$8S0!~uzaoHLtTW}6GTCYUU^7ggJ$Q#v48t2*lHz~u=iWUN&qPNfAAXN2WaMS~pLCsS^VW|Vhsot#a!*m=hJ"
    b"th1gG^E+Qc-)V;OxhS!*#AehI5u!8ip9}Q|o4vn6%&cB*4R?6#2F-yAwjJ$lwWX%j%bZc~Y@(@5XlRPx>&JOp)=1~mWT7tt7Y=1u"
    b"gG9}b^cY@AP?ScDv29eGr%YV16x6*96j`#w3@Ha4bD$@T6#N5wnr-18+Q*6=M$CcL36{H!Ae14U=^+-F$o61GH$=7OO>k;~235-K"
    b"jpSp%mmvrm<_qioX$P3V9)LoDXa4=mjB$w=TiIdtHq;BR5A7Y-te0rmAq#2K8!U;_S|#;lzJu^4Pi=J7NrGz$k{T9CTn&&g`=>$O"
    b"#$#D=p7I(f752!L8TX`~N7&J)Bv(33r3!kwB7W2-p9ppy7pmcRqw4w;(m5CVi;s`xv>#B%d!6Q_BLzkCCLvX^W?E31O%Bif1b40v"
    b"tm6$GaO)XxYNH|gXcLRvz=j{w=1O9?3d*s_ACO%oT7#It)C5LGjWnl1Jx=nAo&K?Dh^L|i@?0BqW`mkmDI}Ar1b)$%0YYIJ6MKi>"
    b"tsfy?KVcabN?j5ZPQXMJPaKG22O(WeL<%#|@_K%HGrg2w1mMa?>L)1zS!U!oiCo0pamoMh6caO8@y!}=-SIGp)@WqAq*IFJ8DLA*"
    b"a2o*>{o6A24Qt3;9+>fjKGoy|ww#=SX*_>&d7qj$A1;pkSM47cTiT1XPeY<#Lu4>-Gu)_}>K)GJeg>EemWe6)AX{<rqgj~hQKaR4"
    b"RuV}<pWAy;y#{*!_LtP1vyR01E<Z-VV^HDpw|tAL^%lo%yh8SH{M+_8thZC8%AFS4f~G~==*+ae(G3*7Si$+rUvZyT4BTzU;+DPj"
    b"4W%jvcCaq*nV(6<!T@Y}I$lhI>nP6&Hs&oqXO)`wSsRG6vC|<1#>ydHbdF>pdWRNi3ew5`KF2R&vSss~Gbv=Bz;9MS2TEw}1tc&v"
    b"?F(L3VsVqP=~*{(WE0~}dUI~o{TOLF02zHcx83|&iyb^{Jlzh@w)#;1Y1G8UNW&&?EyCJ7DUC^JRS<L)oKzzlowQvOlqGBP%C-1^"
    b">{t(RMrxR!-~&dOaDfND-OT?#cI_V*|Ax8GH_xl$iT=76I}NfTr+MY$z8N-x@|wR|jzOFL`V%h~CC<un;erT~O!PXF0R_=nJ<S@`"
    b"%M2EH#s&{ijfK65w$m*}Y$4E%e7pagx>bib2updU3%)+DTSqY#B-La)0Dwsxw~kDATZ>m!Fq5MC`Rb{wNIxxGtjCM2`yVtyb$Ev1"
    b"33Zdk>kUU_ysXv~`$U&ycG&OFD~;3?5s6vnT@aHNt>%gd>=*W?NT(ba2i81Ms}0j{S^~ivMk<ccn5`P$=x>E`70Sqbq;nEPYlO`W"
    b"o_*<?jsdHsBn}8iMPFbnt9Q$If@|{bkqkL7td|?08=z;3`gVEI$`>E6T-4cP1vIKkLDa*FszXq%b=;p8Wo-6^=%)j&-yJnHDJO+%"
    b"Pb5;GczTuK%%Buq7SJfUTufD~IoiBloxVzcNu>`9UiU!Ku1<n9g|f5{>zBHCS(<C{&qV3w6aA@0)$e9yj_f9@v{6`<DbzPJwC)Js"
    b"Gjy_RNOEa@@1;?<pjyw9VF5JQJY(X$SehSPvLuKh)QF;P7|l%=NFC8NsfSe83;a_p)TiD(IhY$e(z|VNBS*`d;843*=iL0NY;rIs"
    b"R#9}$Z`@pNVA_@pL8Xd51NB<XtLF#vIU+ttP?|5+9tY!W8}$Gx>|MA8yxIin<2omG_*om{XAFRl>wSSZg88513vbu@A>paF?sAxa"
    b"|M%hND8GB#<AhKIcaH*?SAsj8R%e5eDi11Szed$$g7B1#$pF4zhBH-`0rw2AE+uyHpEDT3rZGmnt}EOFP&=+u`NMHkI($UKk(Fo;"
    b"or2u1G8fPgYBoA=$s8=S2S_r&6N4=Y=s8oCbM=tUe7fcBl^M+yH67gj^DvE$vmHpxCMsCOzFs~n3%-MQCva!G|Hv|SyRq<xCEw8f"
    b"2iv2eC69e(NY`KZh^lb#wp30`MrMxVGw9q0RI&kz@zCvn^m-1A5$HEkh!~vooCZeIX%V^-r^TbLM943eVv;H2nIFHVvTQazE`u*X"
    b"HfLEav%HoIgLv6CIB0U_(USZqK6bi~3NYNeKfLbq$ii-p+5YBI6j5i)Y9e}XJ{h>HR3*jeh|~O9eIhIAA?aZOX}?1~?ciPG*bsK="
    b"akXE~810tlhN4u>S8WgkW8Wsxg1C!=>+)vZoT4&od}A31s4r`pzuz<EHoKUstd;V*4wI#|9gMU?Rc{foqf;-`{xYaX3!t_1{uZDW"
    b"L>~({_Y>yi)m-S`w^rzK%>C=ZZBy0s_$&U_((UBeA-Nr2c~<K63bYfo^D8Nm^oaotzSHwi7c%xhg24~qPc=Nf!wsNC_f_2YY5OJw"
    b"XV;BSyIf{3?DE*d6sXSSeNun!I%^kHZ*n-`rbunT;q|iYj!35VEI`RM?E8SA#SfOj-sjV-_;Juef^^T}R?L~2du0aRrlaLfi4m<r"
    b"Dw1UyjWy#j<4fuJ$NJp>K%FCpWsQSjP@o>Cm#(J7q3`d>QP?apf~F}1jAI&nMk@(cUCk7`Rg9~^7`mFFyQRAL{+5#yPCibxCxI>9"
    b"HEzr8xr6Y>gmES&jS&p#c6rti73QlOg`wEmi`nD;KmPlMmv3QnbJy!ZphFD#)t5B0HH<&aH_8>fhZUDE^(!{qPSuu5mmg64?s)pL"
    b"$1m}E<?;w0p{doD<ESDgnO?%dk+j)xi6SmD3dN}B*m^7C8Cfjuhe?7fC7<%YhR8+j4Kw~4N;wd-$`LltKZ-5yyn*&dx+2J|kQgU8"
    b"Yx!NV<V?WQgebkGX7ITS7fjn>H=iEg6a<4O6gH7u-2LkY<SLni>{v<S_<DmFN;k!^r!-MeDo5b#GBlG<Lkv=+r0dK=24eXzU8>#Y"
    b"aw6Vu%eRTa7Oi5E`;wLgElz{n1i{BUA8~nPtz=&YyIF6g8=st3g=4grV}pUoQh^f-%QUx>Q9kQSNCURJH;we+tXjf=0w_8ig2kX}"
    b"G;d<}Qjc`Lmt%d@bDm!MY--ocsLfbu_i*>$fnJBt3Ge;@WfBbXSU@$|&gneK?%akjTg1F<fr;1#xx;l_V-far%>1G_rgg()#cEFc"
    b"G6H!kL?1F&|6FR%Nxg%9vI>}Fq&SU)$C6nsZf88XKqdl8g(R*y-?}A1In-|&SFuk5J1hcQ@bFSf8aAfm*OE$nkeYrCo|sTsysZ(t"
    b"+wl(I%Ol4NowMTiMB}3_PvFO}lM1TFk*TV8;dE3kS^Vk@1Zp+U8WB;aED)zyQ%Lip!vVKvA--pZUkoqM#Oz0fa}PW%FR4h*tT|Vb"
    b"hYLV3wz3?Qgl<}9Jax{Qpa@OmWw9MHY$>Q>Jf}ZPUdX7v?mBSdsGLdCS-~WW;jOim#&4hbw@m)D;4`R5B<xXvmqUjhG|3eY;Z51+"
    b"_Kcr?5hSI-mP{kDCImFfHc88oqNZCW{nx$MfdqiHE}OO_ea&7q!~|0A_=U-^vKsEH_#LPw47Tr(xo^Qu?5veToOJoKwLgB$`=vxK"
    b"$sAShN^txw_++cARQ%0`vN!**8PDUY8#!~nM_q~(G*$h=4%SJI4$Sf7AHKP>>q&dzCic$D+c>y_yWC3MEjv|Xs8#<T2^U<#+o`j2"
    b"E=O#CjKQ?}y9RuZ*m9XONV5sEfzDhD6(B^H^y!}eit__R8xXIy5>Eq_8-_OH3PVt)Sr^+At!P`!M;%kV%9#_?>ExkR&$<u%-M|6("
    b"L#0B^2cj0&^uyDt2+!Twj&ICN*UI#+p`=nkYM@}dGZ|cw%7f=IXNpUum<|Fx+88sIS<n?p(8)x~FT4Dc#`5+PNPI*DsV;PiV9~f4"
    b"*E6UVmPV{d76S3xfVmxn(gjEIFe(slgt9mD@R%1}?DSdFdx+eM(unI&En7?B!z9=NsNUBkkfLBi2W7gwfDdtPyOiT~FzxGpT->(w"
    b"8w@-P@MPVMO3VJ73K|kzb{IO7?uWIGHbsJ)dAkMBMH{+zmi^yA#=al#CH?CJ`0+sJzZK);h$>e4z4%Rrva`!y{jJe0q<9npL7Kgz"
    b"@I%RuFASTHzNW(vrqwrVZ$hul{|4I~qBBV|er3bWkYgpr=I#8x5-ST;w^xd20HA+MHD*Mcx)DW^csh(iyC&?U1p_f~EvfoN;TrQP"
    b"eX!D@hmSn_;)MH0snSiSEH-+5h&}gOk}uIUg9aRc9UJwERxo9Xy5JXlWNh79?ql)<+MrJB10M`nk$+0%ij;IPV}nH%zEyaWIa@%|"
    b"=HJ5w|DNcD5s#SKHF?KJCVkVeWw|}9J|@Zq8Zk9oYO9BJZ{Y4fpX}98Ea<hpnf(9{B8&UiNn<WE(#9O=hd2Xt45>=y3o3Y9J5Cj<"
    b"jtmvZe1LdoA5d^Fp0^jtRSP?%V@EEt43iZWbDi*}(nbkRV|d_X&NS@uueF)45dt+us1t$!0GN!BV(rtS<$YmGU9AmgzRZg0@w#L2"
    b"6QC{T{-rz@4gc2lw+QvF0jt!-)}5E8SrcWU<G{Yua*1h)f%uEapS@@eonc~lKav+m^5ZXjzb91%7ulCQM41bZW<DfW`L*?H4?ZbV"
    b"+qD;1?EE{z*jhOS)Qo54BBS}*P@W{4?9#77`yXLO#q-xn=)I3GVsGiI{f_<eR&bjM?CRQ9{lkuBGjzR=n!$N_d*`^5X`cxt$*t_m"
    b"d5G46l%jzPOxvpFW=&M<A^*RNjrWK$lB76++j<1~B+7F}I<@u1Guv<<XfB;Jfy5HCiJ%Ic@^WX?un7Jgg<4RUJD_Np|JQR?P4{>n"
    b"6=98?+g9~hnOFs<*K-FU=*2w**Z|8PQmqqhX}<@C`Ys-{y9muY&mq5<1fM$s1ZvI086Q}7qUZSLxU*ZULlFjx-8}4Hg%WuYVuTeu"
    b"Fn;+2U+ha4x2EH!>(s_P_KN1|;Q!iu>mo^D-~#+9F+#$9W9SBtHw>T&e(_7a@OB{HKv+yf=#4=W%l&FFnpKl17wFMjsxYr@N->zU"
    b"S4=bYRa&|540DzuMQ2W{YB1&Z^|g{tR6oVnrm#~XI%XDHInN&0b?;&6`z2Q>4asgpm0tW2CKT)q*TJUvO}7Bpu<h4<0k-uk4j8Eo"
    b"k7@MDXOtJTZJ+ljxwR*G2zav^%0N{6nkx$EBrD`$VF8qCh*yS2ahPtsgIA6nyt$vJQA~_}(Mk&vz62Y0XG)~ja#BW5OdphUrx8u{"
    b"fW?B}BlRUT>8&sZ_lRFdo80RX-8B;q4-1IdrvqjR4Z;63KNh^km5IiG6I}H@jrIfhF(2mnN_!og(%PP*7W{bT81pm;*#Myfi)ri7"
    b"^CPjo3Wba39$l5$Jsh=)G$NP<zCkS1LYSw0>b(0P5e(1!**ve4iHxWqJ>!b*Sznm^_@+%it^G!yu_q;ve|GtoGQWEn%Kd$X6v-*T"
    b"_xu52n71w=vIIx6Mun~eo0lx?5(Y)7rGsa4g6+K~W5Evo!jqja(6>_G=TpL3@7jXtI#2D#rZzXTB!dPgrEjXlSv7dKF1S>$RYfXH"
    b"W)?q~X2&gMCM##6a6BGqTa746`qLj0xxPKYSdVh?;9KrxQA&JJ#m*x6+}Ce8)K`fAGC&>^!_jJ0#pADyXJsHkOp_GUC^uh0D-<5$"
    b"_i3RaW0KHps9&PXWV?-Ybe$SjwCn<ApCuS{hsc^p9i1>bi>V0POP<reSJcVBop|x)o-RVvp|&F;`}dYp<D2+gZdrQ*_PEVNJw=}H"
    b"hTh+CR2$5;uLB_8$pZbAw^{;;WTBM<Zh=KUGOoHTR&uk3nsaPEcd~r6Ydbau*<1gUrz!hMe0_CvcQ{CqBBvV03yLVY`dJLz!2e$o"
    b"I&;AfiP<JriV6s-LD}O*6d}$&d|;bINPcv<zR>UvltmhlC@MbmlHgGL0h@>~@w2vj)erSYVY70Z2gBD{b3@fw--b)Vy1&5%rVKyx"
    b"To?Nyy@uepLLgo^n$v|uc3b4F_Y%QO{md9gl=oIl3^x(Vj=iGR#np3ypwU(5xN&3EZPHa(`vZP1{BbMy%j2JF4@>{MGZpV=#*oN^"
    b"IyiUN4goqoxf)lRv{j;&l$<A%EY1|Hvo=v#AE`({ul^E+po7x{7PY}m165ili!FL{40BU|4QT5(w=p{7t=ze#c31-C8Wxh-qIhM2"
    b"M)R-H_Czyq8_hS-E?NO)4lwj0bK0S1JRL__R$AgO@v%uVYyH?y=UMzAHEvG_=!)h6(#4PQHltPHn{n7LOYn-IaA8NOQyQ%oQ<x2j"
    b"E)0x8R(qkiwf(=)ACqV@?hu5myPV9tDcfGY*``XA>y#2M!?U`}1w1pbHR)<h;Ek>PL>+>XFWWl0G}GiI!Wo&OM{|pYAPj0-A=yGO"
    b"c<QHyE(KH0g-qDT+nK{q@z^%A91N34nj7Vc53_H1cY`1DB(-U+;`w=HmR0V>vbhb|%%5f+dJR_wi^=DoY00)GPX?sZRWfJ_?)KLf"
    b"7^mS@-TX550J4Gq@e|o%gUv4g>N^BxZ$t)cZzUK-sF`%}@j!ef@2udsyv<T}Fj+y0#NV_8m1^^?nWgb?^IY3EZ<ZS<TRXM88@Em4"
    b"{rlbK0o<23sRZaupHYGgvj1$gEtH!MHy2pv9qe{^uFk4|y%L<Hh;P|lgHg+EZI#O0tb<xViw(>?SfBIr&N+_{v?inM(MHbMYe^c&"
    b"Icl$7goHz|FxaJU7z*R(z?{odIMRjW`{EBVhuqO(D@Ja>4+K%6eV4(yH0obfYAC3<w!=ZYNY0~E#K;Q%KCXi0sh!d<s>>BK7W^*n"
    b"7oA7K23*}1^J$;e_*DR1F`qsXuE!svx{O5xaey_q(;)Uf`L?co0N}M*n#_vP2as%c&b-RSSSnIqyr==fHnn|JQX$qZRfVR4PfEmS"
    b"YM~?}oSnq880+<0MYl@1*uP;1ioZRpU-FQJv+p%H$Nl$+9*+ru1?%c<hpZ}M4b8wkd%nHA-_&fKAazG~jw!rBTpa(lXUOfnM=uIG"
    b"#M8k+?^6-B!9dzDh?I^uQX9_+$@T4blJfW1s_HH40P}Wo_!^cZN+pZ*$HRnO<>$=$T5-OTrg-4A0|ru~-Q3Wjhq0bF{U5lm!+B!#"
    b"@xIw)zpHm6zyIW!;+%mK$v<-`OY89*jDxK)ImpkU&h$Tv2=+n2CbN*!Bh64Se=8u8f^|q?gbXLvh<oquBc7%E{xnt#?8D=KY>gMh"
    b"?9MAr_qyvSdxhM+^rqi@Q;986`77gN6hSYJHxL*72-te^nFYWyW5pHk{U0@;0ETMpf*R>S@p;IBOgg--=yt6CTT{7m$cICiIkx@u"
    b"aPG@|DjR>R9qQ(wU)Z4xEkvmUoFmq%?A<E%!k(tG)lmgatRX%np<IhmGaVTvBz4@FA0yR$<gh>p213d%X1(r|qlw+PsjUsKe-_g="
    b"ViWCM;1GMF`!dKX2yT@eqzlZljJoja)0>+TekiP9dmiGK1?Ofl<cKdCBV}=ZzHb;rYRn6DuwbADWov;~!1YP`@Uw-uNhW=6lkR0o"
    b"FGv^bBqxFN#mLoqT3ncBql@2&jNNU6WxM0}@z~03T|C%B2XFjihI<MT_HMjc?gV6iy=mXQM;|wOy7mt#zHQp8AR)JiemxdM)DtKW"
    b"ldfm0u+)ubEP$2#PWIQ~CrG`kjrZ`l|4*=F_b-dvHWpV`M%%Pbqj$bkxX&T>>cDA>JGj8E*7ePOAIrIpj1b*%+UsAMcjrHJX>TVm"
    b"aWcPO@O5^GViK!mOmY%Br(cH~nu{kSt#l4T<1E>R<A~%j0tG?JCQ4HmK~`kVYsLAa3*#-2=fU?IUhY&p0yW5uAoWI8PJ3;EX@A;w"
    b"1%1p~Qsbp>bDm5k=5-Y7JZea?38CX~_9x0*FCkR5`~Vk|hMxyqVah$T{a*GHU8!?^SRGXWrXO5s(o1}t=4Kj`wkLyExlh<4#>1oX"
    b"zEek9oz==CLj_G1Ef$!f$FSk_r#36+0S>EH8AobE{!~0P)@!7T|Gl8Xg0&@}o~)UWnYMvSNOv(x{$Nl<{3sUTA$297X6$DVY>hoE"
    b"aaz~4;R^Y1#pmvD;Gia((~A}z7%y@$=)ENFupF28kNQ<{31j7~SeYGYCDBO+Y88f@EeB8M0Ngno(ka2FSY8_-LAD95ZsP}+eqBis"
    b"KF%Ji>7`@K)PqmP>@Ke%)a)%A5pFTxO=35%wEU<o3=kZ+=8x|f$ns*Jy%Xz~3=E~JFLlKm>HzEq{2WD}4vn{1Y*ix$@IJ$XGOhGe"
    b"x|w}pL!kG-`~LQKY^fo^LKsOUy>!}g8e)t`!b<pJ*zmaukDfqRFknE>F3Z4`7lP-Yp^Jjm2mcjJ^;u-|@RkquC)4|oR$3Pn1i&@3"
    b"894(6&%>HK=B`+?>eKA=(9)QEdQx-W{L`lP+?hBIknmS9AF#CEaDemb(*7jf?H^X56z$}G_KukjIoP18I(*(!2FFU|ZQ~~*dSNFN"
    b"@;W>M#sYPIb_~JGJ*NCjU`a_bo;ieb-OenyU{Q8m&62l8&K3qs8;OtUndK^0>ZplPN-AJL+`i`Ao-|A%hfn?6)V#cLf0)qzBk4D6"
    b"N~~qiL7ETXOb~TpgHnj4fY!)1=|==^FWctS(?Km1eudxbJi0bxLDK5otmAV&atVZ^J#*^h3<@HrO_{PXFVGcZUg|ge69=p7c|{vX"
    b"u&*=&XMTLn`%ov;TqP24>4*m}={O9>FHZp9IzH-f*z?CR%HZ4VC}$D4-`RD}vdEck6^r$o7d<)Wyu{dYkcV`k!^cgJ^8#SB(VBov"
    b"Ku~Z=jf})p`)XzwoK`k~Z<r2UToeiCy0UsIe9|^HK8Jht0(jq<FeS+&!wy}64>r-q5zDO$RqEiYqtg19CaGvss~92Q6-!btm`TMP"
    b"CjL(2Q-FRWgNKWI#%#2?Wg-X&pKJhF(ycx|WTax}y`w_^hP1zS#4{rXrfp-#xN{(=<OXS-&+FMI75po_;@JG`_IAO!+dakRb7Juy"
    b"Fd4=<$_+h>eFj$%K%TeJ=z9U&039&^i<sV{CCZ#-s-=7TT@XNz-W~CI*4?V%oFkR}(T}G@R4{sMwE&L%GS-%24S%x<w|bdGj_2%m"
    b"aT3YD1NZrUUgUCYZrb23P0x$UldW=`-as))?;u3Kl-3V%%L2azCJn(PQeE<)a5ovy(`y=Qhulz8L=`<po}nm<dQN2o{r~F0JKhP("
    b")HSlzV?b?)(}R5};iI^rRsK#HBF-Qh5B}9|4t#^D6Z&>RJF)UpU|jJ8_GUv`zp*PfhuI>V%Y1wd)j>kvRZ5fau@v5je@}*E?50Bo"
    b"y&ccRFie+>Rt*|^!hJ23<x~pZ)mY$1mL>ZiDcF!eNjI?CFtt(wJhIUP)U0+{<gw2mG#Iflm9o%M0Yha=k8&&kqbG#*(U(w5Ec1oT"
    b"(tzV`8C6*yZB9|?g{H+ZP~kaH015^!am&cW4mT=2os9eJK8V9eM=@>17H!rKt;H0Ff!!|*3dVxrMBR`?&Hl_HK1$MREzfR70_l{B"
    b"jL9x=%09?k6r9Agju4ohwQqMjM>Y9&+F2qY|JJ1BohL+0B0oSDhftYaX5W0dZK>NV?@sMW0X=|cPz45AtpSkq8EF6095cIKQS@-1"
    b"i`ovsiI(5Mz1;e%vtQPSFeW;>_q9{fW6#Aea?!)8cbr-QkF665fN61G`a2BczfP^AQSUQ}?xS*_gxiLiy_KTq3tF66E2deO^g!HE"
    b"KO5iBUQ`N!pfksGN%?T@i9}5mgKMdLdo`fr*yuzDn}OtzRW05n68$mL<Wv|kmsO)10arAisl*PrZOrI2@Y+;X&z3+l&GOs!nksd|"
    b"@oUxO5`TpjYA34~ah&Xfq7X8uZ+$~*aJRF>h{lzs()>T4isoHhu9%dQktcm+RO!@GqzL<X5VaA|#ZnbeM@)h_FlX`iR^>^t{jNR$"
    b")o0FTS_(hTWtTa?S#Bzi_8LatyeAY*mE#LDUC@)3v%xTOKDnbIxIF&B>h+%aj>f&@-V7(IK@z7?EJQuI6G)#j0oE6t3O-t3dskFS"
    b"@=8xbFSlqgQ<Dl^B)K5I<jqj4+Z%>UGb$o^Y&)FNB>tooV1kYlLFH3g_<_I!1!MW<2M+;BY`|<fG>t$v_LRWN!PeH<#)EgwV=L!;"
    b"6g0y|=ky<6Iy6Hh#2xb;i)X014j>EpDUE>MWt6*cOE~N>D^~)hh1@D*;aX~WX!dk%iYX(x)<(O@!=b!7f#AXdua4Gq5&i<97dqEl"
    b"%jrg0#dDvBvWf7BCqWach55}K3XI2e)3%hxhNyW9MtPQcu=}q*52mpAEv&{doP9>lfO<k$`ic8{%EEOk%jWN?s&tVoE*ifuyApc#"
    b"G8EhwJP8TK0S}=UZ(`5O!V(?qb%1vR{1?0$qLyCCM#lOx_(2HQ%doY5ToCgTS&e~lcX8SmWQQFZl@+Lph@DLL9rO~_diy~v(`aGU"
    b"X8>Hy7Bp7s{VHy)$kna&Yi^WSeHhl7pc8_=SST7L40PY9YVK)h$uve;Ss`I&DOz#rIUam8`+)2G+7qq(d$;wLSmo^Cn>TQFT~s6a"
    b"E37AgsGiZJ{Xwv2*e@0~2QhH)G}lPS8|$f58|(4r2)mp!xU6uZ0$aMx<b&5}X<LsD{6*V!8QZ8Z9P2oV4~;Eju1Xl3D0vUYEDjb4"
    b"X73Bs6#L+!#@enSSGz*L0Zgwm#q87bIh3HS7QTL@to{PRE1DvWw{qbPw828N<*a14CBqhq-mheQKY|S(Ew0yrt0}q<8+~vS%$J1Q"
    b"!t%K>fp5--gHa=st4<)2Z=*v-3j6z&Kc0FuFfl~{EBS#&7b@EKA)W0olbVdk;{ZVVyTRM0ynzJs>$?$T_4&A>vM~1?lTu=-jeCHI"
    b"X)KP<DM>^bU3mAICNazLOWy8vF1IdiLbsG~K@@7V{YMFfDgFOs>Omnc-iW3CSbpd7mx}$LGDWUWMidykVx18<5WJ&G&H}=$p}R%9"
    b"MQM8R{|!o0g_kY&OiGqnm`yt|d9MLh2*@pr8=J=~Z#7#p?Cy#};51vs`gp^)()lJ%8^T1*1x>sb!8_G0VQefkTO0l>*3qr3f6y@$"
    b"2Y1(XYM9UxI6rM+Uo(*<N6&wOCVGr5Rj<_iL=T`l?zzXpjB#~JaD!(nXK^QI==viaf9N_x<ENp9zg?6idPmy8wJ;4O1_Slm87*p}"
    b"lzMp|^A4igCNm}CFk1<fPEOZ8u88E$MJ$3_IiH(E2mgFTmB96;y;{_<kZ1^$vI$_?L5!NGwjKD^XHgN*h1=fS)6c=qL&INp$!DR}"
    b"?Ys>ZukE@64#F23D4Ju(Od*Z2-KE3)uI4l2w}1NI>iOcuLL76U;fa2w)lizA%QI;ZjqeOo{OeZ?35@ArFDjm!(SC=sV+M^ZIFDU1"
    b"!VbrSKe-T;?|XHv@>XTYN<{Q!fkf>6P(mfEU(A*#VN8h`bpLF7t)2kOTKH=LrxR|-_D=K4As=Cf0$(L*koa=WZittm?s3uaO1e{@"
    b"?y=USu6<z1fn*3kgMd{Xg0D0h*N)NR{AP5-@B<q%b^MXlTUF?!y@ku!@Sc-?My1C`#`Bkj%1si72Go{1r}>m(0oon!wT;A^S=dL-"
    b"kda}BWrFQ!b$2B1>g+Hm+1wJf27wR?9E(wn^eYm-nJ1mE>*`%AsU2b>h<pJWVAMe!>PC67!Il>Euv>iRhBPIChnG^;UjX46JCd-h"
    b"OPS#53i>VMIrh?XIBm#$*s(&}E0^!x>H#1*`j=666Ea0Cv&3EYLla7QqbH@mdz>@L3{#m<w{RR>^Dn|BHWORC%_?Y~q#>V1XZ1UO"
    b"WHmV;H*auxQLUGdgjJ35y}`9}yW*QYQ)~_ABhgAAeg<%%B9YPYOZw&z7e$ZW$VnMG1uwyd<>A0!^GiV)nfJlN%*VKbz^2rJAh?p2"
    b"5S}f%2@KYd9J3Xf(a`9ejK`TJ9<@&GfG|yS9afQCbjtkAc}j85!2%V23MWjkZJ}7;HQJFotLYhkC4cEqE!{uVk=IQn-N1AMb=J>^"
    b"YtJD^W^Wi!7|G~GLITms9dJ&-Srxb*A;ld)m@AY829#Ewms@FPB@lY*LcoVp@XVq+-2AxgPyA$G(f>>PwQ#Ga6-xq-&TY}W>bkJ4"
    b"W`X1JISb9()dLBY$_0}WDw7Ajx!uU}zq-gMc#fl4qq{vgq7;9zL;bMwljf#6Ca179`<>hYQn_%T%2hN0dZQSXaw|z>r0|7Ed`8Tf"
    b"f!n{15D9FnkXj<h^c<#`1%oR%z0EFj14E2}V67GOn1$b6ONi;%au?V#y{qwC4&}V6wIX=4vsVdZaO$k@8r<-|oIIcpZ#3q_$e+sO"
    b"QW`C#uU}nEp~apG>)K^XJUBdTulD&dALrnkhh#c<YJ#|cZ&QKk?Ih!U`$SURDtJ#vRET;Rmzt}H+E0%~U}Gi%<~6H$%>K)vXlP&~"
    b"c(}N~zI>E(bJi^uT17<TFd$yaWJV%WND8xA?<y;eGc<TDVx$+4`^DZTvn^p3mKXXvNx*4}=9r7thdZ^D573IHy}aR6{GizHtVpB-"
    b"X<k1|`a~C@*<I+DjML05zsFHfuB1N#Zf<F0ajlsl6ySD7&eu7cI=&z0GC?%|Ne3EPR3J+8M`T;O48NUlT-M#To-x2NBvUmT(g1#c"
    b"u#~MAa}vm4(p7!2MaRcKX@)jIg_-lt9wz>tblBI@;W8)bI9t21uyi??rTsFqBjZ!dp7_Om-Otg&_D#dcnA=qr#sC{ZD7l6ASi5ZK"
    b"S3s3zvqs&46Wq3^e64q6Ar2aM1Tj+sDKCr#A`SgIh^hzQm*}5}I}KK9<`f9HH-m6#lKtTdQ8Y-<&Ced^apM>jw1Q(cFm*j^tqp(V"
    b"0Oy}N3z$ugmWMNALB$oj21BR!OlKcS4@3=t%P)4*U2<&Ov4=<vq6M3VgtnEiLc8k+@?}W*X~~P}KwM-sUXJmd7@<b=&p0<mr+}Yn"
    b"vF)oZ6t#!?s7biuaeyBDIni}1+>DVVR`8iDY(5MKVoMb0UtJ6cvzCzo=a+`Mb7c|%1Ri?=5V*Zj`N(E*k~K`4Q{gk<2So*d-{FXm"
    b"c>%R|mOJoWB<2OD`^iKBJ}_mGI=ocAX$qsXTLq^+Ztbv%TdnSX;FzeGD8vBGf{}B90K)2bvPFkwZ!SMtOH;6mEZFDXBZ_VN`E6}8"
    b"tp;1l;OBAMrTwo@fS-*oIEQUv-<xaUrXsBm%aE9nEHj$(dQzjC$b=!>b0;30893)~P(t}KfGqcb+I+iF%H+SfV!Xrm(~*YKa}pvr"
    b"D>Ael4wPr#?U!ukN+OXiAwMD{@Uh6fbJm&DkphPvopoK$Li*4hb=7*KdCH=C`z!wE3VLI#tN5CSH|xGly@79lYjB3*g2O)Y0KP5)"
    b")THZ`_~hdKzgX>Mm-L{CTV&7y-kefd#Z|+xF%j9N$Q;C5jbQJEx0qDvVK$+lL)CZygrRwumf93bbVTPc<wo2GB~(|-%>;@ncY)y$"
    b"#+X)XkAzb2`)4Xe#Ll%W(amwI8u^!I%)1q6v%{<R#H)6{jh<rG$7|EW*_S0=*O(dx;D1U0{Ie&!%jVi3LP8{UBHVigIqr@p@o9^R"
    b"5A^7{e1zx3m$hzzIi`>{lwScH=#y6tqb-&9ksM8ajJ7Ih5*B!6%R^Q|(mcT5i#VVx5+4t&K>!SV%mWnip(B?$(U>DNp{^bRN~h@h"
    b"p%p*qb4|1K%JhJF|3_S1is6$e<-qfidf~!0(ci<&72%t@nDc%*!$bk@XG9agGLn5zR_T>E!HWW@{`cpCQj$_>{O7}l|7-iW`HN0;"
    b"gnDcZX@2;;=-!D&QKLSK^44L%26QedeTU8i0;oVKrA1IqvYCH(KO_W~H}=<t8d|%ZH6!{|Pq>SZ5#rd#zJ$oF8n|u;sI3OVL>CkR"
    b"J)Vd>78PYr_dv^Ga7c5Y`o_>?vdTeDcBwa*rzmY0`jArxSw36d$}MU-dF{_eV`<H|@}EHDbj!ikL6vt*00Hi7;1kO&2c$W$ca*75"
    b"isqO~5@aIRN<Iin13UDgpRwTf4QOCEm-hU6Z3TBuc{T4y7!|qhv*nX1&Lb)9DZ`=-%T>?ICzI12chadYj7!qLzKT|XlZ*ef!?-{Q"
    b"KQ~XExF&?099`{pu)0yKeNwkZfs%obg;7?Nhs6EoL4ZC}ox@M_u)2R5faR*1kU+LEJJmXiMPHR}qM#{Vhy$I?5gMw&XNlFWboYRJ"
    b"#Kv!Dwis)&P4m|wIO*z%nC*k?VwZBWF6zp~GKni6oXGu<`8-mVjF1gY%JILLm}Mx<trkJh&pK*|-ORZZNB8ez7k;J^45aA#KOReV"
    b"FciwQ??>}sa@Ta|Q5+Xr77j8IumB0K1CC`IN3{%25XwTtm8Vhlcp<>8(Uec??W}4o1L_oW`}H><bZG!2BoQ0Pbmeq?qD(siNyYcC"
    b"GI0aj0@w$SPcslv&uK$W?b<YhIAFRfg~{JWN}-Z^6qFZj+i_Z2%~nzRWet%(T&#_=;FlkXPAMn+q*_C4zC43hSkTJdCs6ajqIk7_"
    b"y{!>f0ZV+Qbviq0u_MOL0_2i%9l+R-H@%^soZ1EFOWxb>#Ihe%Fwh{s@Zl~@v4L$`m8bV?(4nHuY>f=2g*z1{3nmlFGch;6?kzD2"
    b"dLV~&9sFDmiWBu4Y+JfBEPX<?N4d1BPu`_ml^(lx;^kWOx?{@F0B-#bDvWWrWYQuA7Fy*Ryc7!qLQ9uO5mm12=7@$}us!?D%_`z>"
    b"ZQ+i^QT}p(|1VSCM%Q}EJ#kw31VQ3SY#N)o>42S!S1`VCu5HN+m?}LzygbHT#jt)U_c#$sBXMgh_aFut1iaphBJpxH$OGxRV)Igv"
    b"$r`Pfb(xnWI6ZOO{U?ao5Ihp-zTrxubU1QbXv%*>>iK{E9h9RoxX7gS#{-5U#9pRN5_l=^i*rN$rJt$CZ71&71ayrV?|^49t;8y|"
    b"2U5mP#GCy=|NBcUb^>^ws_40Dx_a$94@%W)kA{+*I0{hi;K8`V#%Gc9QB}X=5oFqNEh*ioS2~aQf13ApoRUdpY|)m<k^L<dx@5IE"
    b"wiiwBuAj+u<FKrfFXZJF_t6{U;eka3GaN*;MS)hzu&ZOXt|JXJYm`PvDFn!g2(y-RK@|ofkgDOdl%eug1%L)E`9%F@06s+79IZL<"
    b"#$L`PQuK+_nGf=}f>vjJ8H%-xFS@ARt<Qx&A1aQ~><$qOr&e{H(5Ex{t@>}!@35>^+0-S07FQHFH>UW_{zXsG+}IVZD*$srr!uH{"
    b"k5H6|abcwAJ&R)6Cbv#6uvJSQxNPPSA|_7p#g&;XA%1lWdbA6GpNo)`YRmE07ax*LN$wsUnJdLU6^K0lTTTk-SQ0-7`@@z^W-8zk"
    b"Cjgz`LWW)<5`68VT<ncN_w1}><jvS?$}TbFMZ1q@BZ}Dpw;wdOmEI<e{|9`M8i4W0M*&#8ja%4i=XC6HVXo(rvVR?YS3}?;pvF5h"
    b")Tka+Ct-*ftL-8X*|_!TkFd>mBm$|UawiH-;+A_{+>WdrZBEZyIkEB*FQqP>-Pa)=C;WD!PzwurA=#CB^ME}zg=$pSLnwGc!Yp5Z"
    b"4PS3mdQ{4?WS%tKO=z-Xeh=4#NSHMHT@Im&pb-IDGZw)BS?#@fa+S|ACCXs(BsUNPw%HfCi+Dxrl{+1I&8QzN-H~4o8!_09;S`Hm"
    b"&W9Ye_zy})jlZN|&ZV{B!=}=x2X+z#?ZmAwu)5az5drFb;Q7kUL0;XfE_54YFB6E2QumEN$=jlh@>^CP(L-n;Aeu#67bjm6xag6T"
    b"Qc0{aM9&m(>Nu?&P;pD-aDG%Dwyw>RQJ(7VTa~eA%w1AS#g+RGoy=b{HqLePB+1JeBuv~HdOlR}{t{<w`i#|Js*Fs9<!Hhe9VMqE"
    b"1X|AMplr&*kig&NO|E+p2Q7y3kN*h6%da!f=hIm&afs!`KObHzGEBNuPuRh^hsM)by2B=vf;VMxSVn+YeJ`FkbhHXf@y6aism^kQ"
    b"tBeFA-aJ=WU7Q_myaR+L#_i$b&i4&Y=;}>$dHYY9B92W(TAQy~5A6~a&HDb!j!u;T4SkJsaI>IP$0Zc7Q|tb*BDyFqPjHp@+#ItN"
    b"6pODkCsSOW%~9Bx6Rg3@H~{(npb3=n4NnXteho$16slro$^2*3Ji~8VbD0>x(}u6&xN5RVFT^Zvv`_$_OrwQ<c$c==#gWtlz)KjU"
    b"XXisiUiuZn;O}hrcGgBiC4m4k%oZ4cPvTk3xD$%>k|+$tf$R$0UsO$7t@V&J`F7z8>LutdqX3_4iwC1@RTu}V_2Z8&y?yNVs$Une"
    b"BsUbdfk&Ajoa-u_g*C^>Y?8v(6T3XoKj6l}5j4_i?X06CBaP7rToAV`sdzNJ!@cmj2o76e?R*z+iu!~|Vh;*UmfwIfIXF)@0LGwN"
    b"|Iey9O2T)Jo@GoM<&>_A5NWkJFL!UK%1^yv+r-K6Mz_vY+cI&&2#pzw^|0lQ^I-eAl;?~7Mt<HM4lT-Ko-0`_w;~r1nJZjQg!F>A"
    b"D}~w)*hmq@@>jTkFR~`uAxAL%fynO_KV$IH38sZ6qM69USu5)SKCq*QP^G7P*{UHUl|kl76_;Il4}{)oLz&T9%BL=H$vA0|<XFG-"
    b"yr4{!Qzc$i&ORAEf6HfUa34%%RetfAmyhNAi|rhcLr<|_eE(bCr_tauU|LFlQB>I11mlR=je6gl#tn>~W?+uSVQStWFLH(kbl}EU"
    b"rH0?i$1w;fu+2iQQr|TAuLKgsjlY<(4iLU>wPvwLCRbEiD6OA(wU#nao+HIdY<f#?6r~`6p)m?Gq+(F|vMRQ^s0MGLe1`(@2&w*9"
    b"Gi}o?Wcak+o9-+-z~Z`d7IeM-9+~k(dU$Bg$SeuqzF2Y4ZpRp+x8ZKsoeA=QvB#dct{MkgiydgzFk1~6DUg)hP@k+C7QGXHIryY2"
    b"RD#^-DEH4Y(?p%hwt=rJ<A`<+bF2}i8ey^rvVHn>WAHRDR1ED0)gbhl79;8>UeQ29?XW$50a~DnatQU~;VecMh0)vJXSCWLa}X(#"
    b"0KDu&S}vf68Q6az<lj-b$mVX0uI@wd&k=Iz^UIFqUIaak%R0C5$`n-q)DS6%y*(*4g$%a8l*&RMMIoX`4HYMLc5C!yP89a_KUXg$"
    b"g1kUjl|<fr;B!g=o^s0Bb1hi=s+gnOk(6zFG-jG!l&fhkitz~9u8Iobd(mBKNVjp0^HJKRRzjpY^49N(UeT6sm~OB{3>Xvltic?@"
    b"kyLQA-R3K|fl@9Y4~eYOkeQ)|86oh9^wJJe%p=3r0V%k&*^dFp%)X%MEMKdz?YNVb5DWOSfKvA`ZtzF==_8zub@RgIQ=MQB1*DkH"
    b"0hmMEH!LYbq~mM*4@=<k1wLD@RXq~2&JH2_t{FcV^k8K0J^6}82o6zHmepBzTS4!aN<(p!%XmIP-M<rVXkQyXpj10l(FdCrx?;yS"
    b"8z3Z(PuQO$+T@@A)nP&VyZLB)L7ZIpb-UfQBAEgo)<-Sn?caV8?N#Ay;JC8ZwO6u0=<embzhx_`k9WdO#wyxv5emn*2Gfzf+SvbS"
    b"BtaPSKx3$u$yUbi|3b0oZS#Ig{up7*1lE<3_#+suL$Kc~rlTH%KK;)R22uKZD`P6JWB$}I0#udVtgNAD0fU=d`fwcMPY;SQcP6H;"
    b"M0#ca`|k)K_z8eV=R;U9(Ey?IB^}TMZQ~n!$KmN%Z!!L!q{FkOahjWhMTXrk%b2Ksd0KC`sW{G=tfR7oHcNtGCk-n^sC|L*><it5"
    b"v3-DBCQBjbEI_^0z5IOINgtfNMG~{EBVpTT?SblBsGkT6!J_t?uF(2w_Y7ysh^xaqi=sRGUy3RS9(<4*&L;k)iP`MFFPu0?-<&xP"
    b"&M-3**@@=<VOUO`SnMKY=0_*`DMC7p$l^w%g!OFZCr5pk;zm@Xj)=AqqfMppREYA|PBz-1e$GpOuyYQuY!~CHGP{=I?@RvElteK%"
    b"ua29_n?L1FVU4<CZuWY{<-#fx?cNAG^UE`JV+AcsLFR^htdWrPxPc2D{0&w)L6(%MKu{l3W#kYB-jI=+mf!+<TW#0EOsgg#+1x&C"
    b"uBhR1v5Svo+^ts8FN}PkU;7jAHC{6%fLIFUp{Y)TH{w;X))YQU`xAx#M(6rf$0H;6%HacU1`s4G60RK6i-?IDu%_s)pw;?gdg#zP"
    b"(>9?(g(R)HT31~s=GW>Qdhm%>D284|rV2Mo2{i`M8)gOiBz~m7*05{)rk|ebf1;K@;@~J5QBApD1jm7>@Wj}s76&D$`&^n=_i9CU"
    b"dpFBwNGaxwhUCgFC5+r%!w7Wk!X?ReBat6R1T-|b==F}W0#wUz{C-+BvL#NkqNv|(@E@*&&htOIcYHTTLN*}Xp3)!Xi@Q0M<l~Ao"
    b"{r;9{QzOLmnBNkoLw}CC23Jv3_H>)R7!yQid8ODfe#xg?w2CGE%6OZtU1}#vr?=P4;4<nQ`ovB&$3j!vL&wU<pgk#f1}OYi3S3Dx"
    b"$jbc}jnE9S;g<?c8LkERD%lX>Q!S(?!`|}-Q>hWThZ{BxVWRir%{rl84m^+--y<jZJ1eXR!fi*m>{z^M=IVpA+*&bXDnmza$!GbD"
    b"f~tkrA+qm{t|I=1g)gtnu^y-<TY`@dpmnZ151V$>b&us<h?eTg3B@AEVO6uBvdt`J3+WlJ{{9gLwwhxV3j65&J)Mu-k16F=dI!RJ"
    b"@PK2!^8-hX5^t=K)pYA-yrYhfwSX{?Dc12=cBF3-Y|;UCGl0mm%5wEAQs8zd0;0@p%f{bSE^^9I;O^Qz?3C&m!<+!J4(Qg~oQ)3R"
    b"8@|j)i58DY-f04Xg4Op(k66I_kaS8eZ2M3UIu*jA4|LS2m|2@0bm$z-qbZQEtgN7W4cC8S;9;ufzo5}LX3MUEaH!(fkGG>a1#9p~"
    b"Xql%=Up{H;DI*BP;)CES;9KzJOzG`9@66CVaWUt3KEnL<x&91+5I19hrLnvshoF$MLt0;WtW9rvzqJkdg~oj6D;-O1m`744E@%O&"
    b"V72-#T@72W?jg1Wz|iIt&tP=qbjxZ`YS|iqE$jZ?O16)T7#`)ulluw}_>CEA@a0++vurwUPp5u<kDLX<p(q;M6JFp*X`tU()`VaC"
    b"c-Ww?uV!yNEW%oH*mIoWTi_Rp7a$9qB!l^mUE~^Ima>gQwt&}V&m~U%)gQG+ge7}5^1LQ1A)2cL3Xrv%n33v3<g+QDYV6D_o`<8r"
    b"q!Tki=RfNgdKh8yeZ@BZ1iSDs%k;j@nO<MDC+CC;a?h6tXw1i~qmv<Q!W=XSwfDkA+BY8!p^)`s^zw!ic~Vw4^HG#9DT@fT7=@MI"
    b"_l9Y`jz%Iz4BwT6Twma<cSH&Y&8P9H+y80A<OIKB7qy~2CQ9tXDn%{dGRu7$Cz+qX8}M%W3ki7G?0wO!wE}8Tfhb3|vS?C$w&*rL"
    b"Vmdt$a=jlFwg-wNv6lUF9v$hEK!fvH_sUM4hyxo<-pEWj%aEU2&myq-%r;>gvRgP=0^*iphGPNU6(PORgJi_1vjzHL>KP^7hPLN{"
    b"Ml6L=Naj~WGn<_{F*s|O?^U5hXd0m6mPFqU4QJccHuL#ajJK`Z@d<NCX_e>=`(xddffeA~?jq&hs(4c8IfS1La8;puKFh10w>nrr"
    b"GG3KIU$WPX2b!4IIMzlr-BFA|fL5tfnpq_vMMa>e@Q~D_OZq}hFR8zfiJB@t+C^32_sixBYu{QwBYN=K2mZ-h_lc&uPQHTnVtdi#"
    b"B^u0Wn|;6x#ezK>cNHB1$by@zmTXO=n>^GnY9M$m$S9*wAavQOt1F=DKBQq^J3MUu^b%HluS@Pe9lE*iad73e88HHBk(z}rQgpSL"
    b"d$rLI{}2};`e}4hNle$fcHA?=eFR4IO6Qf~Fb4Io-2`SN_whZjLGjRG-EU#|l*W@F@FaGRa!~T$ewxOj`FT^QLdf!=z!)slL0x3*"
    b"8BVB~kox+bD`%1EqkE%ngcH0g(wcY`UPNnyh%>L0d7<gO4)c+3Ix91Bl78&jHklK_$;0f9+k01Q&RKY?j!Bvd*Q<PNNgX<|C6tcU"
    b"ll|ywb6!LXU6d7hLj|nS)6b3M9Mp9W<yKbt<fnF>1JG6277gGbucSf&vuj&(x-(=s18-fs1EmV;ZT-a@1z>poBg$r>xtQGAyI2pT"
    b"<V6o|G~q(mYi+F0c&W+tYA{z~EVPPcl|r|c|AGh_OvLB3YIH;bHreI2`(!}2bD|-TBfK)|-cAeMnZ1X0&T391>Poj_nhlhAY7L@n"
    b"%cF0uSImAjnX!ve|Hei|*RLxZ`n>4TTDlg>^R7-R%MU>Zr3_UJMg#+?Y$t1*Ia~IqOtiCVkU<sTacnoKsQ$KZs{%H~8(z**lTp0y"
    b"r&ZF-UZJ2xDOAnHAG7{kP0iWtyot)r25&9bm$+fsgP~XF-i4#Mxmv=<22_(}I{B-`*TNGc4#60@$6;qQL!ym{d`lX(jt<G)Bj3<M"
    b"%iZiD=imW(bw))k*4rh?_A_~8{dOGCUS`I-t40_o@&JA+E`v!qho0)3qRIlMl|F=mIf$s7U%37pC`8DBe`EkUSH-<AHh>?+S+bsJ"
    b"GzH6}c^Kt(aWOZIJ)j9F|E77}cZjPVBY@%pIQ-tAc9yVpWE~YNpJS*cj?7}JMqi$qV)Vb^JbM+)0wQ3V5vlUln^s(*I#Zncw-Br("
    b"nr)P4&idC|mJT?k;>o6k*|c*Nm#v)j2_-I)2=N5`G6m0L!H_TvXpMx}XRB7DcWO=P(QtnVRkR$pu>rb#MV#dIucF)HQ4-OsxG-)f"
    b"g!PHd=ncRoYDUQ$_k1dnnbn+A1If;bN3uI8d0?y06>E*2_l=J6zUzHEHl0ntzM+zIF3|NU!+BsI{0mx=7WurYEZCp`niFQXU0J$z"
    b"<>vMMkUNwWzKT94_`#7yU+nuUrtBh?gxD=pWEwdZv8`@Ne*<-8RrnKgadE5aPK1ONY_R*%ZKzCDsK$WT2lFu+z%Za{>+=btixxw`"
    b"(r(>XM!;i*-aLn$O!vtz-P+EIlM>nB<K7mzf|!eQM7CFar(@e0>*go@6ca+#^Oxtfn!S)p<Q-vH32-R<(c2$J*{>ajG6*^A-(3T*"
    b"b->S1%h_RQ+=QO(tPWYiAuklOZTWz<W|mh0oUY_^;~D1VWkW1>fn~9s_N^x8b}$@F$9z^)$-YK6?+^!Q88bVWd601Tn+O&t`mh|R"
    b"Oe<YXktEjQ9i*|ayL}MxKbb#mi<AbpZx{<Imva^Ia_BdnRdj~B{Ad;kb$^{0G`+{c4Wt<G91xptirYolVdy6K8p8vi3rvb4pIm*x"
    b"{a}EubwO5AQ!);M$?lwf#5FM5%8h=Sw4D$Rakp{`H4fSta;T$Bx^U*Vt5f-CAGSP+_8Gw(qA^i$15Mtpzl-L8M~Y|a@n4^Nu{v{t"
    b"Nf&~UP_>r`WW&~1HVI(eF;n4+F>4`!`|ih$OYS}zgD7^SqYgJ!6HxjX_@0W-B?<nXz^wFfOz#!tl^!2%Kd+(XQ0Tvv=7f&N2CB#!"
    b"&jrfKBe6ijCxMPu=5ndm$B4EAJv&h2J!ay)@XABRVe~jk;yedOva*g9*z3y@V0Ip$eMsWt<!^*d&U0&6r-?wX3{mP%uBbAA?#<Gq"
    b"hLS&h?W<;DD^}@~o1DR|I??#karM;YA()H~sEeT4KlD_4dSzxrX%kNFl1!m%B;N+<Nyc`?&XN!mMon0bgPWroT`xcJq9<L#0k%L~"
    b"YgXci>DYK$*e-MTsmZ9=w{m{~i(9DT7L~6RdR>`Cp@O&{(61+?LE-<3WMAEs-w)3)$4I(e9o&Vm>0e469k6u7`8^@${mI724IjGD"
    b"{eCrocm`@*gj-Av2!Mf1p&k3qE~$B<S-DfpIvB9d#F_T-h0}3&&B(cz&=MDRa;RXZ;5bKY#4)zCd#DovG2NMm`Kr-So5(~(Q}ecf"
    b"L>bT8{uLsv!Dn>pS}ACS;EY@qY}!dYY1k^CdXqD#>&(<H2d{)fd;1l7f-(|>8XEUtk)j43GD^eskng$C0D#Jv=Fu3oVc8S~xr6M5"
    b"sEx;~8!fxUi{aUxjWnQ3eeGMs+dCdfSyNOv;FW0nQ_hTMK)Knv9V-GZYY1`n;upNaw$OjFp95A`DKXt;27h8L?8zGH1udsY$^@0n"
    b"I|1a?PM7&o<tnc~e@%u+aefMA+Y{jcMdkPjhy#eMji)=LyrKH#0QGJ~KtmekTv1$Ndb31<0?uemRWC$kyk?Kf^9c~NX~q4BmtL)0"
    b"GLaM*jSq+{M+O%fkXw<wweW>*nLTwaH{p|vOd9d-gG_-v!?Hw0H7}+tHIad`ji5vA8W}^O0i`QrF{4s)!!l2%v&B5QX*vudbuiu2"
    b"h)aA#`3WF`ZhT8cn<W&{4-*1re8>hLd}3`O{KV8XiOHog>6c3zgETnAf;ba%4R7|uD@G3+WI%jm3jkCq*H@(s6Bv`r=R|;-+|q!E"
    b"X1rfV-{?LeuW+^)Y6IFN#6L1uG?PW3Rfb(cwvG9^z<BP`eXj>yqIF)~RSlL|$4FKNFc3GY>Kfjciqf>;+Go;H#X)Q|>fj#HodWjs"
    b"|8upU)u)a5uTCsKVU3)xe>#ZrQcG>KYXMG?<@Aal3%wfGP)O;npNaLZBj}|jE+qeh^uQ92M2v#D=Pfg)x7s7HSZJ1~?BGv!Ft|H?"
    b"#C(HpB9w#N{d^pBi`EdFBU-uP&Ot<X=v|3)&6Un-o(AVq!`4n3+^Ln9QA)Edema){b`bLn^HhK0KKmfpYAkB_z4nFPRP@O##=N{E"
    b"m+l3rc{z*Wp=-S-hCiSPVF`~iOLOgu6a)e}i-FAb@WW}%HIL5Y>Jju_N3C*a0-ja%!$li5j7{5-50+c@90+TgCizdDz4(FE3`Gh="
    b"lS4SbK3M{TSd{f2a~DXy3=_Q$B~Y~*o7Ms|NU+^gNDc}E1S75)X4>u+h6d$*+g(!4JTKOHUa)!#^TO&Cf%8*n$qN<f^_NB+twYTa"
    b"J@^?nB~b~Uh}Pp~5$`W--n)-D5DlDcPX#RnWzL8=?F^3(V5hjDr<pMoTuZY3;5*A>2oQ_%!-MWxLO+ke#Zmy-LL$61{vvcC3Oz&="
    b"!r;2bo<Fm=pxuW8vL*wO(uNhsh*_>uZ+pmRa-%K;CkxOMMHOX)7dlL7n_nO#<||aI(Uc47DtWqf4CiLTkg2Y@mnj9w`Bb7N&=XUr"
    b"LVa88@=migApbu*lb5o+LkF773<|94Gyw3Wm@Zrv=(jO4mXJb}(Xa2wlWKg0w)$dBo;!Od=n{Iq^Cbhh;u~N+h-l`2x%d{U6b~WP"
    b"DT%^j`FzYZi=$_*z((Of99qzgMX+77n8JyXgwXwT{hk<C30vR0G?}_zS_`InjUqXO7I)GRvIv3O{MV{K8Uk@k!t{?`1pvld4=o74"
    b"@l56Pd}DP29zxWD1^XH}lKD2)385RqMoU$PyynIbAUe)QA~JN7ToK+doS?*Xi~0Vg?tqMRhlgcDOatA(FNL96zhIaPTJ*eIiHS5^"
    b"Ex@zXXAMXC0C`H=`WT9l0WMu^PbhomVOI(c8YlMzfnICMdFQ}@|72buH-BRmVb%ee=#9!O&fc8NMo;d5lj<wWsXkp~q~##`sFt)s"
    b"wD0zDzDJeY;H%?1>^b%Ws7e{`iJc!esp2of{9^<`5CQj%owXL(K9lGXFp9X-nNL_!B`aOe!g(N#3J2wc3PPv6B|P+_IA=a;t$khW"
    b"_|QGmdA90UKSMSeJK(#;g3nbX1@A+fgV6No3YdD?#tLvA2qtwLFsQw${uM@xS=rLbYTWI_4=F1sDPNeELwKW}mL|WAYgzB<;ucn@"
    b"t&Cj(WxBNZhz06u(#GgDd~wHNm5-7}xJN-z2-`XsH8;3vJr?ZQw)C5!Arm;Qhf)bnFk&)FJ1$mk(axUw-Tc_gB#L_TLV{uN{c+3s"
    b"gPdCW+zN1D6FFr}iC&H*Bh3##<0fRg2j;s<@F>H8QD1{gjC}n>s;4fn(k6Aun6YL%?{c_az)`EQ;KfN(et<f?8SHX?@3j?g-R&_H"
    b"82*>t8A&3!w2&Uc`h1DoDpOXB1cdW$e^*gYZt%R#p3B^cE^;TlsxA<LtRjkRJm@a7oTPT69gSE#+0>>I5?vLVOzz_ReIaXo{y8nB"
    b"%l&`QwKlNnO-;u)6$6Ix#OGK7v7wU=@2)AeR9czx1ew<WEDfWCmkSYF09?YM`rjNxJjfpsU_i%1&q3U;*5gY=d9h=W^dG+3RlTeD"
    b"A7ttW>3T$vpUX6rI~Fz5JcUj5c(Ys?=)lJCSgGF>qKis<YkbPFCIr+)3s0^(T#m$wxTzywZ?Bc_%8;8=;B4$}H6By?(KJu8Gd1H<"
    b"wLOM{tx{UC)jExLqVoo!XPoyot``+xZHPPi^=|<p%*7ItjDZFiKdxOS>b>oEFZZ>aGDRl=%>$bD*j^P_2VX=?6is%n75Eakzj>Ti"
    b"+=Ng^XgdL*0!1spZjzAZMNq|uR2SPq)<eTUeb+0mDAZk*j3i!na|}t7NW~IWL%LphcEjD;;MCE)2}evLRVO*lfULew!*C3;AkrvJ"
    b"AP<fOl@$Fp?AT|55T#na4!J=Zg%&1cY5kBWBLJ&)(8sUeeLBvRy^`}hYI){yRf;IR*=B?JfhI^jBMfb<2!+MO|6ZSi@tt{*IyLm`"
    b"1>p9CJfuM@;VkVuMNxno?{|h201*WP0|Wm^v^7vHWYruF;!54-F2!3XRlbz}t9{ULYwI<GLN<S7Q(dEhY<F^-Ys@d{Q!-8SK!11H"
    b"1+#2b!-#NCJdOCi;1C9rM|FYm;#H}6*X{r6SZ)&Eh`u#=97`jRsu!6O3)E#zn*Vg-`~YBQC?_w0c<0ElAwf;pj*SQkRIiFv4thqZ"
    b"rKc-p?$Wn1s7ce<;f;LRRTF%2)vPHQH_Sxj9BSQ68Y6b>0Mm=XS=DEQ&pWLIUJ0!{o`~cru1`?U<Ll<Fp)SL4wkx=Fb73HHGC12M"
    b"zzT<EwVV=)ur1%7b8ychhYdG*jeKo>cXAVf_N8m}>#s~JOczyq-Xrcg560%%Qi<5R*~6YNtmVu!S7@>(ZJwih^sRY63*eJ4n9JS="
    b"g);eTB|PGVycjiE-S2~}uy?kRH(RlHkhb&@rVrD&=)1$XUbMGZBY6qHmP>_OXC!A=)6(8!$Hvn}lX9fbi5er-<ar7W`}T*m5a9xY"
    b"MDWjn9|O&K_KIR=rb#+5M!GlVVnuSXo;qLgXn@g9eELXKPS~XIaQuLc5rUb#yE%2Kupe(eP2Ik6$*lJ;T|na-Iqf$a7&VZ+0Fe#}"
    b";1vF6j!3?KKlkSozZ*O}S^|EHNQd%--<%&_2BfR<Hm3)UyA1SHPQYeVR={xzjmRzF(hp%r82`={)7aDC+NBOs!5)tOE97qjNi&G_"
    b"3}kmgFFxz)f?ek0+amoqErP2FZINEWCj&1y<c>|+EdR00@_aL>>~$g~#bgvx2I!8peEt$i5C7ZMYMy@({okZf_JqO)V)g-whtL;B"
    b"+VQlc)-r#++WD1_$K?3T!FI|GZhR-GwFojl7RYsQAzn?$`76y=r(~GfypHB}snAr$?OpSGqm~V!UZJqjN0rRNCeSH!v{@-JKc-t)"
    b"oBLDB?9ZZLuW)QYEa3~Na^Dc00>x^noeR#CKSz0X^>@b|`%P+yJ21wh-UFdaM4-7(iqSHM1C98!x&_4jj{<vv?o?~>d%$0pnton!"
    b"w+$!^?ZJudE%#avw7OqII!jfHNCA&~)qa#YR}+FEB){js{VgsY>rVc>H{-c3BjqHB(NbAI;6l<hU!w8G*2t6@w6lLJMV6X6&z}W>"
    b"9<S2{3|Zw&GG@mgXdq<;&q}Lg9PqynLD@3vcsK$e_*h5j!{AT45eQ+X7TNpEW6dB0Roa}suixlJ{EH8{N3!MQB!BYSoD80|)Pbi2"
    b"GW-97y=J6x<MM+}uFj3nN2tw|Mri7kc*ry_;Vv?6lCM61gH=KI*h1rG4^AZ4+Qvx41v$8H;|8GDD5<Jg+|vCikn5nSyOUja8MSNc"
    b"^7#!*&j%P2#{EF*_^9#46Q792>uS>meiurvpxys37U!z9hw{yqB03TJ#{!jSEz<IPX+?MSw_4P7^;n*%ZpNaY18`_l{ONItvkp2Y"
    b"((H_<5NrdZX)VrZlorPOELuj{DQ|&<fhKa?ykS;VEH~?n`7a49wu4XOu)@d9KCB(6tKxXlN=JBdMHY0rpa6Yd0Z!@gR_~99mp?NG"
    b"pIlK)5`c%HhHyexmq_QLG-nCHfkq1qeZ=yCLex-kr1Wd`woRwMoKGf8pr*NptE(tblLg}eig4CG!0Qbxe&ua`=MBg|#%d1jP958Q"
    b"m$uNOi})ild|TGH{T~dZ_R19<-p}rYC5UWf*&DYE0X-lB>{|WnFsiFooxzH6y-n<3FlK+Qk9PRwv`=jV&>snALhKZN=MJ3#18DL+"
    b"B8xvL_59@p<UlR1G#H>}2y}A0u7};oGr*Y?V*sYiW8-9nI|H7nqCv>Sy}i@eQ_p0m9!{L*41zWpx+eB}*>=<nZMD~3Hrl(|aH7}`"
    b"IeXCImt)SnRF`%KQXv~2hS@GpLC`_<zsmxoR&!RO7FDen32#I@>uJ(V=$ijly-f%}S0HfmJRanxpS1Jl<x1Msf>N71TClOiC+_Y#"
    b"yE7xthIFjgg@Qa=+dB;KH?~l1)c`l)-s~cZAqquPwNb0qdusJG{!NXZ!!JL~H6~(PjSGv=9<)$7;wvQe?ENsLQD)y*^z?-#e~xP|"
    b"YQ%}^z*BUFsXkq$*#*{IZ7X;pTXRhKxvcA3pv#V7;M5M~uoOwZ__ht0iSMc8to<_&IYV^YJ?gsmS5an<SrkG1ik(X0z5YWfRvUvS"
    b")nX<A%>dt@w-f)RuBj<4KIhEkxbK-oVdy)=S`?t!U;Cm1*T+)5oM{+Ha$u^g2JtLe!n)%Br4ci=d35exK1eL+pY4%5*Rkv;_r5uu"
    b"-BT^fCV8pRSboeBmbwLHV}}*f|3=FJAwU>xy1R66=N-8a08Ec!X6cr*NJsSEjjS!O808;i(kuI4yGDL>CSR|m{=-lfIY%?-b{FbU"
    b"yRhAW&Y{Dr6<SIw%PKN6@}OipM~%G%)0xatu#Z%LpZ4<8(7Cb)9Z-p`<*}v&K$Z%gSGWM1&vV-ntDpRe-)y~uAhscl{Zf>DbzdnR"
    b"mj?m-kknlQ)Vc1<dCHo`NgF`F^Rgo0JtyG6>kD|F(vQxWrk@}+@z+oEz4y9sR;6a+_Dvu^AA;5s#p7OztwlNw4Kc4J0uik|zB#!5"
    b"X!n~0vK(Y?IK&oJn&Okb%yM?7FOjomj9fRoG9NXr;n3`R^x-8>!y%d^a&Iar)!@`B;E!F0xmaOLe|gZtZDMiI4i{%oAcr>#E|kEN"
    b"P(t6@GAWx+SScxG_;J9*lKtXO+<4=|)PbyqB?ss;vEI*OETD7?!zxHbP-sFSrnI=Brl|$k)I)s7!kxGH+VNtq;~FH~cV2ytK={)q"
    b"=YFS^W7f)RiJCeuM>q4ye^HaHtNDOGF3%uE+U@|F_-Ehi7OMYB*ivU&bVCNQn8R(&>i1V|J@MSwF4uCn^@XEFWI$V1pgUE4lJ*t)"
    b"u|6~5tF5`E&iE8)1|((GAJ*Al)Cr*l778LT3j^OK14RNj(=Wm!v=AW_YLWm)Vd()5`<GX)1AbUmMH((#CT9Lq7~rh0(pHSq-^>?S"
    b"5JznC3J9SYJh<+vw!1*WxK9M!t9sf`P19&R0w%r*{Pd(hfG(god*Vi~m8gN__%smIz|Anh|DuR^&rtD*_stTc6dOOXZGWmYyD;M)"
    b"?j5<q(Sp~=55Q>o^?|Yd;9W>L4{^G0Evuj{d;625Katm~!W|0@*w@GhPnr{X02<JC;$j5p;o{3PF^Y{Q@|hDRG;$#_x{78xQsG`0"
    b"ZVDLs7zVNf_H|A^rjdP)nW#)dx%~DPK;bh6i+)Q&C0W$|q$<{>pdXFSlH8jiBloi}o;3x_8>2n>;f}ds%;{r@B3iZxJu!}v^2Fgv"
    b"JJRoJ#-#CP7;t~<F1I^AKg!s|!2ky7K%^Ot29aLU=OO*|8I!u0jme!j@O**h_5g2zNWh4pC#>c#Lf`~dDv^mD(;uo$(_X!1eU^|b"
    b"1&n;-h`R~Q8U)Zmx?bv&jr;9G)R7Q5?Ejq}1T*USk&8@JhWoV-W-NDAHVc2hZcc^-au-zMvQT|(%e*tm>{itDBV$wLXeH>rj#$@#"
    b"5+kgO-Eg$&t4BUN-;C0jWz?Yld<@C-6DZsWdbGQQ>g(cg|NP>L7%#1a!&1b5aM)@Wm&+UD<?>#u=7LtGH7OZNIGTq%Zx<GnU*0~$"
    b"+i7I1C$rt}OkuNV@cP22nVH7Wx?b9Q(48nE=QWgH=+FL^JBl+pKw@vbq#E9L+94LL2T;AOSE{l_ujK-mTe4JETHKra(#wWF9oG4A"
    b"$kuK9<ZLV+uSi7;eG)N<xQ*e!t%bO09vp~mUNU*K%*qUf>;rCfi9SO7DX)h*OjWAEVfg?fvQ4YR;#Jr4HV%V{H>;DF6fs}M;3h<M"
    b"UAJLPex=_!){Cp|tzHJ_PUZd{Wgn3n+#`Jv(?&TcFc@X!R$Y-=^aWQ2z+SR*CiD}R9S^-c?4U{K5eQudud55qEa&<}py%9T%)-Mb"
    b"?shIt*3}qv)dP=i5iy_av|(+IL~|Q51hUufrEyhxDId5x=d{|$!n%nz#X?x%hEp0-LS012|5V2;fq9Z|CMa~#rA9GvbWZ#HPhnX_"
    b"Kfm@U#8o!34?x<z1O0csf%OMvO9za95@_x$Q7S=?%(^<cAzS9<<X{vuoY!2Gv|F=c810v2GO_2iI1)2wR_R{!2p;mBBbvZ8QX1~("
    b"(cc*V3sC{-UNq>TPrepj3-Olp%^PVmdn=7r@xy26UvhqicpGOon*FcEC#WzVhYKaaDpT!pc6k)DnLaj31u9RSRbKIZLOgKPdTM~p"
    b"&1o6D=~S-Tv-Uis5>wjduL0G19Y}daL9u(iQQ5w|xMU01<;LGy?O*I78Uq7LVc1EGdIt#NzyNfFIwIcN@t|(2`T<rb-X7ojLTB>_"
    b"n0_={D8aM{m3Dll8Tt9~Sz3O}Rd;OySk5PUiy%nnuO*5QQ!$Ydn=?(SRfRTZ--JK#_4U{ubeRe?a)(4}oL&O0_p2FNk@4gUE>5L0"
    b"M^&zTMQXo&vqUzRQ%?a-M$EkEIpkR7W3&@t^2K%`TQ^p*3;E05y+pmm7cW|hWcZUU`A##W$ppbA)g^&0!HhD*3H2TdNSyys^0X2e"
    b"H~FiZkh%Ny&lO`Ppn*A)GOYT8bE>;UlH_*@2Qp8+4IFkKigvGNC6VXhX3#JCt^+fgv9jRbImE7_*}7WC;CJRpz<`XHBVlAa)fV8n"
    b"5?DI^wsF<T!ecp+6B%=hHvQ)~r`b$U!@N8I2ih_lF2kMrpMm<bVikKqFVFRT=Pjrp-p{A7IErW0J+Gf)bF@X0+F3?Nmw^{zbT{mR"
    b"XA18Y*)`_40+>#ECXR8~u9ez0!1czE(o8nDfIVg-T3}xYL+AD1((z!3!6yD20sp4_;#uqKDlaPqomRafAt=dn;X4HIW2E<Klh?<%"
    b"{%xfRjP$bbS-8&q<GIycp{p6h!zxO<n`z#CbiPwXTN@8;XY(Rhm4A+wA{h=zRiXin+WB3gC`;TEMCZvUn7&9x^*`6~(y=PVEZUV-"
    b"bT8aOV>J6~Z7LTC`r;9GU>~w>oY6_i%<Fw-XM&_2z=-6~se#lf&5U!f5?g0r(69Nco7D~a42<zNue}zEVeh~%jl5!h0C&Er_CQ*j"
    b"ia>AirQ%@-9xhgzK1gMqM=Pi&5ncw$4l=I`5d240r=V~9<W+{SpT`#FAuN8bS{C0MM)-odD~YPS0*e-AeZP$;1#f3dj)Nw1IrxOj"
    b"j)`TmkC~Xq=jv8p8bGCt^s<Y6$`8_ogt+P(p|XMTs>0@u<^;_Yc1VkMG-FG%nPcD{n-Z26p0()0t{s7p0fFDekC)V#`J)F-*cvw*"
    b"-LnV(7gmR@o#K<sC3sN_IBz#+ukE^cKmMdLqWv3e0x(parysJV>=`+CX@p@O1r%(gNaH126;U$cEmn2eH?wH;Mb>}{&(xciMwAm)"
    b"^Vxjn>jD4iLw>4{BKiIe78~Cc2rM?jWZ0-$gnZt=mT9}NyRX5Mgk>fe-f`Oh55I-nOJf-^M|~h}BMcz(j;X*QS>BT^pCi57WBeH0"
    b"4zC;_{Kt~>y_Hb~cW%Naqi8U;1lLWJmBfGmM!rfBPqfvO&FUVc>tL^cC0EXV?3$D5DJeyqZlX8E|G&balWa_3r}rtx79S@a9{8Gz"
    b"=4w=jyf4fXa}Rr_Kjt^xTJIzY7*$}{@&Ydg1&&dUV4l(u-KwvQ@QA@l0qMdP;(h{gqfmM{D(tKXjiFJJ$)kmJ7z-a|!Gto(W)`*8"
    b"b_TbdgoC@Eu>VXvNTD5F-b`&iT#r?`GuGR6?<8I`Gfh-kIy79xJil+`pW_h`?s&U47Wnifge3Gw%6!vmG*1OzQ%s__<U6z;&rIhy"
    b"lqTo-z&rVQswH{{w}PASwp`vGxS=NHlZp(|P9@LuR8`z7fSoR?|KVVFTs8Pm>uWT5O=JX-hd6;c_KFszX%!G=k(qp5q1b51PJ5fV"
    b"9AMlE&9+DS^BPs{HwApZ6yYQ*&u?=2oS+{Q*Nk(ft(lQ3hKFp>^kkMSbWczSvJ(-4VW)LfWzi$Hnx=`A2#UDdkx1pf2R$o$_=u?Q"
    b"d$FdB(l^95EcU5D|5{?;7=&T7^?ZSLFRZF8CqWy1Mvh~s6Og2TGUAjjO;*83DKFRA`2sknd8DC6#)ji$!Jk7c)q-J)uZTs9ZZD4?"
    b"SQwa|VrSCjM_RD&-$M++BtWC8%h`Ab2SO!MnTiIK;lmuUJ&i0mgarSuCQo0U@wg`3&#mnqHi96g#sFw%g(!Gj1k}9Cx7y)BWh6cW"
    b"Dpyan?%>j#gZKmVVJCYT74sw#bwEUm(sx>Vs0dEIT(XP^S0<Pml4uj+*ezaIF8&xXn5)18gN20PZ+g%&xY`K>NJO|`b5{7)P7k)Q"
    b"a9?3lP&?hT3ik(12=7&6<*87C_NPunZa+yv@Yz%M^>&|JwD+mxqO0c~Y_(Lq+Cz5#w*WJwW1*Tgxc*a|vc(bw`?Ss7recdUdtv_a"
    b">o=i^6zz6}S+oDr@+Q)!w4g}68ZzgD+9Nd{cF4CbX^$#dhlV>J9S2Drl@}I|^|NKFpK^p4!+4<XQIL%&PIUuL_eS7h3M)D}ST@i~"
    b"p;;qK4tIH{xblR~3!occ;GNr6H=K+2vl~?&Zp*WyW(BkiY%;xm16Ht+G*#w$)R8VCJeYkvNw%%lG$Tr~58^_Qrs0~##MMpLgB0j#"
    b"?zDxf>$c<i-z6DelXIBIk11OFlj_7v277ElLUd@)dZjlWF#mQ8>~#(bzMDPZ)gbEXx>~FM^Py3_k!I%+^<%};+l>g+*vhbYpKMHp"
    b"I1*&;e+Hk{WI_X*?Z=0{DK4KfTiPT1#cgj38n}o;<ullOejGS_S=c6mv-_=Cj+_pFb*IZ$q^zs}cz}65q?~GxUO7Otb^p?*omKTk"
    b"VsSWNE=W9++YW{pt!!nVr%9tKj87HzrGC&`7*~+x0U#X8T72_RS2S({k>d#G0uH`-Ka(ejYqltz?Yt1vAuQarAkh1xN23=XlbB%w"
    b"n>4Z*=qY>pOoCf)b`){&4ru-dXY_OalIB+afW3RS1>}Z~Qxo}aJPq<5{MooY*Gufd$k))VaFR!%jV7kLTFfA9p(1VqGfM0F0{i^@"
    b"BewY6{el)+MgiO+>Nhrh-q<RbWInedD*@!Rx!6p|AB9DlCYpK@HbCm>eGcA6?3iDc_RmOuc)X?RRiF~3$81A>Zm!x`v1}4A{7~$q"
    b"!|D!QkZB7};#_A}BNq8d5P*@U_pyY4iCYS5swcwmExBhmA#5aNIr5XOk^Q3xlZVCLO}mztt2ePl=P`70vYWDVRDOvq?N-VSBIp?X"
    b"`dQ>%z!~WoI^9bv9KGEM_)B6PdweK~7kX}oE%4;J%@;XHNZzAGT(unIT1@>M#Hmv&j0a;+*rb@+!Uxk~T|Pb<Kxi4FcW|@Jz|<I="
    b"i609Zkn{49+I|tn&qjT|G4osRX)DL6_Uyvp8aVtbQsf1<XO_oNvq|fLcUipm%a$d<)d%Wj2b(9y9R|dwwY&*^qeG^)(FSNjg6MEM"
    b"IB&a+0i8ITOpV;Z&1~Snr-<*jK(0pQ=jg`hT3PhYS7tqBd#kiNHVCKPUtPU_j@!@gyTWxKMk>rjd*cQd#x6>fGd)=(krNB~dDq>="
    b"C>N0W&kkyX0&2t%2FjyUGv<9daKWO6MyUV8t?`68<!()K8ZdbAsKWrL=Q~mn4k4Mxx(drr>&?NU3G9uZk_~2yTDdiTC##7%dRd7z"
    b"$DeF74`ma;n%2057A&wKd-R2D*y$!E5*QW@WhSHRmM48)%CZ+fG%{^3xP%4?p{8Mb!ta_GO#&L*L$FOXcrqC1p)mvo&{KauyF{?{"
    b"@rW<-;bblEEQ0~FXcoP}23jD2Gnvgsf00)^{h{Wn0yYKS#Ljz`Gn7<kAJ}S063%XqPZ2Jid6Sd(8V)@^`+NZ2cVgc*_vr688?0@Q"
    b"X`Lx7lW3o^*%>)d4L%0Ez`pp^TmGEYXN?%RA<hQbaR&v`-A8iY$k<_R-#FHeqI(A-{<$pJWv7Jz(U0@go!9d=3&(U{+p)Sf5!wHv"
    b"5!uuG=ya{$D{dB}FoBBP)25Zm9v#)mEKRFawG^e&EQW!6)B^a&%>_UFuJfc@*inT%r|HC3o2TpnyEc*5?S0q#bYOzX7R4vZZcT+k"
    b"o*=k<@3-|hSVGbc1y9^xcmpZ-uc5`=@h5&<q3e8cHo12nLfQc~Q$6T~3VdM3euw+1Tjp*>!nSCFV%ZZ*WFL8d40$<sQ2hbm&eiX!"
    b"8lF{sU&I;i@_+^z;Z^{?Se+N#DMMJg1(}{o=K0$A!9HzlbY7#Ww#H^rDi&SLsdZRsw*?*{=*Id$Na<x1V5{16E44-jrC>SnXV`Q5"
    b"Gr|Q)lv1SSgXqQ<gAedDKoH6~Y<v=@^|hSZdn>66maGbcK1p()nsBF?v=xSmycI)r5jrCXg{*@)GgqA$_#H0oOOba5?wF3?hgPc0"
    b"-yQAo+X3wQ@Mb>4e^F@7iuqPMrLwbf?9HkAc*F>9u!EzE?dw=kk9vf6M2<@=-J#JD*tGXA2iaFZ8*>JLVCT{0qqI$&Yxy$=PkR&|"
    b"V#2rcJA`O+rn{Z0rDp0jl$WhE&g@9|)<D=kkYNJXm`Se|H1zms2|h$v^T93>8!N{9TKxjHHg&55L$+oJnSmBAZ*T3TCB4ks?J2~V"
    b"bW^4f>7LTM%GhDqI#Do2fG{Hp+T-Coy!v1BJQ-pi|I~01$&?}{=#T0o%2;v$jEU1Y-?%<n$;JBMEUUjv^&IGZCs<SN%Hbl!mbZ7z"
    b"L0XW>tqAc4XhA-w_mRg9!1=t`e#`4w$cS4ko96!OT*Pf0%qRMh@Z40|3A~w!{5p&dyrBxXN)$R^nANI~Tr*gLop8-8R}R~e`{0Gp"
    b"X9E12^qNzIh*S>YEVLs!ZvISOTc-Vg6IN96#ho>?>|O5$cU3?sIzkHqLsE7IKk`X?J8|TJ(^fbN2IALMu1t=i-Ue8c6zXUZ8C!xC"
    b"aR^}qF3HLgJ>~zox#alNZ(JMr5C`9v{aLP5-DX|TJX1v$^(P}ZXh7}6S2IU|e|@mtp=`Nh<dX^knD}~IXEu6M2JdvrAdX0v|Duk2"
    b"Y1%xAXwQ9E0q-o*U6>JENf-fxPaq|9Fp|aF$EB;9-n2<Q)$u&xS+>u0uwq+}E?fR&M-T#bL9#*I(z(kk8f%(IalkbQwC53^xs&#;"
    b"*?Wwt%NX5A6*lv=#J~&Ry6aySSjPys2^Z(tyL7*C@(e?H;`wx)#EZ}2ya+~y5{NGH^h1nBYg{-M0{XB&A>eMg69?HPtEh6dQ=>6D"
    b"xBHI1E&;5o?XuZP3BI>3#$_cXQJJ5khfG+AS1KQMJW-joRrsavhXw(q{BZYamAxs{Ql&0T#)My3@oDUn7MXdpM&oJ12bb)6#@d;Q"
    b"mdj2q9cwRq^l9#KgLFzR3_SjFt-cbFnrEk2aT8K&9{mHI30C04SV}8=0oOBc*mJzvPdV@qhhs87lsN+@nD2*xhsC=;l`7Ji|HE~s"
    b"{M}u9Ge3Po&}MDM5w?^h?DqvfA}?$B%wHo*IUxg|9P-OyDHA*ASRUNX3yxy7eJ9k(mKF~gn0^~y7l5g}P|`m!LB7(-MzCAktU8S3"
    b"IZSCeg9MrTkkh?II!zN<&zgPlH2E2fYA1gA;6zn>xW=7<N%a7Aw`Rbx1MM(yAJmRx3x0nJ#P>5I&E&LxQA2IDqO*en%o2Y>O5{R-"
    b"P-6DpZ4*FgN7Ofe0y4Hi)KRwD3<NEpOzJY2E=+sWf6rf{cd9bWE~>SL^CzWH(3ba4@#TLjJ^iBs<stpZ>XKW=)^hm%UixbL+vILc"
    b"1j&f>eH7mHY&87p6n(~wIQ~(#hF1^JMCSYoV;(Ve`eT$*<(EaQXf;pwYo9+%^tZ9V8bef@!<?JAn!uNVH7s$VeXcCm<!`0lIxfoi"
    b"461>ryfsi$J=~&v#{>M9JvdCNqB8SRcXT{fyqBih32t;TGuDiAu1XC=jqKCxmec(%c|q?~SR*fxd^d{{n?SZgrg)CZJ)eQ4UW%CX"
    b"PT6g6V!#AfGnoeYAzmL3L_IdmVW1f6X<?b|>Z@BwnR>gkITzrfO!Fl8l0m8a=ehJNFNJ;9)`TQT3;f}rRJNm5T2lgfGS3LZXa%h;"
    b"k8`FxSMKKg#bp1O4^!0lx!3wmsgtE^hdb9l<O*rGQTHSk9QNY~ouQ=y8zDCse3`89Gr3S>f6hCfAF?%o8YZcSA!-^j4sfBH8+AqH"
    b"^NJR;ek@DK??9XhXcVaQ67#lxljCLmgtJh-bx*n=wB^iAclY$(RjR6^k9uby@n2F30QpsUBfER#Fd0r39yJfBpfr8k1F}&<hOTP<"
    b"S1MaYrF%dT3JIZ*ftxVbJf{Q!m|Oh$IR$yRS;p3tQ4ZoA5H3BN3A>*U{|>=StZh>|uq!{di76}9onJk;VqPxC^qPWZvap-+ipz?N"
    b"#u5?&3=URtPs2<&jJzGry@`oj^u#4VI(~g<%Yu0`A|n{O9|Yt0!yX+XV}xqY<&p_?+Io%Ptl#%+IMT&LTM)Mov}`;a7nYykR7g&)"
    b"Ln0vErXIuWemabBQ*tK4q1o~pynzds%`ixoM_lMQKxa<pjHzV|RA5kmAD!)|JW89FpG>tW;J2F)L&<Sd=4y)4iL_n94V1-GX{=rP"
    b"Rn#kvPrd;Bec3Y*5Bd9F*)5^XXvl$pXrnB8>yEvy8#n-0qUrD|9+rFz)7>2U+2Pg62AVVd7py6DcV8d!;eVN44bQ$^w!-0YU`21C"
    b"Ss+cn!{Md1%@{;r?!wjBr(2(OEXAD_1X#vu%S~2BO87VU(L!~z6@sxA@wL^;&vYn}3M|cD&b&4SmlT~1ujDz1LjMW}6vrUkoMpIy"
    b"<Q9(xeZ^ZnZ{;%}2x@yo_oKN%DdGfj<9z+>G@0n+2UyG_6$1)>RnyCWhB2V|c>YN}Sh4q-*3C;PyrQqu))RdvqU`}5`M3cWmQ4Da"
    b"$`3ltAfk66$@(M9TcFW7OxD@hsS_@(cSRSS&N`imfA*&crP*S`%Z&9JPt1>75NDnokaFWc^PYGhcUInvllq_?nuNPcAp>7UQvCR+"
    b"$>ShMr18e!$kjb`53#2beKx-uIfzHZY-6-x*8i&oJZ##?&qT}+wm=jFI~=JLuxWj0YkTx#NMA_rv~(jdZ(lFIFz@1ueB3-x#kS{%"
    b"?UuE~!nfYPug%oIos|It)0(t%H~qe0Hwc=xBj)jr?jUiX-y%WI8ENjBoOzAlXe)`8c-_-!eVz5y{GeJLG!#P(3$-tn_)jlsX|akb"
    b"h5X<t@I9dxXI$r0h>Ri)Kxo}-8MqD)s4pCh+&hq#Z0nNC^N`k7b{f2a{yOZlWdAdTMy=2tOmrvO1k_P@Znrrw!(BI*+Tad61Ni9L"
    b"8GY*~TkpnJvN7PGaKr#iI4m(Cy*Uz&u*%dujqiXQY;lZ;<>3?*Zhw^ImSV*rkojW=vL7;N6R>rpB$J=J{k)r==5GhIxn5lj4veCZ"
    b"Qb$=`(Cte1H%w!g1!-q{jZ_FB(Iu2|VC3^sjMZ2b3gT^)20hOpsN~P8$oHlz^CmiLB=vp-g9^P;&QOtM-^p{4c%Ugd$vsfA09>c;"
    b"<(L9FbOsuL7bwd}=V^L8kKqJqvmkLA`!hOb_MWK%x#vGT1_7anYfg{9pmr>;kZc}ZLdb=XUazp4AP%A<H``ZAIr=l%h6TWO?t#L5"
    b";aXSdvjZ<0xq$#KBm8#$oj|dT`xA=(LrCnV7@5h<1V;v-a}`DF<=fQLBN3F5w1KS<CYZk=_vr!wAaesf+7Fc}ODC(27{FW;O;;4l"
    b"SrM0c$%eTVCKB+ofpOtF{EWAX72KPmcKym$a9G7TZ8@^Cx@o)YK5?nssghcror|cOg|u4r{*}J8VY-_m$>C+gfZ67$5LP^}8cfuj"
    b"mssy#tg8s0U1|Mwj4isA=C_EDoi_kV<M%vH4TK2!R5sups<0ko$Clr|4aA91QVNAYSx2s{^tZPTpj1@m=3p)s9RCVh;ZE7ntIad7"
    b"StxG2u4I%fjnM!f5ADkUo`;^RXE(nPf?QwXYeHB^9U?Pc+#=Fud~uHnJ`t~?znoWG{P#3uQg!R7zV?$Ztai~pCO@Rkulxf%gUcB@"
    b"Y?O;^t1)8E<&=fys1<?#;gg)?nHxP<2N*<0LN5dGvA`=kjiz;ono@OgH?Sz@=fYfas5#WvIlp=QAbDL>W9SS`lg#o6kzv6+nrAZ3"
    b"r|4NFsI!a6rBkj>ebuv)D-U=#-CfrB!P22}39P7LG9kp}*z@iJnhae#t;W`fQ!dUn{M&y*HM=TLjZ{jA6+zX&Mi%UgZbz=FTs%xO"
    b"%vSs-tar)_l474K4i4E-^xMYPfTZ{kp}N6d>{&>?A)_eZPFi&1#2r+*`LWLDH}B&1Pb$t!QX7j`cKL{AN@?nn$d&c{rf+)G><&_V"
    b"M!+Mn3s-m=k5P4PlreV0th3}d`e3NR)(kY0QwCn$fa3K$+0i+LvJ1ce6QKAGRy{jpPh(htC$5l^#jG!i7Lil-Ej*^;G5UGZ+4Lb-"
    b"R>lIy{xvj-$lX#0tt@=|DKwWBuKrlYgVL8)$@=+J#up$B#N(i_1HnV@)Da)LFeY^CS-tn;=bT`0VR=+nPTFg9{Bh8-)%&@eyVoBn"
    b"8v>dQb)fnw;^@gICVnlV;?WGXf(I3#n>bp~xFzruqZZ=g4V!FKsf)4q^!`ITebmy=kv&p>OULln?o*SI7~_M+q6bgMw>A4m_IY4h"
    b"0d869RB$n5NpYlAp8Z(WH;VM@$yX9g%ncw(cQ7aTsVN2C1|9H+r>8#!i|992(uMr|7=LPiX`;+;qL{Vsw)gbDI7mBU$E+<w@wsA!"
    b"1j;OB@ls<Dqd5G#SZ@m;9Z$pw`gYG+lF-k~^&{sq#AOhSDskvf+ajd~f_2!H_O3yPb0({XUDsAOi$KRG9MpwhEziJ3IAC2dQZbyn"
    b"VQZ_Z%5D;r3X<wy^yfMtRaw!qPZsxy9W+voeM9<g%}~fEJ5hmKm0)U#!SO_Nk=x`Lc&9q27FxWYvMsHo-ON2B%Ugr6qC-M~tCkuP"
    b"^mm;FJfC?C8Q_=m#B3Go3p|@G*BS*E*vh>xbIKn3F#QPw`i(=-$(Op%o8;_CUPz~~I7G-j;^=xkfO_W9i-A+b{CxBGS6jCgCEs<6"
    b"fq9G!K4f4pc&kLkxe|n_-G2A25E!p;q2UaD87<tc3mWY0?3$rfFlEPu=wXtz#~~is%DXp~99sY)X2_aX0L<h1K*e~hVQ{XS?X8Jx"
    b"RJh9WCYEOOVeK(UP;P<!W+c4ka>54y9v{>R{>=G;Q3#h>fj`fk&W{lyrg|2`POUlq;lsxR<LE<7%N6?Rw=aK)13#`9dwh$EBg3xC"
    b"I(X)<R<UW>Vt1R;$0hDuuv9Gd@sVjux6JxIPrS7tYDPe-CUbZ%Go#G^5rX03PVn6NuJ*q=cT3IdMSm*4+Hdam1e0`l$5^GYF-w_Z"
    b"vxPNkT0}jCU?O0QnaxrM5_6z5!$;rnWEoxHjcs+^6k*#99g<2#ol7%c8p6AsfJWhSJY&aOePz#dW(4T(z>}XG)#C3s=`DX|v|GWL"
    b"aB9)T(@Tgion-len@~Xw{oDN(KhKD5<T2D^EK#7UQ^wKAmtHu>;d>Kpqo4FxNTKoGHUE^b<;G_gEi|hWsU<4ldS_VnhiDZMpOP4|"
    b"37G)0hUK2}J_$`I3T~19WncqO5(zMh!CAHCI}RtFq>h^gt!q!P#S_&(!+OL4A-rW#2v4o1!2{urfgybv$^dh;dY9wzLk6l~gZ)0J"
    b"@@<;jac+Yh%u2fe^=>XcS&~CrDB^iv5CW$sljC1p3s|RCq;ThdSJW3=n;{7%`n9hRImu~HHssX0_9Dlh&kTrE{Z<{!8bjMt{!&aU"
    b"!YG2oZR_4nl<6tmDri!}?VcQGR9H`S?RPg7Ehh@T-MLHy;N{;Gg7#*iY#Ir;jmI0;TO8v=r6RwTz25F|R?mT&uhqwwm`I_4RQ$V<"
    b"6?6GI%?a^#PV9PESI)d!JqsGyqT6Mu7&mqY8QQnxe!`?Dlmhqj{%w_yI8d9ukDOp$j0qO&KZ0t-XG<?3X%lyQplHqH?L+z-z-ezI"
    b"cXeJ%K@{U^$_G=TXA;IAk5ty?cJC$<x&6DGeRUkfRFKHYamFqzcGjHJSJ8#AC3g&o(-YnSqBWfS<N*nlrmv4lRs=!^b7*`hf?UHA"
    b";9likx#jr%TMRi*Ixtz6%|76^yX$UesY5u76A3D_oQxFv`t`C#T%gsG;+Gr7Y<@>TF%H|8qTb$m#>6`#EkNFEokN@o4)d2z=LLt`"
    b"HVA#Yh08Iq<YqnW4>j!LDo;zofnMg&g`%pwVt`SmoUDdW{+*M)rVM<52_{4DB#x8>h&uZR?q!+xt;kraQxmu)BZPz$NX~z2GC-*9"
    b"CA==dBMNEeN+Qu{Tutqq$};6|z0?2_=Dm5q1bs->ik&OtEhax}`ieDca}IV{CB(*!^~*qH81&Sb6C;=8Q(urpAdM<-go`R5L^DY9"
    b";=4sXmH+OOLB$F#bU&bez7st<&Bj+ZJvzEIS#Fekyq8y^nS<Wf@Z;d<RR251kuK4Igw`I;enYyPxvj!xJm6|Re1Mv<F64_e<b@^~"
    b"BN;g>!U=oj`Mpm5%5lrl=J1kJ^IxoQ5_=k*JiEkGP&$-<&j>_<yT&sPV62exnk<C<fa|p)4qZ_8{95i__IB^0QYYb6bYR!vp^=!{"
    b"Z6tw4ZG}-R%lzFNXzTXny!soGZu$=)L>lGrC@Kah!`-CrBNUK;z55c}!rmuaQwjk30SNS^ZA{badlC@8(t)|h_0GNP{0-W$aVO=X"
    b"yKoO(#YELGBr<{<*a2N_a8XkI$0E_`sI6Mzy};X?gc%EPIaz9oNjtU2qHk1GR9DS+w))H`+47ilV=>ZlZ@GCqDykJwP#tpMK!2NJ"
    b"dZyzmOcGE~th<?VSw=z*OiDU?mfeFCbp#sFxl9xR!{%skS5v(2Q~R>e2ezY#TIDG%Mw#=-X}{4P4*MJ7y56asfFP|jEKit6W5<n!"
    b"pS$-%f>TBM>e6WZ28m|*w&A6<86-UtF?sSqAGDenPqbH^rs=ocX=g7gH>U|^=q&Pk;aP;7d+rB#PgQF~)1p0|G*&G|i)n3`E}BW|"
    b"16ZdA+gKc3No2@{Eu&%|{a6A$Di^nr1(s$(&iDTNkT=d=^4UWR6(;NI5}57qGLQVaY(;^983L_>1|PJnXs~pov2_#<S~jP>lWwZu"
    b"mMrq~0}jgLLLN6|y8OOMaX2Irxh%!hQ#jr7sZK;!20ZLD>CI@Lnsj|fzIh2F)<hHbD-1+!u+7@_&{D#^jB<rF@HoN2<|ZF4q0My2"
    b"3U5PgU&RD-cr5G!<4$z<!DU=&jsVxNlELA+*9ojS%AbP)P>-R1#D*>*yLENy5qszncE<FgLIEmk<-{KKSpJO#jFnU(2=gI*WhsY4"
    b"e{B}m^zT)s_gHyidHs8tQt)MDRrMPgvrc~de>rp8m!JVzW7FN56U5|SV6$;S7;Oa#r*ct7OfxP?9Ac$c&immi6aWYYzx-%5>3Rbk"
    b"NfmG!H{9%N&Y{v+f+8)q7bH<yI0-KUj%B~Jwx-@D&QLM3=FLpYoP@)zkT9g~{Q({lZsZmCs7R;UKNyM^XFScp8Y3x<M<r0UBQi$S"
    b"Mdnw*Uls}n`}_ujofJR;gWgWl`0X(HUCQIk)Hn+G5ZO$Om&PJpZ&yMi{)Aw9ERi@fo^+>%1J@Fp;*nlahNsTI4nJg>eA7OrCnIAp"
    b"_NNr+28hJBXD$Vz9JTvd3;!Vtm0P~I8J?0_mOISNH&+<+)%}>lL?%%F9~d6v&aK(R{qkEuItpHmm>FHQ7<GM#6j|uQLSeS`0u^q%"
    b"vt`N-PHS>UlLJv2tDek9!K0~zQ7G=ZRaM@lQHdfl5Lg)htO4hcTLcj}!&Xu5Avu1V@lebNCsxhnf*TNSp5p<wI-kC9(Q~)e3+dc&"
    b"Ic<`Z^;^!!`q>O4NIjLxdd?_-_T<}^0Z{aLOj;w~zfIJ)5#|dsD*72XaUS|xb%7w<2cci2#0)GX)#puJ8KWR33dak=%FiVhiTC;f"
    b"W17;hC%5?CoBvO_>UbEcqYZ{BBFQ>95*e-JS<!N=2&H<v)ov_$1CJslp*cU{sP1T%0XpSV;*XuiT#6_>a?M?%!SO#^eM$jQSe-ZQ"
    b"o)g{+6+9aJ{pYZRjG%U62#mB;Vg^zU1G9~`$>S<%Dg-1!F*slbZQjd$qAn{;Q(v#;xYZeEm(Mp|vU(ITZPqD_RG1&2xPK&SZ%(Zp"
    b"M~Z2QWB+w=k;N=*@V)AgC`NO<<iO=dN|~GLuX`HLlGRXAS4#tgmltd<?s{UxS=SdV`Lfl|)<#Cw%?r~zp6MGL9eP44=pAW>!(nA_"
    b"EMkJu5ez7J+H$J$ihFyB@ECm%2;I;aW^a(N5HP%X`{5JT^vVc>qL1M&KY~hB*MY+-iw5G5Ezk43w^uTiOT@E#5>$QlsT;D0IHt5("
    b"=95n<-KftwLph=l=;t>0(W62Ex2+78itUrpXPgv6{@P_I&T-G9T9zZEN5DYK?qFnjA&kQQd~<CIR%Hiu07Cb89c_P)7m^{Ia_c2A"
    b"&5YNt^r5#t>WFo)K33XP_@8QGBD8(XU4Gd)-Oma5=OQI|8Ex(4CD7don78@PpV$3awf&%A7O52=BH9qrcksm0e!g$Tpsv@FBowFL"
    b"`Czm4WrGE0d*4|r9D{3HSZ{yeBdw$=cG|vFkB-Fg77E2Pl<XC0=c)((aC*n+uAlgVl&rjl;jXf9LU#EEWBn8zP_!z+73yaJnPmBc"
    b"eb`p>cubI^KXDzu&1gVwk>@{zYQH$4D+0$y>$390#ZyD2QpcAc`gr&h@2J>p+vWICNjYe%UHLh9f_v{Fe2(r#xmTbOP>c#Ny%^5i"
    b"SL4ecxmRbA<W0EAzKS%PN<BCuRerxaRZWmDUi7;OMi0U<f+j*vkF(Lz`OWDKv(>ylW7wO^R_Y>G^N(SaFmrgY-vAa-{m=IAshuF>"
    b"u>|zy)li(|KRDCPUFp@(&0VcL)q*g+&7=S`H4fJPaWP)^Ef%hR99>`^-br^LSvPIx_S%7-99@ue48$gm8~x#{g#GlS!xjc7+3;M4"
    b"PwXK_Qm@3U{kS_vMl!^H=1?W;H1zly&s(`F-b4lz%X+6R=Hcy0qahN?wVPg2YhMCWvI%f)x;{K1VYXJj*C94F?Ja}MKTz16SHt*4"
    b"+_L-^lh1s+`3YmK0%quc;eIQ(e%yEz&P>2?F~JwlN7=)pB~zqCXi6LS+KpZ6LrZnN?cgWbX~zT#9kzZjhg2PSGYVR3$Gc6ZBP158"
    b"iuu8gJwFl=&f{GT>1^rIWxyz6Pqo$(_2Lf}w?r&kS)eVbH)Y69mvCW7s61T<X7J%fKT}up(fm(NtXtCx{ZPovoe#-Am(9B^daLA<"
    b"J0U(M-6ii&>TU{c`Q=oc7crEx*RU;XLKHYe3ViBxqW)p#nv5Q~`hbIyww|2O3*@F19H|Od>8(at-{D1z;&ZkG%8>T?g}iA*p=fau"
    b"20O~$BJs$D-pTQYjG1iyT{UM>pB>UY@@wk5%p7g0M4?ln{|xd5#Eux<Fyg}gh+f!80KnhvjgB+-rrgK^z!Wvk`Oo(=MY_?c=Ng*c"
    b"+9dC^jQlQSSyp>WsnYBST3>1MAO&?LEoljpuA_ITkNw%sA7@12r~tw|OpYO(V;R1~tl={yW>8&J09xq6i++nr|Kb;m5q@PN<|@AB"
    b"@z1l(E-VE%FCmy8c2xIuGf=pjG@_EUgZ;xE!7Q|7Q|9FoICnYl9TSIsx&Ku`fSfBTRefvQe{lS6-#}55$8BBC+q6EYNqa{mR{M%6"
    b"F>=?kH!Ic?!W54#$4k^E(ucL@!$L_G+|B*m==H5S0`oO*y>BvQ-1OO*EGNT)#y6(v2kn@NN_Eui7-$T!7Y$AD?+o?>K86kY7*pt<"
    b"*cl?f$BQ$S-{~CJz39dOHk`woRX|AV8<I`#;&j$Bi7~iG;yRx^;)}K@|6FLKj9-@ns;z7S4u#<wKz+fcM2pF>i&amO0w#T=llLN^"
    b"V<uffl@cv13~)Vny{^Q5TtOF^qEmjl9T{b-RPHN^wE@7Mu{DkbM0((B;UvNFK{X-Q+aWq^*8J@Jf9;&CILB!Nw6xMNrHD_yIlpU3"
    b"frV><f!HicR3tlI1;)Hs%zblDsNO&8Z2yOr18udK^U1?@y1&O|cNPqCxt{|$!s*O3D7LezF%8SBgj~2q8MfWY|1*U~uC!)JCi|hx"
    b"i6a^`&B|2#+*d8HFPF^qm!qW{N;cTL3*3VC4h@GTl3jmICpqiI96ix=zt1ffz85u;1h2=X^&~g#Tx2sZM_HYUz#Jc4!Co?SU+r#G"
    b"75Et7B-JsO-R8B3vZ_o0KJ=j$A{UEt)Y13B74OWlWM=58f2rf3TApDMZWkpR<0#;p@Olu5r@WiG0QXH-7Qt=A4OZ~aTUl7~EZZ;9"
    b"EhP0csjhIkLSkN*3Dpb~4iG}s#kWsxfb%U`_~EiZ=qTp}_h2sY-W_aZXz2{V6v#9H<_?6Wg9de5yWd=h7Z8I|>G<=|@)+cc#x<Um"
    b"VJWV*e~RCD47=~dckD!dp<jwl%Qb4Wt5{%0Uil6I#9x$d%W<y~0SM-Jp!C-E2Zm7%7vfuNDxDe|Rsm3ddhZ*y3l}-6;Kk%p1y+Sb"
    b"MfS2&aDAHEh;>>PH{=U9ldAY`|0kStJpLJ3x^v!vc6qyjK1ycB1SuvdtIT8yEZ(BEFPvyMca&TBau!D!KOpl&5udufZ89moun}82"
    b"@E_BzR$hMW_GS+)fhWI1x0KA3c%MQ+S@{&flxq(}E=BKMArfai2b%%yQubL9da&QQO@p1lu<eT~uE_f^jqwHi7)cqe2|CecUP}V+"
    b"l$3Gw+U?t<ert0;_B!d8hG3wyf9+&QaeS5Qwnj)=ei6_@jd#TCCvVOLEuz{KGsLlP5Okk?Q-asq{|d=@a~ApN3lnB{djkr18&Jc("
    b"fdT?XB7_QZz5_gDA$|<*G>dq>)3R)|zb?ZY!2>&{il$Hq=3Pw1OgUET+_Q*bOJ8oyKHEBtrvlCv1)}(oj>q_%B$wbE7E&>~u^$;8"
    b"E&zOrgQUN&|KR_S=ICLvF>tTX*y$VTTIR}u!;DPR9;iuKbg8_Ea|DY^alTzET&CqX;0akDY2)acmpw7y9+cY)^``FMO{5O^mF5H^"
    b"M2hafo<THzTciF;?nDl>Ul4_nAZe3OnvnTx84Z3v_c%Xr%P;3ig~KP@{~P~hkm3UANVY|%{m1g#c)*`C^TS=IU@+=4mOiY9gV>j@"
    b"H4D}f%p!dIHE_4N>1|4qEWq*hB@Oeqv7k!sY=c|^dr9$e4Qx%t@kbq^s8N@<ZD`k`m_VX5^)kB%6F}w}TSbiljwXDKt0O9ibg?Y@"
    b"1$p<-?G*ZQX4WQVhK(vKz*{U97!nq>-o%0~>EM~ZYQx7~<-%mkkn;9;KpogIk%XE8I}%cclkL3^0TaJ|xm_-j?{c~l`PK8qZ-EKt"
    b"sX!}p_lw^_d<T7ZXwqe_6}6Dpv_5;hiJ<KoY>uKp#R6F^mq=GI)`@ZLdFS=$Ye&#uQm7zj!Jb5k)`u;D7|_4UWoZc>;|&39Luw0l"
    b"iy|xlx<W!9OdOJ->NN{yxL7xowukLgVBR|4P40Z{TS6R0DQoKR-4u+BVkcxj2?%LHoqZ{d^A-n)9%zjebSuS;aGya0%9o>!Jz+JP"
    b"RI6N^YC^<&($S5_&?=}&Jet8)z?QQmAJmA|{twzu>XN1F#~H8`z#IaSUUl1iqs*V3V}`qR8N8j78z8OT-eP90#3Ojwu5ckg@U5D|"
    b"ju^J3%jspR1rz@;O(M%HZjYotej?~#J{<;u6hx`KfC4Hpuq$0qMjqmMVtow|EAHK!O9qG=BS!Cv15?3Oz|eGwUlXmAbNbmy&Jbfs"
    b"zyVs!cv?sFuBa*7WV14g$*f#KFQLPg->U7ZL@oL^x$sW}@;g?t{&^|&v_nV5j!#(<@x*0A#>zP`*3sB(Ud%^GB4F2)^LH<<>p73C"
    b"H%)GnK3*6?QCo1hU3|lv;8Afc3X?#AGnJ_Lh7lw<0EY-1vm}4Fe<V3@ik7tv@Pi{_duL4M1`RN8S6H;X-j(x%UIiPzOm+6v-*$2x"
    b"Sx#xKSB!SIr4OlQfJ@h2^F98qHP~_4=R0D%+h>zIr9_@Sm5nTK{#5j^Jq(J9@Z_qNlNV`8)1+E{P4Ajw{OK<k6i4-B{2AYl`P5uX"
    b"5KFnPCG-(<W3dp!;>s~3<_RO}m46uwZ-}j-JtBjyF358AO=^tC+`A-6yRRkAb?b5=ji3xvU2fshXhaRFi+Y9QVBsDLYl!;re@m1I"
    b"A2G*9H<2p$?~kdCT(W<UTfcP(PCZh?F!rC%%798!rG*P7u4P2EQm--UF?-+9x=l%wth+rSN)&1V6sGLi0^5V-28#j@N5wt4+(s2C"
    b"hZA+rf2O5g3Fk|n=gYt@(NO{CyhsU=9|Hl9EW)Z9b%j@&1wvR-bIxMP=C*ptpM&YD>iY?j(Rxd>y2HT%1t5`h=Zns-`9@(#Y+cU7"
    b"^A}BjxpWL4DzMIR#xj8_r!x;`Z%5;1uu)Mzw&hwOUO3*?L%|Zp*Y<GTN}p?42iJqysMyac`yYCx3TSBp@;J4=|A7Mu82?QR(nuDZ"
    b"iidv)rj}{`=JHFIoe9`G9&;DVI~&5B3TfgGw5OaOE>>Gt(SRwjC2U`|^kQ&7G+v)c75bmr#Y0w;jj1w@IyG(+mJY_{{{!(;WSDTH"
    b"S&##ku$2q1Jc*2F1tzhhXibhS(f-VH_YZXZ+ydTN+24==oh$2w^V#R3HRaOZJ<_8ZCWN^jk-*igVwE0ylfQ&5iB29=!hl2wP^ot$"
    b"=NM%8Im?E>aO0x;Fjfr*Mq0)Hcu<bm>yxG70B<hnFbbccJhD)&zh^Vx@82JhPBK@ZNbGa<rMd5{lvQ8&;@Hn5(_UhmpSkK}lz_fA"
    b"iLW=eubk#qV1>DEuNI*?_>1DW{!6X~6>83Y8He4T(4<{Cnjz-nj5Bk{3v6>;1|M?+GZXo#WQSl@QU6=;6VS5w7zFBR8(>GY9%<ld"
    b"WfP;gc+}Hd24&f&gOmjk(Qu5%txa}LCWHnV++=A#axD7-kTQbfKPHh|53FK5u3q^{;BXHd$>E&VH_2Q_uvbi3D3j3J4g_aoZ&U3<"
    b"Opq36NgDT$10G4E-SkLZC8?s;1NHrj*8ZxQru~T&6eK}12%u6EJ!7I;qz$(=J=JciJF@urohqk=8Y&Nt*E)c9)t?t9^ZZP2w{kKn"
    b"&Ei1<&;0c}@9*JXuR6$g&#Q-KM1%9)o54i~dgs;J<ngD#N3Q!77G;{&7Wv9MTW*<gI>XdK;Q2$D;|9gs>xJ%=PnN`E&H(urvlkry"
    b"rK1gD{lEZu2q@$j7wyZTPj5xE6eP%JCMR5=Iq>5<YfUBK7Ql`F)|F%1@w?8-PV221)6UbWQ<i8OI+X&6AM0}XV@LH9&Vcumya$7N"
    b"vGL&J(CT}wDApdBv>qD1)v&f9OiC>oxTLm){{Y6T3RJ5Ou4u@+wRUp^lS8T462`hbLrrW}z9-?81GlLwQpCqGySj^@i=aa7hJrd>"
    b"CU<sxbKbykm55coiQir@Ei|0eEv53&BwxLctS}Cmm|`>3qR4iCGUc`*@ydfez0YV-Jx*yziE++TX?*j~2L&0;BP(n<2pZ1c;<r`9"
    b"KAOEeGAaZJ1S$?lPl@tFtUbFv@7rtpO-d7_9oQ2~z)6;k4+Ykj&V6CY&!!@q(g#4)Lj+bsQWZ}MrS?z|5czmKcE}i&4ox53`_&Uu"
    b"=PomYzRlLy0_rcigeZ5F{!TH*BD->W0fQ@v=m=DF<)TUohujyzhvR+Jx%_~%XWYfbuX*I_X~83EbOcN{hF|i@@2fq}LvnB;5)j_("
    b"gui^VT_@YiX2$rkr`Azr`pxVMVd1FVbJuFfj9%3Yges*A&?;1*vIA5wC)mmk)VTilsyte=to-c7Z)C?fC#_*gX3e+HnX=`Tj3t5Y"
    b"#meR^f0I}O+5RpriiYQJvW~Ur&!Xzoovus(U{-`UGoRYVT4+o%BY-6;+Zb>lOfDx4B@OIcwm{RoU%8x>z7o)Fdyx=vziDc~$kssc"
    b"?1@V%lNA$wHBUYBIC9L@uT<%lctoC)^!MV;`;!&zPZ)b_Sklbf`GwS=k_^y+Gtga)qtWUN7Cbis0N2&^X8k*2Btz$v6#qE%IDq7f"
    b"m{PTo?{9rgpuFfk){Qs2fKvyB4sx6r8Ropkq%uEM`o)3T02<R}45RD;oLpEM;?ong#AWFx?+S=QJvO&5<c;=}y<789-NBm20l?o<"
    b"D7brhR-XNoCo6ub3h5W;JBU-q^ZZ|O#b>R`bs{ETkUXpXnlkT)Khw=USQU<V{S^j|kM0P5So8Q<dlJ;K@VLj3-_svE$P$1fcJHR<"
    b"Oekm|&==bI*Mxu_nmBgNk#}%<$yyuB`hk>dxW~1nYlWP+4-BvIFW#5(zWFHjFPCGm@}2|O_oFlpvv#O)@BPUo`_Rie8?aF+Y<)}n"
    b"b9-F=zB9eIC%s+v7>>SV6N^`L`oQp6hp9Hg5<XAHDG#wibU;N&QRWf+FWVf`Ooh;)qIJ%VSMJKQ$~}3>?}aL=($AxXls-vGsva<H"
    b"SB4r3<M&+EE}bs8#PXls(o?8!0hlsWu;{IAJNcQO*y=W=@Zn3FRM8d7O6pmeY4@b5KWNmh@7+gV`@y<wdT6v}20v8OZC)W5E+<>Q"
    b"dOY`#OT6H6hK2t1Q?ny-CNAyhz}|gbC_W1cA8Jh0Mxt(rQmjTZbirbIU7;B-@QPWvB}KOs^ElAM#a!H4M%@~}ht5!>v0-OiiUOn7"
    b"*9b@rZ;f@X5LJ8`AUT_McGPhGYX2+2vOI&viL-HroB7FC`!YON8Qvh3iZt~-yXOT(*vsviVb6@0M3cv<`Q)i<VIo(SJFV;>{N<d("
    b"k89SV!Y<mWGP3>uWAjQW0%y#dW<YV{Nu6el=G7?V9)o|9TisPHebyvWV!GG*+BK)j)>UvrXopHomVVw&hjx2B34?OTE;y9E8{3$^"
    b"{q*00i`j|hLIr#qAI{hF1q95T0Some<~qBSbTaMxd5AW3oH-3?l2+4Kq_c})Td63XOAXuiibd$9_<lkgO-u@zJ)1vdF&j4+K9Bm9"
    b"ME-k3gk7x<$Ly9&J<KbO?8IHQq{m^n+e?3#TQz9nGvIDW2qs1d@~SZeFyQr^583HI7+_vY1$N&K%04UJvLZU~&Wj?<<Zny%qQ}%E"
    b"!sz(Kx>G=tOE*=6ngE2%A2oY`^`K>~D&-uC;1AgBHsco_v7C=>+f4iB9DiH5a;VXHhNvk&RVLEhZ8}0#sg)ZZlFK+&zOsbNg-O_I"
    b"-yVveC!STl7nAzn_EQwpc?0DE&$Vdt0}-{!uy)Rwz4ETHUmH{X_(1ij1fRivnBQ!#=F6dU>yh!cN}AW@$8#(?zdoIztpn^j)4M_S"
    b"y?86@voJTkBY6>f@d<%ssgbMGm`yi5D-B_YwQuCas_R`Tga=NN$L0p~#i0+7MUl(t2yAAUJcX|r1D@q>g<f%Q7w8#d*xIN$l!4`2"
    b"?IhrUy&|fd|Dg2;rF9q_&xC9<z%g<!DrQq1OZAibuTsI*x*fqV-Xt9h;rqwpi%scVA8j^6PHGn)SSz~(wF4O=T7V>&LE&M*E?DG3"
    b"FQpQN)k)xaD8~&2oT1}W#umO+H9Pd!i0NyWQ8vpZd(ZL6keeR-iuEwAR(T~M)6=u)(n9NT|Bj=^dxz(2020XxkbH|Mk#+l?6n6EM"
    b"v(SNEx<B}i=*hU8m(0k{3XS+ch4k@_W6?#fvh|?2C8xz(UC<uBKx|Y?X4eOdIQc0`ey^~so{xu&3qg+ythPS6_2v+}ab;G?&lBZ&"
    b"xLo?<A(bvoFb+8nEPF6gqhq;9lgqcy@q{<a_Q-96wj2(=Ap<0@ZIF+r9QcrQYh=LVmn@q|n(b66{?xb4S)(2hr4+qD=<L2d0~$)5"
    b"?t8nOUfu<{r}@7ZeJ^Zym+ktDM4;WUGu~K2mUJr1TCndwEYHRR=5ATC%fGZVXZZP+*U-_fuB~NYSG(v8s0LE3pffqEv?dunvoNDK"
    b"v+_`v2i$h2_tgS98FC@yoqw|mjDLrXs-ykeN0b|oQ-R>6UvR7G)NNQX+kmcql4nM&w?b9c((J__-+DQ{-(xw{P+xO^WN!$mWC>bY"
    b"CXBf8O?rg%ic6PMcD9hR^iKKOfc7d?nL|X_wJ6tu5T!983(W1)it7j-5iSxG-75)`jE$6z5XDJ5Zr&hz5=w9gc1QN<wRN-nUUCFp"
    b"wCf@xJvyFw=m5lN0|H`#67J^!3bMbIzc&<$&gwcNl7xnb+?cvVVC>U5ar@rijzEIZL4W26ZgZ$lrP%D~Pg<gE!wnZozEtPE5UULG"
    b"7b3~3_L`*Q(a$_<1eGM%a7C=Z&Sj%8HYb$wtmBD3??@gt+2(D_vywU`zs^$~kr{wNsL;*FO@vG^<l<HbG@UU$2P_3)OUsHjSjX)>"
    b"MO2U%d%XX5nvFywN){{Rt-j-obaTH1b{J6)DJuMcPDvtN3l_zNXi=mzY8HU0nQxUg?jGXi9)1oI_B&ylFtrE#61~)ulx~3sInj4k"
    b"nFvd=mDdLgjd>fRK{`iF9zg;ce^Yrjb|YJ0Oa2vwPl^^hXQeK_ieJ(U_6#D+<y~6dd`+*`0LSR%)E~>^z7AWCV6Qh-Y-GUlp)lx8"
    b"YZ^s64lGu#?Oe>faoV)Gv8mmHtAGcTcuAzxb{GJ#d6h%9GPnJ^ywIEh3ZxQOg0v5+C6J`x&w^&>gikfVTNV;}B_!F_<NwJTc-m-b"
    b"DAxrj?p?Tnvz3hL$3<xQcSndr)A;38zK8->Q@?JWu3@sULo+<ZP&K)qSB}1o^if8XbG*dbHIZ#Mc9HETIcy25tvF_kM06CUODSLl"
    b"oP|~xvD*H%2`|QXL*y~)#m){BM_S|C;Qa6w0o%~%uqb!Po_kb6hqFOgm!4ICZ@>DSuorWWpE&99OiCarbLxF;HmYz?C9>}s=W`NS"
    b"a6BxuCGaQcp{}E!SkZdLYtEODB<1vOLvDC!{{|lcfd%<9;kES`=v@L+ikm;9Dcg(y+wQHYh!I>hXXJ|@^>Dm!xN6N!Wh#8OH+q~2"
    b"|B&$(HCit>`9qT>G^bmG5-vTD%=3k9KG$xJGHTkKoEiaIkhpDMu)JQsrm>Qr8VY;4e$psZftx{@X$B!oxtdPC+_#PoEoLk7$bv_S"
    b"8!UXgUBcHJ=y1=!yaHSe1V6{%%P&|{##H@3#x&MX#<Y&RpB5=`x{RVXqzc_rimbxwUu|#%LjEyv(^NuIi;tm*M09`)N_KYfp?7#8"
    b"cwv>UR?S|6b7Reh0+sLZ3>|(;y48Q3s;7ooJ_%$fBZnt6Hvfa^@aAI@xt;_K74Ple;~Gp8F#ihv-9gQ#dgs;CwpQ#{y6=+Xo(>$-"
    b"wTTV3XF*S8$u~aO<{mi%PKfn86mMa-cXn-eiK^m`qV62$EOV^~ta)i~kck-KSBN~9;Qbu@-7B>UC1q92c@&R!<c!6Srr$U|%qF|!"
    b"c*SBCYDBoSQ$9F@Ty<tf3!l1Q<K+mvrCU5Lw0=dYqso3!W;$;Fd;b>+eQm=k!ea6m!29gQ7RLb-s0=b_-{fJ6MZ_g+>97xLwrGPQ"
    b"px7wQAZ21s)!w86Xxgv4C6FJSwvE)5A$7u&Dxx>eeaEZFaztNllx+MzpKBw$HBDuC9YXp~R7vq&G#q+5p+@*J7Q|~yx^4g!?blj?"
    b"kHolQEdidLZT(4>T_R9vkjC{<%2c2Zuf>?@B<n)!PFcEccPz~7ZQ|+cp#dJrxo?C)CO8(CO(IPJ_(DGGI;|;#M6{4}f>7!<#|5q+"
    b"+g9_3GJRHeU%0Ey%Hb$<y*C2Pf|*I5xF_S;%XFJ0an1uq@Y1Nhn_yOb-~$tOSol$rsbvh$ugir3cd3G#xZmf;SUB%?uTDUetoJI{"
    b"vf~mND>0!D>m2Jx<jn!`K$4gQqkDJe(Wp`#<dCH~scK&28$k-9S@ge)&VMi2@jv{jeckldEEf(S@-dCGI?HkIL((~zjf=f(I_d)U"
    b"kX7IeC$Ej^rPPe{F=q8Ohr7~h%1$;@=7TJg3LXx2&-)Yi6R<e@<#-Cc>r4CBppNc6kJnQxc++1}i>Hv>Wzpk7E(&UD!qlS>`DMH4"
    b"XdH*(O9+Obb^$LCi$}I4vX!OO9lN6)YeRHw;bPyrl#~BkBgxC|CYH8rtaORZ1=iALQ#xriG+Na9rdh!ksaCK8D_-bnYjbb-bbnTc"
    b"V8@5y-CrDpav;%?gN>?JViGEcNR6>R8W-}s2FisHz{FZIJ;X|0UsEx_UuH7Au(Lm;vhvi$%-D1{jw4vi#%!@I<40m+{{s&V<Z#8C"
    b"UO4OdLSj3G{I#?M&*t7YJEzBo>RXJj_7i*ife;<~eW~Sf2l^8me<3n1__qC)Z<n_s>GBVDYp|8kr52TqBcJ?rNT=SePRZ2^TrCB)"
    b"C>&70Zwz-eu-gF7`KmxA!0ngGyDPkKTCLx=_OHbm#Gd&JI|Dj0TdjLj>+hvb^VH3xpB00tyskNLX^a#p<Im#NZ6+anTL|Lk8$z?&"
    b"S2aqKW~j0p(?HJMty$RlqZt9oQ?gWy8}yDCAt~Uk>Y1?we$Y=df@D8Qmw(-y@&|Kmnc9m~9$+V=hUwK~4lalh;TSivQn_uZWSMpB"
    b"`kUc1J508~s|rC69*1h<n^**GtP8##`1`JAbb7&9J*Os)-*sqd)si8vxgMHRQvHx=HXr|}Urnc84}r@J`GL^yp?$oMUvC^2ZblFR"
    b"azjz6y%--v9?!-d&R|h;GJBO5j|CiL+y=`y7~95$ryEmwP*9X7OtwB$FK_kg$zl0t$5Juq7m)-g9Y%6}kAj*krKT+(5%$#FL=)(x"
    b"<IDfny+*YC8X}AmhU0dsWUr^NYN+yBarlZsfg(Hqm@ZBeq|drM4cIrRh}(|zdTEq~AlT&yC>OY?fO{(_@}R0$aS6lNqZfCFvi0u{"
    b"@&ZqfFk7C5GNR6olWB)PgoX0!LmLGoNNhH&L&(`^=eDXBUvsyw-mkyqU0S5VIup7)EMIf#G273n_YMa2i+)%Tb8j6TdIM)wk&l3C"
    b"i@fmG$$=%j6Q)d#%N}8Lrn2V8i=;#(x<p*N+s}CE?MhJael+}?$sCmNOygKxV#QDCjY40%@1fud69vnuojy0j!s;Nub`{iCe!(ws"
    b"u&dR6{AtyOW&;FDgRe{UhI1#J+Hle$d<uFgSY58g_?WK6Z>L?0rBC+`Kzb2#HkE+QUltLzHMd;1$qDzEAE!+(!PC=pB^4Xmj4yDW"
    b"EfR#yM&LD>!9>F(eG8*agi}|(*mL!WO5f}pOZrPsZr^;P_SJ(4!ab=qYdVC`!nXl6P`gA|9&R_6KBS(rWW5;Z>YNeH1{>;!I2*6_"
    b"FtCdSxNQO0;;+dW8-`^x7&KT3NxmFG_E>2Z`2H{zAR@Zp7vzr6FBS8=6;2G<9qH7!lx?=4*pxYEnmOB=U^zmJ@j@rfVo&C?+_H8q"
    b"|9Q`k^ZX-Aasq75pL#$&VT)ZS>ifQNHZ(v41p~|rrL}TF7>fH&i&4Pr3fB|<N#k^um*^QYR#HJf1r~!X^bKt@wNgLsaYz3JB)-uQ"
    b"`!ni^L-k72>*O)2VmN;5Pe^vImTL|{e=nXKV-qc`zzSh*bI<<>q1dRe3yBhlfVOKcZm)&H2i|fH69ha8(YiQ1n3;?@DEL5jZVP<i"
    b"_k9khLq>81CR9tY0MVw{#G6V&6pRPJcFB=09Zv5P$~`f0%KAbC+g9ejrHd9^O?OB~S&;E|;Ld+2SlSZ5PX^;;9Pb&meBt@z_uRL9"
    b")-d8w4V)Rsf~e*nUu(R<G2f4xX#}M-pkXusxEmL2#9h<3n_7=F91?5G08mung!x~VV$V{`4HVDbF|z5bn7o|@c~(=1J{=&z43Kj?"
    b"*|Gjxyt`!$oPJGe#ZZaId}37~;CCb#?}dsx14gFONM%+*$CZU-@l3}AqUcWI=^6*HBiE=hstwO@-`~7l6ez0o#xlg4J88%q--|>C"
    b"Q!9!&s3=e~`-~(xOj}oMO2YZWs@I<MTE__b`}OI1%{F}oxGyvWQX`S#oKuA{(Ts)UP_;rjDxCm|gJL9x^qe$h0@led(Kyr@hA*7x"
    b"D!Sd<i!xenn;*d)vuhs30i#aBB9qif99{ssb8%Au6J(-zMP8ZL$%KEV-mC;dlzR=~pldSl)ZL>7pPr!E5?00sbxlM3xhmb$B)Ph&"
    b"aQ$fwxsJPq$OruwG`2?PuYdj|aAZs(2F7D_aTxSpDYWjKh1R<2AlS+$E^PjTyNu5k$y2@imC5=(&z0c>;`FQxRK)PJ@9=_%-0=D("
    b"GC$P>{$Jcrt!TRuqp3J4(FTX2Nc5%Mj-`MY%)xGZW&K*0p_0M}>s&R|Fm?L~mwrax8@&jFYBK#Grr^7eaub?RmIs*Sr${c$P;BpJ"
    b"pWr{un2X=CKQ5>N4;)UNGT6?kFiTMsC4VzN#KCi`Xh7T`U-4orvq9gN%BjDX51WOKQAWKdla$BHCAgvw9FLr1>q{KdDJb<6)k*Bn"
    b"P{U@sR(6%C+|5+j>>#Y=l5)`LU_IB{c&=kx({&x)o)`mzZ8V(EO~Z<Hr2mJ*>nxL<NCGKrV#h<B$vEb_GRVx)WvMl5Q;gl(-cIM5"
    b"xT7N!Sg>0OzSd1|5F;|}sD<k9faC*1Tg|FEt2?2J-;PLLm>6RkA92U<L#R}?&@-n+l4l|zwo>W$d?k#Hple6kCALDwfah8<x=D>l"
    b"%rS<qX;q1AJjoNM(}KV3Zc^_06wS}&=@cu8mVVi0l%aAwF21GP@B|=_?Z^1S6vGBzVN~3IX!!)bmFO?gEZ=t+WK6FXk^|e=|LS7E"
    b"A*ODW%nSpNI=lC{zXo&bsKDc26>rV<Z0*%fal;NR*Z0qL$}Upv!MIEdX~m8u?+lDEw9zz3G<4kW=~Y!QA$AB5-tZ^l!tb~MuZq-E"
    b"W{aj;DZ9L&yg<=+PRa;%cz#xJ`@zB<F+J9+6Au`-DU<HQ#Y#AbkFAB$Jc+qb_zuf)p0L+%P<FefDtB=ourf#kl$4QTSOrCNJFtpA"
    b"@bSMlMp2ZOApXJKVn+|$t0nfWfA#jUtybDqnXN+ngmLG|5V*GSzfIUc=gfVb5VJhyv^Lg)Ka#uLuSyuL7fzckrOYh7&!0!w?nO!P"
    b"=bs_1aL&$Gk7Yw&suhP$K&^@4zpdOaT>qW_h-|BCs(ZkztsrE*&Ule&ZRYPAfI1@j$o&y5OV}&)@D)GN*Yn++Ztpfr8$pXs8Rlc3"
    b"A1)&<B|m+~S2BLg_ElfcDEZ-j4YV^<mPltyMZcso4ylzi^Y?=LGW!WsZbZ+E2_P(<=^#u&<bU$eakg_Z3y`VYOgG%uPQ`gKb;r02"
    b"nH%Ba7ObP5&fVF=pDx~s1k${Hhl^NZ$?{8=zJ4R_EJVT9ySAB?q&wR`W$+sh7wS^dCGHoi<P*>Sno~8q&<nEeIFIXCuHu9T+^E+r"
    b"t?4GT6IMycW;f0{xvjz=oPt>*Z_#@Ybpwk(S!ztrIen;nS;E8yr(P58&iehM?Gr!*|7gFH>Cc1LHIXqvNJQx<^=ww-t&YbjFH%DO"
    b"J|*!?ZJHCK-(h`j@@FgJ0#xty-IRCdNHXMPrZP!@28;Nv!k9@FSgo;Fm@Ba0&f=UoN2G`?Kvg+aZ~MjjBSpEBt*tF3pNrptvS2oV"
    b"iQ9-X!AO%pPRO+-lM4b0J9Qm?L;PVRm>yW^25Wb=g?cqee`OqMb3MM}i8bGWZz{*S)XsHWw!IE#iz&dp2_yRMqRQt_#N$9XfS^Uf"
    b"#7>$BSC2wmZpvHsL5;FPWR=C4#TmIDjYGgztzQ{Izqo_06gGsBlrhk&w{ntg$j&LLk|*GvgIs9RQEw}HdT?4IhyRir{vk=7VE@+c"
    b"S=LHgDPNu5PQ`DSce(-zb*q1y1<G&j)5HSjaLaVH8h|F7gL?HGv_{w)Yy@sN8Bmz8xEW6$)^`Q0mr~!+dE<%(Gt;NUPuDJ1%$A{h"
    b"ruW?1MEGeoa8+pfihLiZSExNrj#24NL{J4vEv@f<2BUBTQCbd{0D0%t2wh<|!Z#{ddJl1NI8{mO{%tEFnUbT@=<s!7wEepql7m{@"
    b"-4CCXrEe2Qe{Ok8kf0}$J2ZY|3)@ZA39xhF0<R$ar5$-t9nshn?6X^2=`_B%Yj*SgnrZ=KrE(;Q$0a(fy{XuC&v)0WZg0fac>_}t"
    b"XF}KB?K0@4?ATE;B!r+KjlNa;rRn2PN@~_Qzp&^^z;f{xSMxWUg0D@$H3K7gFo`W7ht7a^I4sV>y=%a)qsOM6hT(+`!5+YC3ufth"
    b"`%_$Nbo%R(Qp)n}tT(GIz^HS!&jP=O=L-)cmtjx{Jwm$*T})e%h*`~Vdfu|Qi5o8M@uUxG4PwkJ#Mv%CE5_QrqOd3j;*?e`t>wVc"
    b"H)qy5pp{WIL{WCN+A!2AK$0{Mjq6M|A24R<xiJ=%Papj;BR;A#`nL{`Bo@`QNLZ<8Qgt&n=0*0}mgGkpSz-EiAM)m>N>A^g#CT`;"
    b";~`KQgn7$G`|-jYdBd4gWuy<ekfs4k016~FnUl)c?rUF3(`j1opSO9jaS$RFdPb2o9n`DuA(XjRpX`Ge8&>_l^3PidQTfpWrzIdr"
    b"-k>85#$q%{`>B3Bmx|xsmxE#L0n2TBiSL1L)z++(=YRC;BNoFI-VxUJrY51higA9tYw5UL(9#JV0Q~ojlLc^%HF;zl&$pzBljnM^"
    b"6mB57s;EqrArZbh<ya@Bhe*ZZr5HlvWYtM8-upE>>+y!j;Sq<~*#(s<61Axn0FDkxfG0HK5Rr`T$jU`A<}6`Z|I^hDKSiE|CsNDL"
    b"3FeTD_ZpQ<Mp_DCFS39Cw^5n)a(FVNpnz}^s<wEK!#o*!i@uIXfUFFQL_?#2NT~zuhBu=ANm;0GAGpq;7?z3$-#O(uE&PGkYfq)J"
    b"w9544JBMh$H=po{XLJva9nSYRJ^CfoidPS{RP#VVbX@^kjPOB8o|NycY#t}u-*W{fglwq+Py|KSweRi7Z$_v_5;hQ#QIcXb90710"
    b"W92VR8^EG_1j^+MER>o&h-1OZTFh%}2>x#Q7V(r)6^TP;7*F`E-m&X=UY<E;2AqVJ_2I{3?UjX1aTaRKXDY#g(+w}012mCVmc7&@"
    b"05!hwhphbuqQ<xSKPbVcqIFZ)mkiFdHsRkvr5k(qzRoxXcPEQ($^$aRvdfdd!Y<D7%<AaSkJ{0K`iv>T-_62Bm5L8gxOeR8rpK9B"
    b"^>ha9$Ww@{^WC6MlaH^JB7s0}$77)wO>xWKK`efB`=zqZj7-~p=-lK0psU%?UG6q7Ye9DNF83pzD_{T_T1Y@qQ#0Gbw{B(5ggDd<"
    b"O4i33{@47~+3dnAC6Oe%ky*GaE2xF`@yiAi<R{DJR)rwMD*O)kIM5#Pb^b4U+V$5_By|5UOM%1SEJa4ythpTqaR2Z|qogIu?=gWu"
    b"QDI~vkVNeF+6@>53RTa$I9x7*oCmY2*VzUY6=A}A78h?tzjr`v`+(Ys!&yTVB+26%q|)_(jE<qQXsav-Cyx?(S5b*}s^$d;N^{Ck"
    b"q@B<$^KTF-q&b!y2?~)kvz@@BdvC4#PGT`_UK+X7=(;)^c)kK`7sYbl`5GXBOi!|!3pmFZJJhPpS{C4~!R~Wd%_U``ey2$cLC8U8"
    b"NN5?0!-wo}V$FMi_D!$->UyO=Q*pxlz&<?Q(}VR4&(kYVUIWMl@lCeUAe9dK5*H_a*z(+Q`bm<5uR@kX#U$m!DseJd%<-zUxra#B"
    b"eV||kzI%HW!*IM+Uc-A)bj5}|A+&5-_3eggaQ?U3#o`EQMj_w4kv?D9{BMF+)-r*VVp{%AhbTIBeiRHyXu`z24Z7`=?P#UT#vXi0"
    b"q~eGrxqzp3z1|q6_|Um>8za)dS7(9PZHtn1F5)Z2{<~~cZ`yX-%{J=;qlw=R<kdYGfGU?bLaa<Ab-*agv{b@?o2Bpd!(6NCt)&sC"
    b"?<5n=yD}K89Dn`FFo!R8!9o{qu-q=a<#<_;G>$v1fe4GF*V_bfguRDY6flt4kEqj#kY!-wvT3QRC&H1;SWLRinuiBT=O^Os8J{O~"
    b"n$^wR=N^N8b~`QrI>$%wDZ9l7yqI-*KFY6K^%!i`MX1d#<DfN^GdJOZ-JF21Ad*Hp>XhzE2tp~&q7b~BQG7%Cr)}TeXr><1GWF56"
    b"tjw+$!CD2wzl+%?j2E~<XS9qH3H&I&+1E~|;vTR4#;8>h4-=OkH=QYYlI3IkKdwNQU3Xn5YV*_}Do92DA(%A%J!+upxQyg>NG?rO"
    b"f7(o)zy$ST#ne~+Iqqoj^PQ{RNra+5i~VxjH1PVjTuqJ-I@hc<M6cR3Vqz-L+!Q80_7uT5DS1TIY(o%_nGH(ib={(J)%doExEnCu"
    b">WnsPcBIS7ww%A6;M%hW(ASA7zsar3#$PDaxF!Hq!cbPzl%2}eCb7XRT>zQ`J#ZIvz=5NR0N7GK!>&*q<6+rPxLHM$(T;VpxcbH#"
    b"&dUCR8FTDSDzsXf8@VEwmjNGQW46_+27~*n5k8fCe#&JnblL-KbG656DC4xvW26tzbe`t7WUoL3S8P)NLO8MpMjs8*$plWWmq%ND"
    b"+!df2@r&f{2t}pj2z((=Oy7s+G{>o3VC675>2~<nY)+3akUkAI2)F|?Eni|e_?a&W%&UdmtMASCj{Tt&Rq*`;<hlHK;niv}Gvyox"
    b"SxiP^`knRoAE~`$gFK3_r11MClgInKdP}8MxLV5qSzZ#0e<GOtp0oKXWX*)vcq{;r=pq+y`d)$SmQOwslLEg~PH#;>IpcWjiYQFO"
    b"GRRquc2?l5S*}|?Ave?$MRn{{S!g#?-r5BXn9x2J>8ziBQgsLLl4qzalab%9_B>pg^6X7MbK$5vGSlZCc6w#D{(3P+XX!+O44$wM"
    b"6Cr;h-$OP&Q0pJFA+)#7@rN@w`w<et*F5YhI)QzzzaI<arfHW`cnqZ;`Z5{kg4K-j0c`uP&GXk=6<B|dZ^=zdu>liq(-!N~+J}ED"
    b"y;n0X_=UF-$tBg~+M-s-y1lwhreeHov*CV<&qkP=>&@e%01-yGnz@(S79zvS=t6Zc(QR4O)|qD3yG@|<cFyri@|%@e3hM}Yc_Mom"
    b"e4^V;wE68@fn191l!3Y!cK;Cnvlf;hWT2g#L9Ao6AhuTHxEx|)*n2(o0+y4^?=L#dI)p^>DujtA{G;up(wFh0mV~}08PE<03W@S+"
    b"Yvs1UV!ms#Fxo#{y9CoL(}WYug=U|GqUjN(zl8TU#+x<^`7Z1@BN%4J7NgsRUb`G$!lq+CfexV1cr;qQ24a*z_bdOkfwx!%FW|&f"
    b"Q}b@5=7?fBm6M}&kMlrzAzQe#3COxyy4pR=j3D%h*+|zmQ5wZfb<B<ja@Z)N$U)eh!G@}d3WD^|r{(C^K`R-3gn$3CmPHgk%KsFF"
    b"ch)`X0ij)wn4kt!MuJ789;vW|VbKk3(LOAs6Nd#u8U>g>i?A)lr=`FP9OMlOgU(5JCcSEEm5iBwmz1y7pxV<D#oxP*eioR%gi~yi"
    b"cBzOvBn#0#0;gMlifrfRMo;2S*;+2g>I;r~=T`F}-xQyu4d)%j4Zo|Xxm;EjOJ9kGjU^d&&&&*lY{$UUbg*1SsYe%a<v9OawSkOY"
    b"4l#N@nzZ|g<{So`W1-zG8A3?mD0|<|!oAh$wOm($b66yrkW!ATPVW|kSAsGN5sVQ(9sIUhdHct(T1O9c;%<GO_o#go1R^UKYG^oo"
    b"MHa*c-&XrCac*P7>&#A~Yi-zf!!VUDk(OEJ5ZXn>CO@15c)Aiv`3#_@o(|*L4-+x)S_RI!u2S*K6L??gZm?qc7`rA-WQ&xLq~N<<"
    b"8c*$od{4<OvBevie2m^x2h+rf9k-*cflIzTRZ4?`LRlm5isKO;M^ot8hp4RZ|0$I%{J3_-m#%LVM{t8@jnRBbYd0s2Lt=Dhr-`0a"
    b"7{j8j#q?`c2svNSpB$^kdeO}#9tb3uNnSc5t0}7kHRm7xQ9V2CpF%Akpoib0sjm+is+D@wcHU(*zsk%=bfaniC9)5QRfd{6<n98D"
    b"lWXlbc&^-kPWLo-T{s9VxFp_<cevxBP#dYF8vhWAVh^hs<+AG96?ne}NG;&}vAg=~E**^ty1~UPizQB$-&V)kGm}zLGE`bs!;VxP"
    b"#}j;7476dcQH;VZ7~5Pgri+72pEeQ<ejJ!D52BoK&%PkWun48eUdwB`0P@7I&Ed>^HRZ69ug*6~#e7Q16?CxGcP{a@zvH0;V89id"
    b"`_=j#7Oty#4SbDqis^)uR);^~vKYPJsb?_ab2R{edF+#U8q!2Wu08-0Sa?ozmpe^Sdqh^F<Q3K`1tS_?9Up3X%KJT#kVT+dE;RAz"
    b"7(gR5CL|@+6<R!`VBS5S6(J)pYNbhl;mH+HLBkgBbIEj>6O^aMYl-{>ix3HLp4KFMqsbz2Q5}@_4;8m}Abl-?xF(FgilRQYWeKR*"
    b"TE9cVh;sx13g$HkPL$_ShG(jz`qpsPk0J~LD3UM2Jk~p40(^S(uXgsk4OH&>-Dkd@Tqp8zB{|K`()XI>s;T+y1X^Kvi;poiH_F(M"
    b"RQnXx%t<zf4dA?$6v0@W`*u_$`AIg92?(6^VE^_eB_mx+s>N<(3=SbTG*onL41TpF#-I{=q}I{_+28zL@<h-X#qz;g6~@;)o^a$r"
    b"lD1|i8yccDYE>Sv`m77oI!1c(=NbwHA=p@+g;H{(p~itEki`!T)tiw?&*fP8`I^G#w9mo=ZyHZ<pblQHYnTDbQkOws`$G>&doek&"
    b"JtB_68^ktMUr2H5#tQ!le7Z!ZLbd72+r4XU7D@M?%G{k^3JcLnCe)sZ4Pn@3R_pK8y}k!vUb)DFa+xZW;%G!;HFYWV)l<Ht$MFk$"
    b"201+``pJ3Q^vFPt8u;vhHT@A3kRAkbj_@-%&sR}1>)~>>CadoIM4xCUl|K;P`s4V&s1(aq3vX|C4<q?1Ap6<^YB$gg<@xJS+?5XR"
    b"PtA!g!G~h2f=Ebj9YG85T;53FxNVe;gtnvU<Sm~pV6&M@5W!@MViY&W7B|6+AD_Hu!s)y4xt8~>drYRXFn-pfn2Ro+wZdru71*;i"
    b"G|h6dpL}~Q_OTQlDRe#NFD7`Fa4OQjH$FY?hmmk_1+On4mhdQL5Xr2QmwEeg34#&I#_YY?xOt?}``8s&{zlR?i|_hj4_hahqV2nc"
    b"z64lqS(#>jb)n<wBY4a37rNGZI8=y*O$}bN?yyBwu?+iv@}b-IUWHNurpc$ZK_NF3-*(W@nj)$Ybbw6T6Yf|{V930N=a@59LZG#0"
    b";aGJ>T=-JLZ3MSQ0T%S0<x^tI8h;nex%G1BeRv5HY-KS@f5AOhoIh}?Oxf`acWE~TVgJT7BUkG3IBsoi*a+Pb!}Fw2LbQsSt!*)P"
    b"w#<HDEBmA~$W*A;fE0|#62vq$r6KZlCg@O?;!QaQ5~giL8SJ0U@)vSrPruYBEj%G{*_G;bp1nVf{tj*j>i3tBAJETJ3|_=puhYr)"
    b"HWI@@;&SHww?ayj2tqSW_CBVMEQqU6;|Q<<-xR#*0uBS|hy&iAyDVFU!GA5#2LY{1B_b1}Spefv06zm;<@?(phWZj^rOQSH&V=%{"
    b"m4B$F#5H^R(+LRR*QKMC(R2YcF304<iQdy<e_LbE3wE^1_v}}eWG;F+c5GHq!bD<MT>5=9a+XQXL2|JFRZOzQJ|z{^M<M&5-})X?"
    b"_1Ks_nVeMl8NCWhT2fnRrLKlR16e-kQkgGnBmW(_dpr5O?Ky0iHXdV?dX0<UHj>j*E6pK?55h(!jg1-sl^4T1-v3oeKLQFMPOW_*"
    b"@s&YkPm^Z}!{QMbmXkc90$N%{4uwob_&Hls&h{^ge|%Flf+zozRqbw@6`H{7xCUf0`)Pc9FObM7iU(w<`%sc}QzxLuF$CJkT4GrX"
    b"143COj|auEc^ith&gR~5k;7@hcjs;a(Et~mq{hU{%E6KolP@1D4(RFInVKwTiL)v6($NoQafUfR$DPP0r6|3~us97nr;+T!md)8j"
    b"KF~+$?Q6nu`AhugNz`oe$XeMvJ}Q%Uoojc?ZNnVm6hy|T?0}b!;eS{?zQ5>w;Cj*%p2#qA|1M~!XO#|(qce8@I{-#VuFf0giMuh1"
    b"P(F`EJo+{k>sx$W*-o>1VVcA9eTu1uS~efkuicS#q(aI|E}{z>8ERvd2a^Une8LUyXbHiL)3G(q?o@d+>#~=t*9%BLIlmAGs?|RP"
    b"!an`AkaRcfun}-CL3Nu`WMgd+H$1>vPaP=HnfMD9v{g>56C}_TP3Sy;S!9epv$Ddbyczsey74e!(%qr52qSB0hG2$!O+KPg!!s<a"
    b"-ikG6$2Z!L@K^w~H~3WG!(9pBZx;|cb1k$2>NDISjekOXCmnm)Ku*}9w<z%zFyMT$pl#f>#a5XFLjUH-6;<tZ>yinl{K{PW@0jNJ"
    b"!2u`;i>D-`I?wYDX<(nmL3AAGdqCL|t~6&IRKd|w#2;X)Ahpzq&ONN0&y96EOMa!lJv<;rxo3K#H4!*kCAnAYgr^Y_nF23>JC+j4"
    b";-H`rPBNI%BL-6PIX$7>6jh%(uHKq>YxS}~R;!ZH*;$F~AiwkG(#=l|0}?_z`5XqS4?sm**`WYDsWR>q`J_l<c1Ev?_fiVY2|Owt"
    b"J4FTyGGSqFgD<Xcpi#^>fA@;o%^DT6SIVjTcRl4M(Cw~gh+VJfzR9S)tP~vfo<B7!@Y6N>9a9b4)M6iQ1h{sAtrVZ`G-59C_2gS2"
    b"7EJdrTkJ-)j@?6Xwj<wZjZs%|n2z(I5X+{sbflMw5Hiq*ah?))f{*Jc_e=n(WZGyCdY;^`S1e(XTWR?C?@!w~p*TfrGM;f08Fm$}"
    b"{~#4<gfp8O`*(=Olv^41>&^Fg;7NHn?`=6VjdI?mv6+dt^ll85@GMCM>O}1~1qf#Nc24L(1!EA~$ew%a7{B-xi#CKeWAao&RNc$&"
    b")&bf<*>Q`i{g<9}smv^HxC${e8-G@T-9;<xuw1gd?%4Z7EWm*q`)>5@`sHKD;Z=FK4-#r-Ol>>bkH`!z4SnG3z>Y=3>PGgDfZ+)b"
    b"MGGK(qb@;gkx!+#B5amriVuP&m&SdNaiVyjsQW;x%qu<`r&AHnh(hx|Tx@&HJ*13`NdX$@1VCpyX@!^#ez!Fx6+2%3+)13q8smq;"
    b"GYt8>&0#>XeHDo0@{;;cX|Ctpk3^`?XpeozL|Y-s56Xf;fdy5fFJ@Hxe@hXzktvRm29VvFT4x?BE~-%-54HF~I?U7*{-1Ez1y9u`"
    b")M!2;qfu@OmGF*03ke_XUd4DgxXFTBDK%wyY(5uKTQLOQVdUOU%Q$X+HC8NC%CMd(HVO$6Qohc@!T5h$?OyOVilD*o)Kqxl>enWy"
    b"HjMq_?3TV|kL1*>-3M12;cD+o0nnI!yJ|^hOe|(TF`Os+N)NgNXfJ~`(U7rhOU&o`P(gE%HTSccV<*4J_`V~87G#TD%Lc(PG2Mm*"
    b"Cjx1>2(z^cqhGcQ(VvS>+|CdFc1ba2`ex~rj$$>bA-nV>h5dn80SdA#DE@*^gNRL6xibMoa4}vLZ%m%u;A!5`6Q{*Tldo@UCHyrK"
    b"{k)j9oYI|iol%mvA9~SA11c(Ur4yM~wU6*`KC8+Ogg9w&yPyo(rqYcOv_I%96<|n;j9X-*Z9a!2u8roA3uLyMTw7d^xj@nuH5FbO"
    b"-BJezh)oVgo7q>Nz3Z3yWfgbUAdehRWm`NTGLG|^ChF^?pyYtARN(E<RI<KILalne<y55Ogim{NPASF@XR-3_CeNXDA~0)a*NnC>"
    b"EfK-{`bW}I5f~6u<)YGh7|cDIB6I$TfLCAa6w^=yF(T`o*Y6g=UFz7H5B>^`U3{*P+{693&_r(vT_EUGJd-nKrAghp?Z1XXst5Xp"
    b"K5^PDwO8p9gk=W{%KeR|OmpNOn-ABUilY3xsu&N})gYo$)vll=4ju7+jXb)e1)3T?*6g6~h`^G#AFYz<E!uz0FqnTxbu~y{*2p#u"
    b"t5?O!@g{rFnRY)8wJytmFn!5}R#)xbUBk@6e~(Xv;&43q9QgB&D8TZaP-nPFH~o-3dK^xrGoc)%A*Zji5?pV7E1R1+%V6T~McI(E"
    b"0|L^U2jZKZ8e|aAD&O4xWKaz-03mf@x+y4{rx=C-<7=IC*{eb3E{@vEG(aVP;rQbrl3I2x^0x3?u~jNmRCq8lFBapEA`qPzQz)@A"
    b"l+_i}uGP9~5bSfEKXW>}dlS2RTVqo<xKfekuKO7QutEBlbF)9jnvu9xHvZc-fIQ79wjDN|KM*V=+Pf$+34`@U;B-Hiib&I;|B<qS"
    b"n>PUZ>NuyQuDej~H!bhNMBHLta&hWu9Of=HOFO#IFPu`zwJr@2JG5ksSE)%}&0WCf0|E`;VswpzndMfPoJssd+uZEH#Fz0~bovQ7"
    b"pOxDw-j`gAY>q`&Q58f4Lp}|NVC55x#<BY;M)vtmUrTTmb)8LXaQSOY%Z2vC&3b#=+%%DHL*-B5(>0`<wgPC7%111xn?1GFehmW6"
    b"#Xv%`?Tm-jMHyn$<ImOFL>Q!+<sa!#&+v*L>tT@EBiGyh!__b@NmjJRU<?P}MV&uLeBD^PbZ^l&oo|$eROBK*tdFhDm`DN=tMne4"
    b"BqY`n!3VPAWzFb`<E^$8KWv}?fy#scB<$nH50eNhh@SU@?1P$^?V$+S3%>77`sp)kdkXHQDZL*6cNO@{woownQ-2?ZPI{X&!iF{="
    b"|3vzfkS!EOQi~~38N+L4ofK!5eh;x3CqPCIdc!=uw$2WThIp8LUPpFePu+6|DNeDOF=p@siAlHkP^6zw5I+#rkv=D|{BCRq?r)T%"
    b"H9}5pRqn#3Q>$LW*fuD|N8bn&{Pdm>8;oWC+TIc!eko-_el;nJubDHZ$q%(aoQ7S)V1Vw~8wk@u2|4B{M`j66pQvD0&&T}yrCOax"
    b"&;vk&qR#yc<=#<N4SM+~|C=<x!=$^R=I9V2bOLu@GhN~wp_S)$PH^sJ;u`Y*Pfhc`N?1R%<iwb(<ey#?A!DbESa8q6@%2K+y84yT"
    b"%PXPGvl@Ei!%CMvXlZ6r&0L?aV!B4+%&LNS?xR-Y_fp&l!a@5<nDttC@Z{YWGBxUs8WNrU2?Ucn^y8-oNJ;AeNfH7(UpM#PfI|3q"
    b")h{8jQF})s?8@B+M51X}RJYNO7qWYc{}YSQm;%ktk-p8#Mnf(f7#SosaW4QWf!m_M2Q7XIZp0NLS@YN!Vcag_iw?-rwByjurmA@|"
    b"b3wuJ;Bah|9~EpPdls#Yc65xCM&z_%*4Htl6zgE?0OF11UUlsDn<t_zl|o)hWR$%1{k+Wb<y=%525dVQtRGNRoEgU+)M)>x_2{GJ"
    b"-G1raMWI*@eJ+C&GUB+%1_+pCVgmD7?Blia`7MCz_6>DT#mCEs76AbAEcfJK$Xrof$q1ats!g!WIc1^O8H;C312Jk|rReibF7Lp)"
    b"V{5X*7tG*k6N^MIJ}VmU-<>a>+^@b{MojR%*DdYxR-1dxel5(SrQ<134KKg5(O_bpa4hLk-?6kdO5y&y@)w&Rz)p`RmB|q4RQZ@7"
    b"wyc2T^AKQl-Ffro>f@&+6%%_&k-EN>LTquQjyLVHx=f$hrA3<D1zsKGZr$}#doOd2wr8`ZuB5$<oR9zJ_SIcC0!oH$1c$8i^W<#5"
    b"7Z91_j2m*|Jg^Jg-+jfGN*V_vF)acIHILMY=}>zmN&Z&oAB57eQuXmI&jCAi39PMKyK4PI?IDfmOQbK^v7Utj3&XETdKS%0wFEPH"
    b"n6vpKyI|c~=XnRJ#kzE%P7ji;aVjfIzhDM&4%HX<N}s?pB>jsH8+l83D<c2)Z?QJg^;|rFUbBN2`o)q%D~DX#Z<hA{mm=sYLP9fB"
    b"1IruBn@fZ9ZLc5R#KEdf0Owt-`9O5Upa*_0t{h*cLCW`@Zl1BHSfagtXy}#>(n02Jz|PX1js2D1kAg{?%j2k|6T1;0p}Im|S9}tM"
    b"EW^4G{DY~W(A^ePkLmr_b~%iObO!%vrY4lM-}VF6=gFeVZx>R8A##;iOIYKKBzByRkah&73!a7Da7|z9JNGS&i(co&FU)J*Q@NBs"
    b"FDhXzJYNa6G{cB`8?HaK77l2`gv;`-2ngmzLR`=0Y+B0fA5b;SqVbr-x%Qrg_b0FiBFg5+K->k7_2T-BceMw&q;&9E5{+!337Px<"
    b"WBEqXK-m>A7#~IVRFrsM>c)Xfx`}k5^@icX`OYXvYq}vFSC)wPEK*PcWUP__V$HQ`chW{FA$7kv>30(kO|bD!U)6SSaiOK=IH%hq"
    b"!^ZMicCn_9sb){^fdT>22X2N+zdH+bTpKJni*gM>90jy19Y312t0fk`FOWW~X+&Qy=zOJ(n~pkVrJmuL(IBf_Vvk2Yz$kaM9}kJM"
    b"SraAVD(`X6>Jf@MIH=S_83j1ewn|w_MhNhd?U;Hn(NNn!DBl7HXn-I+@0W3wkq?(Cl0FJ`L={-34z-va#5J}G)E`tUHc-gTNkGyM"
    b"!?YY0%0m>D?l*50%GKU{!M4{pAghPTioiBjxWhv3Z(a4GvOf3rI*;Lh{j+lgK39C4CLbA!ei5&h#_D$G(E5nf0}xz^-oUV%YW_Q2"
    b"VJ?|uK<H$Y#N*_kX8E};`><_u)0J)%%W%0L6qGZFBmtN(K7%(pF#~V+xOIX!s-u3rKQpiH5uqvYhS5%BZm(-1rzSNeU9Z1}hiq65"
    b"(+~buA+XQ|sjW>KUi=d|6nX?7&eL8!UC?9bkmM>8Gs(P$_FwvJfN*&U>*>f#dmQHBaVM?0fXknrEUVwhJplzO1B~_rqrP4MTkU3O"
    b"XuQEfisFpXdn9k*d=N|&yOtX)E%$)3nR6cj?rl@p$I=tTihAl5)OClQ=bF9B@|~eo+A|z@nySuWF<3~j8-ol;=tQ`56G;jc5SLjC"
    b"s4<DUTr1>}Wi*@1_;9CP@1UnP(@HDC^MtCnHv-kciI#F{VKzU8-#Mo2;5m%S{<=rLXTU1Bk28TM+Eo)9SjZ?!O{pq?%))r$<oiJ`"
    b"%c=<JQ4)sJwXyEx_AcM~E&~e??eOYJG-i5%6axdTjws0|gg?y|B;5=V=FFK2`!EiQNE44Sb&cV%pC0m?!>*VTF^@&O8<dWHa%MBb"
    b"JCO6I?X*MeGR3$Cdd--X8kFxHr$XfBhuC#Fs#p95PMVIe;BS`%9Dhr<e_g$I^e`mqCG7^^iRklnX72NJ367CtkoA`K4j75A1^a0p"
    b"j_%Pbh(9)lFgzNKV*-PDL245epDUa-`FC9F_Y0c3U%@nKs^FAf<py2-JZZ4>uxci|jRw~qj?!%CIv`97L0rHh4<URw$G6JEgk_VU"
    b"f9cnOi7&R-@M{Jd^I2(YnwI=)l-eUbcVn=pvpF}ilOKt3+f^8YHT_O*qYV!dxEh1zM-pi-%sIcae@93<XXBy;3@V$UG{npqZ{0Le"
    b"2{v5%joWso#Gi=(MDzHgq<jdliSxs(@{1dF)SuFjK{9{E{$@zrN6Y)^@Z7BPUPVS3AekYC40zx~F9n@vc9xm`|6V%#u?JT1Z`B`F"
    b"qxpp;M%+Tqcki1!fqO?(NQ4*mgmp4v{(a*Tx^Mdeekz%VI>LfkE#NG%RK*zzUn>{E>Z7+!7b##zam`5;u|7V`N|-Mp)3>2D482Qy"
    b"tSxVJ+^S%QgK_z1r&az;wRkwBT$s&vn=mJcv3ZE2K9PwW4{1mZ(Z6tCLL<;CTB!*#4%I*QUIclmL_duhM^jE-%rj?67GtVeeKdvo"
    b"kbH>|gtLs&DQd>svcx~?JeHlKa1sG~ItXAhy{^PvdF_9O1I;Z1ehORFifvXRMHM+lGzDq3$>BjrT)BoI8vGtxmcG&XnUj%X+~Hz|"
    b"J@5`9M}h#z0w5LZ789LV;q;g60nahcIZx2G-oYawR!?_9y5UYB(42Q7PD%zFF)r6OGc=jay2u)AK`zw^q}8DT!SB&@Agz8fHIw=c"
    b"Hs(X7Ji!BR>K>c_^pIE*TH)y<OJTyiZ-0SOVu9=rd&v?v8am?Z3c3XXmouR)k?XO3F_8p{1AA!QO@i)DbzQ<UfNd|Ybgfa|#M^-8"
    b"pt%N@!nmV;X=%ULo!;nFcVl-CttJ`zIi*u1*<qH8jGDiU<Z5NDo!P}BxR!*2!glD;hWSV$Z*7Yg%_bYB7?<!F9?VCfK%gzcWVkRa"
    b"x;t*}bWVnlKk$c)f{Qe1^Z0xIbu(I@U(RgfF=6Q|fM8Hc1+u-TfJ{^KK=<c@L}jkD-1Dp|EMThH@4p7tUgp{0JhHgy7tz5N;t)N&"
    b"t^WzqVTC3L*&*z;%UMGSpwi@~pE!l7Wv(g?B@LN9e+%}`jHIk~bsN%Ftg)Wx`q%1G?YMUYBEG+<KLtpsIUG;Lw)a0|2|HdW;G;m3"
    b"TYb)`PKVILJ^x2?;WDmmWN{WB5Gm|N;AG6VvR5~W=+1i{JsT6UkF(0Pg-ZfavqAlV@Pev|Raa3gMa)NQUmesmw=2f@!#iVPt+B=*"
    b"A@snbN?K4>12TjUoP>j{ZS&|eEJom+uoJmJiP1^GnsE332jsI|lQh8nkXgt7EZknpKE}SEwf)RH4H`dxFNc<&F!Z8rOhC6*G5TdZ"
    b"=6euKpjcs^S-C}K!B5VnlbXdtJlGr*;$4!J-x=H(gO~%-zsrt*=n*EV60zZAkq3#Qn5-~-?MU^|-<-Kz1XU*$tL3Q2WI6U-&0D}h"
    b"6Y*)E3i@)bPdE@^J)*nE&9G(hfIk;@(oSF!{hMo1Dm7Kf$9*JyQJX2{Z~9_VMJqUa*8HN|HGr6|R_6YDxdy7Rl{R<3VP<ky1DSRM"
    b"hx1f{zjjTcR%6!_kLssz*k%&|@NMis7t>F>S;^>_+=%v1++Z=U*bmuceI#2#`A9#%)MAi5YOJ(3n5*64q7$<Udlu-b%NAsOfU16&"
    b"qWnHdW>txrm?Zci0Uz&X{c5~k|GDXY$7xs~BGTff=jf@QTugzFAE+kli7vZ0m04l+*}X>JQF1Ay&YWFS`?lpm#XGe{9p0tWvM{po"
    b"In$T^4b!zZ1M)aX)3H)5a$6pg)*I)ac^&efOvHZ6v8-3QT^}9_eM0@SBg>k%Dv=)#jSbz%Az`&}wYkb7Qh<qf_KURyAGbj@LA^^x"
    b"j_fTsw%RT6t392v!5FlIXmCTNWD6`$6j?odJx34kvN)hcct(QQ<rxUMu;bZzM?LO}afWjjk+?e^ux{<0LQId|u+LKN{(+;;&X67="
    b"bh_DSj>LDDsQGi5hrLaSidtW|1JygQLj}zN33vC1M^YhM7^IctNfkg_sOh{Ot%i4}v;)UqhNNlc3wp-od#P!zlj13(UoUSuWM7K)"
    b"B@h|xV?K3n_d3v3H^~n8=kLf<@2NpW^<4B>AdJUD;f1U9GzaT&Lv@5wwehdz9w-M#y1?jBd+H#5h*urS$x6{Yph%C6huvB_0%nmB"
    b"4{sW0!-KLct%qKd%lQlhd_s5fw2{0v#=<gh(Q{~^_{2Gq;b!y{(w@n;UX2VMxDS2!n8rBd*7d86NbIO$&^T|xEp{v_EBt9(68&t8"
    b"WgCm>u;ioFD<gH(38nq{bx`se6$D+?lZ&T8Ku9Skk1Ol$xcmOCm~&3KzkV@0n1@;Ne2f6C{9gZ4vE#N#XPa>X;unm|;1ZA!h?TAu"
    b"x-j<a|Dj-Yu<W$7^$N2Z$o*Ssy@R`2;D$W>58+l`PGV4xs(WeO=#n4Ar0(@2gKu2LtHC1F4q5ST(^`k%$4Sz8jA}VL4;N|enl6}V"
    b"?&6Hd<5cLt6mP2q9BtsU?o9wTTVv@I>1L!tD6@emDAsiG^84yhzcv-BGOJajiSa5%zOB0&t!#}mWPF_T2hh{oX0pVg&EMHCpm#WZ"
    b"Pj8%5GT^i)_!?NvL^U{9JEg7iZgKsYC*sY$8Dj{@iufkLK!!Aj`3x0TYVgk70ozK$6ulzxy>BZte?+{bD}(vhq{v~py2##3&KpBg"
    b"5y%|7N;BBHld51JBdQ^|cYbE{I7J!OU;_-U-Y%KCJpabp#`iDVn6#>jQ*NVZZ);Mk;l4?vps8>SAQ0Ig8p*}$rz+F>`j_f8staP1"
    b"YLnQ<la%1<g{CN8nQ{*L$yi!n1|e&Bx!)!EQ~hU7rA$<&HpU!oSo|Ae$O(RNDS{$djVga?t=@0XA^8o$)4YnxWSJB@^PzW}?+Q6}"
    b"q}m7NP0%urA`pwC02uej%9h{JDOt08u|DHrpZ2LaV3A<Fqm{T%b+TN=P<57CILw6KK17+jnuNo}fz0%+=VHSOK8iYW_u3Ju68>-I"
    b"53D-~k1Nx~)J5;6nPBygA&`KhEBSe8^hq$e)Xeap+IaB{r3wICT_zhT706HuvJE|)CrAo<L~lBQHDZ7=e+7E2ekW6jBBV^uqU?RL"
    b"(2fuGfZ9XUc{XXE?Z7Mh0k8g%eaQoEH9m(xLg4=xIKB=w<P1MKC~uNSX<)FB&-9WIk-|5MV0iu|78BonXgkV#L@u$7YYoxg+zp>u"
    b"G^Y*wvQ|co?s^Ck&*u12S<vP!@}NwNk+$#0OPOJ)RyTy}v5G808(kf@&!4kcVUQT$k4*lPavtoQLZJT6OGD6uOBaZ(C#Uw@Cd$R+"
    b"rp3&fOKj@6Bha5!Eo*E_!}e8W<CYJA!(=FttaH@y{_<sZ8}i?_&}t}4z&@*9`1PTfNOyl#47?<KZ^{3_+?w~nRzePb_I495VN4~R"
    b"f&b)qs1ebdAIztm@F5?5!&1D}*YyAPirolqG}gwPC%KN1eA{EeIwLen5)27v(l~S6Quuanh6D(xpPtS*l_Xo%5*RV(ThBLEU@&X2"
    b"OxQDYxtcxmyladln$maPb=ARv;2Y<YzO^1YW<OHeVIX~j*fNn`Fjetvy724eClvE*+QqV;V|qY&oIqgJ^%3Q-c(4sU1!M!Q@kt@K"
    b"tN$%E#`jvQW~6uQi~h_iC6jh`VC1^S9kluQ<=1ObK@j5pp2os(&Un6YADVKZD;)uP#`e^?iXo_cnpEO!p<M97aYA9GSCuyKjQfvB"
    b"G&&zMtkV=f9L2|UqEjaYEq+^1-7Kd$7GAEl%O(E0Rra{@btGl~u75tE!muFW&kBv{k_B$8XuNxiZ2qno94mxD;`cv!z>bC|%oQrF"
    b"lR4ko7J1Y=;uRftudCX{?clL7&MT-<6Z}E5l_$vg6;q?HNA>i@*Wq@y1xR@RqoYcQ3)XVbc*ej=mpIfGwng4niXWxISiQNyT>PQA"
    b"{fFK4EG7#CZE0YEJM4NR4@dB$yB#WJ)9x&ImjgMfQ#ZSndb*Ztxib@3#l+OGONoA|L=AlL+PUgAC?!01RD{P@>&~k={`oTgH)PaL"
    b"OvWXx3Z(A<>3}>|NfSngz%+npb`bScN)ZYwv}0lQjnqcMQ4ROt8WG@1%aJu!IR4MCn{()poOkTF<>BVrr^v&0D5RPX$G^=_9znqX"
    b"yLiCRjd>sy#^jxs<j~<T`k4!O>?vGeCNDuLF<eRX{PMVRa;uq8lzAfA(MHD5to#}DYnb3F@xb_|akNyfY1g#kqTL_wp&O6M#YJ1="
    b"B%dw<A%;2y+r!8Ekn1jDci~o8(}Lt#qbEYAtS5hi-NCI~V4}O}arSPM8t;$Zo3+Orct(2%r()Tii4M%0elUOrY|2m)25vmj?|O_W"
    b"{uQh$_^mJMVm)x>E5wcpvuE|8tqeqMMb~8-6v?mVA#E6hD!#agS)dmPIx!O0ei|a?h0Q0$n{hd6@jy^l{*bck-LO9pI{b9dhS^<t"
    b"%$3d)r!7dBrZ2RO`Z}cFD(Po!!b=Toy2EzA1-7+hr`UnI*}f6%<VN)#{=lQ?JiDKRPPCoG`!H6aUs9v=Mu+G}&)~EO1S2G>E(;&p"
    b"#7e8A5qg3vX1g=q&?22${A^h}NB>l7h%)~A%9sLx+NBY|+^7t!vRX`TcCwrpfE5jHQzrzD&F1M?$|%Osy>>!E!00tNRW}v4R4>n@"
    b"2=g;)NwA9C3O^Dm3g##)5#r9Q+Ted{==VS9+iGNPNXrH2_IvC@)eg2`1WTO@%y+FL{@xpl8>nFuTl2Y7@D~#-!F+-DYw9FaDD)7;"
    b"w^R~qIF%p?&cppk)&Dz8kZn{U!JL*IPG)Y(@y(aoxR<Kg5dL6;QAyG7e78H#&El^iUiXe=u*5JRJdo2L<i3JEA0j&Z-0Y5_PI&|j"
    b"BZo=ay6l$=tMWZ{pz&H$+#1j7!kP}Q>NH-N4&3=mVFIFo8{oAf-s+ziPPdL~@w%y!3Js0Y*5!YR9<#E$%FULJZv=g-Oi}D;n-bgL"
    b"s#vnr-~lc<V_s-m)QT3@Pu$kqjQOhTI+2t)kf%KWSbPk$SSWl|g;#)+&m=$s-iuvDO?g5#S^R>Z>TcK(rM~}K?uS_S_(lRo0jzOi"
    b"yPy-f*bs8l_!0i=5CP4SKvA!F<`opzKM(r&8W$MQkxuRX&<X2xb(T+c9<i}4&Uw@iO)l&>76a~vB``7RBet|eB9l9uczNZb1hp6J"
    b"8@ucmw8J<~Q7GS80AnWlZOJB^wJOoKDIuawg*J#EL`e#-27|h}x0Itr+LAn!M9n^nP52H-WErm8=#iWA5+vH(=lX@)E%|@<)iX8M"
    b"PU6BK!5G-xcQ}Eo<g1_BO+seBm}W%eG$!g0TR;dNc+Z2`W3Z)N<%;AoiWn7gA>@rQNMz9rpv1HU6qS2Aup_Fb?kBQ;kWE=J9y&PG"
    b"*p5$w>w2ki51m10OE{J);1bXx$wuj21SdPS&VG`Mo#6VI02~RZGai-#J6^pZKmX^0zk0C>7f~p5S4tnJMD*D~V(2e6@6Kf+S1&77"
    b"ZP=~E5iTRJL(N8^<PAtu&HbYkFI_Z!2n!j5d@f3q=_)@FAXMjUE(i8=oA8zlX&|TsM>e=!#uTq=bA7btR*@``RcXYG+0`5B9o;A)"
    b"q{dtdkfMVd$1swF#GoMn1yn*OmsI@BI9^kR!olqo4hDzC$2h5tR9o1uV#{@3T#DGgv($H{Rk2Sv3u2p%>urQ){?S?$S;%C~^9N0f"
    b"{M4Z&XB846e;XPnVQLMEq86=0ZypV=oJ^&$Ia3eLdEL8bbon^Lm{7S}jeN${13uWs_3`ip=$lN47(roz;L2noP4Z?uyJ`iWyDicf"
    b"rEm-Nac<h-_bt~Tz!>l8g9IvmvrQRiq7JRkM%4F&Gwi~G1!C9^1l|xpZ~^wNhnqK#7KES*2y<3hgW_Y$NQUw!3U=63=)WfkeEi^o"
    b"VkC^njEW}oG*Y+2Yem0gB@oFVefKGJLfiZpy|EMmFO2(y8RWS7sfXk%YUZ%yD$_iGHE>dFXl&dw0f!llK6KTWb_YkcxCZf-bw|a2"
    b"=PWYCVKckLAV!%fga$6xsib(wC(?~e_R6JCiG5G^R%b8{2<O3;m5!CrI=UtM%9RBz;M(_Z5KLqQ%t>`x4$Dk$>`dkK2<WXjNG`Z~"
    b"=&KcWIT>z8n+R@!CO5Nhk|<uz?@VRnhkBJOB9fGO=6WNKlRi9axJg>Purkp~s|Q11gSH3fyv=|>?(kBdixvA99i*Oi0`|<OQt&{8"
    b"p(%BQC1TXj@R$*`ET)}+zknfw=%EuV`d}UefvW4|bgeN>`qaZzMZV4-P?Al&_$C?NW<&vC2mP%Z$AJFhm+X92s%5qqnI(HIYBPd}"
    b"W)04KxG?z_$*wntmd4jS0&*g{@X^AQp%5FP5m$uPeMIi}p1&2+*cHOTn4cAMj+dH>W?CNI7Te1qFD%x&4_D~ut3~tGH9;)o8Y`Z~"
    b"0o*!4Vx)@DtjafQso27tC!!D6G|bx?k-qnIuP@uYpYThVs-9iepyu!yY4kcR4Osu|<{XryIq<@X84(1!Cd0bo4HBm9jtA+T!X)Gv"
    b"9AD##VCi&pio_19p~e_8LcycMjMRvDr?gDvcE#fORO!!TP=gS0+%IN3I<Ui~!YtE&E73h_Cr&}55o`8Akt(FMRJf2U&J^0@#!Cxv"
    b">TWs?N?xdSYP>N7S`d3=_N@@o>KjHvrWFkV+>JF*{~DC307r?nf+X6wdJ!FQR2ylDcb{O_&E=`*II{xR_ilrVAI58u5wiaNb-iVi"
    b"L2B?4oZDilZ2?yBONAHHEp`+e1t7NVej$NKgET&0Sh|G;Xa&Ma*A}jpH2xrhu70cT+W)y2T8O^;c|@~1`==AIoeDFV3EGBPnc&p&"
    b"{5o`mu5<?{Yzx*3l>+~Hz3^^W%o1!7ufKFj@}WDdTcW%t<kr7I|C1fGehYG~hO9LW4<~jif|()wWml3MkGPFb!IZ7T_c9AhfBzZE"
    b"Vdh^<S`$(T7Nmh;sY^ZqgXNLsAP5l6+n<1JfiPp<N%c<bYyWEm3=zC=zxRG(#;zpz&R)Xhxn`*78*x5V5(O<1v_~9$)yn^S?#ynE"
    b"nj<%h&v(^o%~Re6-67D0ZzcNW;`}!$X@oO-!n<PiIV045wsOo3POnn;S()l>>~r*MY%-676iidgLEuob)M_rU(CA><I%*azfVAUn"
    b"F(ksebF~4Ku15i^As@cMTAG%Lqi4+1mqN>vtJUbMV~rnlL@%-E27%6@f$2&Y;?B&=59IsDf;}Dw_F7c$f#T@0(?MU<N@|g+D*&sf"
    b"HjW(>`mwqbUOeqhNE;y7K1zWhJW!1BGDm+#DJ}o>@FosikqI!z`YSU<1?{ULf)msp#TG4;Vc(oX*OK)XWLC&QhR7nx7a7OYU}eWF"
    b"L;R_q^IP_?17BFGciQ#~IuAC5Wv0mT$kZm8UP!!RuUGcLZz{>JtRlaS9_Cp4sM*M(RU`2@?O*B8&FluJw%@bYNkzr*0|1Q{pq6=i"
    b"YE(J$WdNsW-)I!iNuW&mN!Extpg+qz-p3yoezwyZ?j1N8-HR^ToMkT?L7=i&YK<I(Nw1x?I@(rVbc}O-!X(Lb|GuA&IstKf3#WX$"
    b"`3pTtbgxoHGD^hzTs)XM3)v1ow%p{jWYT1%redP*iWshe9}n>S<sh@pd}CB@i$vvX&<z^8LfOFMfSASSit7EUD|Rz<Lh`E`SHsXU"
    b"S>xN}w@VAa#f=ib<aqm+?0nPQv3d@H&y1-%-+?V!5$ubl;IR}(;98JSb@>n*fM2)gCCs)3rl_F;?5fQjBf&F8YsczdwUQlsI=c1j"
    b"$vgyl;<5w*hN;u4&jMLm*Gt)H`c1t+_Dz<8SuxIo-ZQo^dfcy^&QUb!-X)wFqJ_nC(QLg0aAYULV6&p(ybZ^ZIO}=<no%?{W|Pt4"
    b"><78xA0FNQJ2rLvCg#0oPiI+2J}?yVPba!`igUx!k;wF6H=1(nQ%fBinoH>AwX>1^FULCVCjXv@RD=Od6paH+wydV9={OcLftVR#"
    b"l<?EH=}y@%Nn?IY`W#p(P<6t~j_K<SNwp`3lx<y5P*=8~a-3Ka@S}en7tAlHUD3J1IhJUY|3PuFf#bpq!m8*J5mz~pZ^Jju3gf%;"
    b"J!(*r8}h%<2=}|FQ6R7HU1pI~5#guMY6q5`&)G4^GLw7t0yn8+T36*Aiep71uPY?gf1R$)MKneUZi;$kZ{X4CY1u&^Daff%HzAj*"
    b"73g$5t6$Mb(4))RWh1pHkSrHE+q_t~#Ii(sF;!%;Dv}n-E4RDjX+skFB-DL<w?M|nS6$8v=|QhS7GkCaX&wFRxDu5-IefRSFSQ{n"
    b"y7zl<xbcwH4M=}%{sz`QzMT(7k#HK|;k<@Gi3o}es3INEY8K`fgLfQY<FKs51}>rWK6nIW6@DM<?k8PL4eZb40UuNs{YiF~#;$}B"
    b"@(7850tbH{8W1GhUM3VYZ^>k&M_7pF@uqZLak7`6-MD*4^z))U60N5^!L7C{K>I6RMi~+uEUj^TuE36K!NKK~aUyLpK#%prR&qXf"
    b"(6IaST|FMWpA$tA5wPc1W8)XXk&Wg=+F9yqW$Kq&*cKZOv?$BQLV@`V+vb3y@aV;S6Dd7nE}<W8gaj^*5Tt`qn{%f2eeNH4BJZM>"
    b"NU5kXwHht0qgU6>7?5gz5n*1nReJ+H&gYIW7p-n-hk*RLC5vQ@{4dHe$ft~DhZt+JGMv>1IP@;<gAb9$V2(3cZPRNMLH&0`0`+-H"
    b"v@8KEJl^M^>zw=$O_!#<w4J^#ZB%2dIO)@+&cH{UwB=gQIi2?W)o9Rt)&$xvZ0oUIqvxVZ#1|Y9gN30W!hhrd!nV^=Rwf87{%I@u"
    b"G$|1R6gTYMY~d2g&>~JHd<Kt!65p=!r@yxPpBCOECEzq0=uj_h#q02mWxWm=$EQrra^)dB&t#y?(EsLrPN#ez|0rsbacqFqK4G7J"
    b"V04@h^sx-kbN9TrfoSi?7u|ot0{AsVpkF&%Tt<qUz{b_n%tsDBSr+JJOBsY~DhjqdDNfhi!?R@*igO^KL*8W5a)01{KuwGcqZ`hG"
    b"TzQWN{+{syboezmU0!FH;Q&~1PpTQr8kv^|_S{Nbzk^2yZ=b_zca0{j)v7fogM@!Kg6^mpFdycB{DyL-Rzr*LA8{)!JC&HAX=7K)"
    b"RWg(q1y7q35Z?8OlVj3oBK*e){08^Fs<>r>2woLbme`{3I_E@I?tYTEQ@WSk1V@EDdFFWJgN)9AGaDKUn)?(ja9GsKQ_*wX2H=6("
    b"!$kOZUY;5_Ri`ClynVL$^OT)_ZK+$UYz4-r;FitrdEYqca%kk++}voeTQ|q|fQe`?(_7gw2dRa!i?e-hZ>JY)yCc2oElPu5>9bo8"
    b"fgfqa!#he<qN43GeLl_=!#(yVb^4vLIonFw2OY9p^rK+O?)D7FXtpREtfs4VvW-3!zvdv8l84!FD-5wo_bP#5-5Lf*?qj+&JrraF"
    b"v`xY`B=)9lrA^s^UYV|y>RMP!oGKto?TUqh-b&8tx9zGhQ68VGGWAX`6L6pH6^dU3%7nNfl;Y@O=d@A&Ef=}8I5p9cmTX^KspIC^"
    b"2${Z#X9{N%OV%m+UYK>KdcqCLhmyb0s&#Jaa}qw;-jPWH!TYMZmulD1Z;)Co>?1g<Hg?7}(x<pat@PJbeQKnOe4$iW-x%g)>^|S("
    b"N|~|<jHFg?jVz@2x><f;5Kf9?axTW`Pq<Iy;bL011lC`o<&QCgu0+1N>L`n{?NDF1$NSYQ>Uc9yxzPu?c&**{D6du4b69_DH@J6)"
    b"*_*^9jQoP8_TDaykoGI3dIBuCg0F%FQ^sa0CH2(cO~w#$p7O@_OzQ-2qU~%pI|B`CzjI%wMQz&*VeaM!qq4#GcHKaQjU|3bB4A5E"
    b"1Od)3DQ+Gl0GL6&{bvnKy#V6~t6l;PHKpqnE+(K_Rxi_=6SIjv7XUEkHPKC@0h!P=o~6mKwH^(J*vPr?p)1$RJ_2#P6axHl2L8Yz"
    b";RPePsNQ9cC}1^Bwhzm>Vzy5Gtdt*%a|~<mezgVoxan|n!OzjGyLoqX)djU&MNv~YX?2^8(;gQ~ml|49lek6L2h6qHM^I}J>FnY*"
    b"L@@<cjNF;=$?jvA{iNshjYIo0ml|i9Sv7m#8iQP`L{eViB|p@NtX&FL83BZRza@laKv$wsJ9}`cE+*Bl(}82bq7W7)q-%Kdh$m*N"
    b"mV5y*eF-q{L8%Tj^toa|L7X&tY9_{)ThQ-agUeWq*i@Os$ta1*wWbvKEfk{K9P33w;-p4As^OaguH&x$vFN$dA1C%8SN)sq>7WKW"
    b"VaKNV1&w6(U%Z15E2^{LGa`3?`>Md=iZd|9&;U9Zla_ciPG0{J(w5aQwd-b1yGPucu@vY49ydUG#c=Sbc7kcQ;^y9qcv@Ji;VL$c"
    b"W0+<x-A~T{-*&Mk^Js5a1k5^-FC4^rQ~3JAZ=9r3XxAz!GU4pQ1rz^~IPD}c?atJCAljz`6I|jv2Jz$q$*`R~bB1sim*!OISk24c"
    b"wt(Exhj5;!=N%Agg-1M?*Vrv;8)fHtWb5E+$)3ha4UeyWDLD$R9Qci6oIIvU;@bt|;7F6cA0yIzGPMEWVQj%R+{!j=ehm7u8Fw!g"
    b"Zq8cRdBv@ZC4T32NPAt!8<W%K!|Ds7HC~#J_%(DH@Vrf_!`iY8&NfYW`?wNR3PbI{7wXhZqrB}O%y2hxpqoy#<&(aEkvx?3e?S8O"
    b"CGWlkA{leY?^@|+Yv)D2fogZuxb6Xp7p5bCOX#FI_=2>hHRCkntJKu@A;uVx2ERIU<^-FT?fbI~f8`)CeGhC$+m|J4DnGPsEhHh@"
    b"0*0jjvA+%qdi987qKz(`7Oe~G9!vc)kP@(%UfiSEiTUx589|VOsEE1y`<w_mQ6>Hr3NItOay&h}LXb6_y!Q?5BZxJQ4_#0dz9vuA"
    b"&-Ke9!srUYeE!wGqW*>Xs(TlC_rES^v+h7%U~Z(aJAvk^5Sm3+fy`0c7j51gUj)-m)~f?Pxiq<vgNWYL<#3Ol_BD3Yfgoq4a9SD~"
    b"qdv@AVOoh!qIGV*6s&(9oisbCcBiD}loRu}rtYLiO=o|IX{e%+J&x|ww5>?_<RpF*`tz+^^$n4u6EaUlwM{Mr4VLD+wU|p^FPf*`"
    b"LahVlXMy&AayRAIXC>k*#C0PLz4r)54GcswAo#1`E>GX<xJ>kpbqX)oemBCLOtYPiXWmyl#ORjsCs5p5kWRrqidP{Dj6uT}X+oiJ"
    b"N7zQ8V_vi`*_KZx3Ws5w>5zu1LZ(mQ^Uy|<8)>!G*@u`WrE4hKBN5%CnQF4mJ%JU$q>R)@2x#wy<!mV&ImhGHv}OjoqzwYd{-JSi"
    b"3RW5ADcL*7;~${YepxSJGkfH$@K(*V^QBoMWJ+wJrn_UE0Kfj#HA0%e9`iU(<3fWer(dE*puh|QU0)zYbY7_E<@dPAL=i&P_`<ml"
    b"-CLB!R&1#vVO2zih&Zyrl)~!Dfqyh+abe!$X^e7{a#XKSZ7;*%81=_xV5o5$Vw`4faIsZ##g~zqb(|E0+J0DT)j8)39~W-eb0DfV"
    b"2)eo2#09SN?^^YTWp}zJ(YPvT$0{pmnggX6Aanq0i1q?2?B=Q=3^A_HD8tjw#XzN&#(<BUM}Ljc!bPxfhH3%GU&5Ycj}mnuctf;3"
    b"#95XECeev791DQAaYwr%2%}50Bl825mu4f6r2Dh)TbM`{!C17q)9+gI&n{bhj?_}Sb7}2~6br9pcvAC%7@+@>{gEx--W}h8&gS_@"
    b"hiB`Rf^YnJfkie<M44mcqY>g9uzk^Wj$eXyVV19=q1T13DRj-@ZaSJ7!CJCHQPH*mWf@>SYnt*mf>f!i(g^o&Z9^p26I=VB0($(1"
    b"w4>yGkrBiI7P!h|_B8%C-w%U(SV?7>W#kyL+@yIub)_XRcaz_uk`$Q)nkx}(3&tJ^!ubD4w*SgvD|ezn7OH?8U!w)=OMG4L-Bzhf"
    b"948~k+rubT&MxwyyB6@z3ioW<P724V-~{<NtSpZNDnCv(%eOuwh&4ea3-&S19dTF1@C9VK^8dbEJKxGfJ`ec0sselcR716!3mM4t"
    b"immW<KY;hpRP-V`jHaRuS$6~^@t`+H;p@@=ibpjHG$=RPz149Imd(WokhtjuN0o0D)vMufa1}#_Z=9X-S<@-7Ztxj<tYuyffDx-;"
    b"5K*Lig#6vGtYS5==$jM6BZW!N+LSdjl@h?hHR#m+)ed{dSIV0u48iw|j*Y0lNX_M+?-2Zn|G4`SH-Y)m^G^epoqG+MX~d=77<vq0"
    b"y;9BJa8{16lUXerCN_4bgGH+2?9*hgW5wxvHT~y;14bNPyhT-33RND62X$%CLB&W2<`m(IVHWlRyLsr-{TVimIxKiBen$S@>#ze5"
    b"LJGS7r_2Xg-oUG8@DM*yAUtQTUZZza6eEMng!{JQBdfQJhbNmIq3ft=PRYZ>Tk)309S`W441@&GWsDV%G!3xxk~n^ka{9d^Ce!#N"
    b"Y<`MIk=|iImUi)yf<?i9&0XB4F?Pqaq#4OrlWbs0Q8tk&3<Kapt_&RSz4T0JG8<sV)S;U(tM91&R}ae;Je3|uQ>yf0k!Ros$0{*@"
    b"YRhHzI9cMFU;wlhQ(fb5TuDUff-@DQRUTsT%qdJ0fM3!N-&8F53uRISxQm;A{Mo<Bn@tz%0Pkoms$Z5t)(j(<k$bo3<SAbuoCt6B"
    b"*X3Opl&?7Y%OEKl4vP2JKa(rwgZ6P^rh`((hmY^4W6r4L&GJt^WgFEE+A>%kCN>BgCJqB3IO2aSk%e2+?q;o4$0O~jWEt-Z-3H5r"
    b"38?C^8@660`!L^@&`Jjf7U<(Jk4EH$lbx+fz_fAv_GC|r0JWM{rEUEHM)AvoFqJ{?sMUll70Tsj@QrWN+*vfcH9FEzrCvsR(N<Go"
    b"N)JYVSUTx?AuEGQ0N~I|LnpAwtsG{kIgWgBGJ~5rH#<a{JhW0s9{b73IL`D|e>4Os8BQwss87&ndYtJXSrVln)bXU_o9aEa#*&bM"
    b"qOdb4qP@M2EI|?D%eS_{aPi~v5fm0_Pj?FgjzyUu{x%??zH5h6&xg97*S<PnlUoz7n4RfC%?{4WX%sLV8Wt|roed`mAcvSF)FkM;"
    b"|F$lIheRT1AhMfwR15hvzswBtY+<>{mol<$`57wIfEXy}UQgJ)zhVI>X*66h$fMA`-kwMb4%Gu2#;m?OkrR99otZWE&NTb6APnFn"
    b"GBDB6&6=$r)m*ecJ%3ApR9W9V?X$y|DKKoXU0IwN7EXY!f~&<;TrF&XLKW}PYQJd>IA5oBqjiY51zZ&0bVzQ8mI)C-&p_;n>m9D&"
    b"vHQ2hA+L&IqZvV%|8hs15D}Esu%;m>2A$n1mejh;sev!UtPRPVN8_>TuiI5=O@RG!uHuHXn3&5tRj#Evv0wj)5_4$(Uji9rVmb~{"
    b"T<a1$FgmvuhQ-?r($6udPE=V+zc#Obryxdz?X8dE`ZRSE)i@U3$$Z#YC5Ac{pc%dqOe;MeyK1Cld!Glh`J7}QaqwIW4XiW98KZZT"
    b"Un9Xq?4sS<-^(sl9?%^2I};~6@`_GAv%=gsH#vBW#o@l|NHJ-?ENb?)B7?2YVrTtL`svI@{T!@yE{qbS8K8qFTfd(9Pw2%pJXal0"
    b"<M8;bz8*o+?~Kp0L{_0p-m+J77<_mg>IUeWJXF!ixoWlJM{$nQ*ln#!gxwvcP;`)y_N4WvQ4<~@qW&h?jd-XPZd|_i51mQ&+7j^N"
    b"oS)6WzQY(Bz3~8i$w7&blu+f8r_27SGk$cL;@zaQw0xySlissWT?kX0a{dSFD)S&T(&owtKki1)_d3`@BzY=3MxUK|5%e~#<iScS"
    b"`V@qZb8yvHQu7iG<NejCGqs|tMIYtD&e&W04&HREKiQ3B$ZAtRDuSQK$XwuO!*D0#OV5}Yp!~1OU4@L}8%9b2wH7a^xjrbU9t2pl"
    b"w&c#ruH-Na$RM(ECY?^j)PVpt#y#du@*PDDAyU|p?N`A_tt@YmmAt8w{lI~U`alrqFzP?oj|ammj1jW2a2wGrwVd@6B?fj&UNjEo"
    b"X;y)Qk<ZmX-tJotnE~dD2hKWk=;fOJ)w&c!KirxL_TP9;>!9*o?vR;{*d$}BoZkTXcbcwGBV*-6heI7_n1_}Q43Xt=)X=L0M|8XM"
    b"1nZr1`=JZ4aAuM)`n}`jc01Z%_fl@T!*8KD=b2993R`kJ%!FPT6wqmhJ=EA(^Tf#jZrjga$uL<MuUQg|C$Vy=%xU9kfJ{hD>6%UH"
    b"t6u=R@|ScY;Z@=PDscT#5o5oz5K^J8wWDceQP&C+9buy!JV>X_2_To0m<dC6d6>z<aF=eA;maoNd$7&n%FO`}hu1P|ict;LNf=zz"
    b"#|NG<gw`RKKdPChJ$-S7?Gvg_mXky-CH7Pe`@TpB!-@AKsUJ2(zf&nMv(h9MM(P`Ek1v$o4^_++fu78oW|tOT)0hAGAhB4ApNmuM"
    b"#^IP!l4!#@d!rbS9K#QP*fQ7kj#TJKIG0FTDhEG^R$(3s!3OsH5Bb2yS-;y1o@`Ns(P6sG528Up;=zDMA!DOv9uZ7VY%~1qCX$8o"
    b"Y^}Fv1NjB3hzoi17VenWqeM<_ks~E`TahE*81z?lg#v+WHoIOU6uS73vTT;|1s_Cu7C}bopUtickSidUd=jum5O!r_vSr-pFCd9p"
    b"0b)_!^CQa9S${#X$ij5H^1`BR*QvA2Mr2vacAGZkm3zENBcE`|(7997taD5j!zKd|H=G;L0Rlo`>vpn-81xETuhMzbc|bxxuB%w!"
    b"8B9mv(9z1o7pcs38yY?d3$+&!n~o&GTXLb2%b-+(rDZDXAoQGcQ_e$lf)n4#fCh}w>bS!x$&mlP7l)Z>o#hAN7tRa=HZS96^R%_6"
    b"9IfGVlWt%rGZBD%80YKS5GH;zLK5qW0wE=b6L*}^X&<$!MatRhzb+k9@JICYW2c)P_^eVv@pvZuh6c45kmsvqk@$zjoDVc8JejNp"
    b"$-Qq?xH<e}v5QJ~KK+uAffh_%?8<iHlW+C`#HGKDmewQ52`3S?Sf1V%Ha3Q)-@v~V#NF!yB-R_LY44Ja0mT`#sR*GEz(PXS4mE_("
    b"Q*4f54btGLv=LHz^xotQk<(ayu@_t+Q55$6ZtBb=5L0Q;cN9wnCn0N9>>l=MD@q0sMEZei&f`}%5=Yu2O1TIq8?#Y$H;C?VSk8q6"
    b"TTo*JRN>;>VzF`~<d9tTR2O2V)@(sk)|#BUx<kyvtc-Pq+ucF@CxPRHF$5hgG!fZ`SVC9kK)OS7lcrltwb)J{ie!;3wZJD%5kz5<"
    b"fy&2@IMV_WBWAJ;)M2X#U~uRl%`-0j5HrwiCXUiYO*+_N%e1i06hR8uW@iN#+I&^6<RNw?)oA}^ud`wl>Zr>vqzg;qDh*326u$c="
    b"9p)n`$1_Bjd>gpnp*7WacpDYCtU1??sdQgNe^P@^$t!q~Te@d2$ToA4<SzUpk2D>6Eve3UxwS#;H9G(aT}@=RX0H9IpRSx4*FEcb"
    b"Jui{fOzryDy=JKPL+IseDM^;_l2V@qXi*>*SI@GcC$f8l+dmO2>JS5*`r;5Y#!B>?>BAZmnVxXDmxVSwM7Ptu=488Pk7oRY4A6AK"
    b"!k|bBJUW1iyVAXJd#j6t_J>)iL~N>DOVau#f<Zm61Ip7&D$gz0;~k>=c0DxIC}GD))ac;UeA;a3!n~D9@Kk{sZM{|zvY2e-HtnJ%"
    b"HDY^q!rxE3oFN)*F$X{azItUNPd^$p8uSLTcz827=~uI~Cq|v9$IDy_O1>}MrYu3ul(@71SOkN?vS9;dw;_iD7BMv*j%=;}sW$un"
    b"e#C;gS2A(}38P}ZEL7r%rRgve5Fr3mTuH$YVbTi#QnI<&aizmojc%Zy514PaQdWfhgVDC`)srW5LP4rpIRlxr@Kc#1m#T|4{WanN"
    b"*HmESL~EuEAFK$uq&wOvXfDoh-?FK?R&c<yXkU71K`#s;k|X<k8D9>c@Yz6QJ5nmZ`lvyiBB=)J5AY;BgQloT;swlWrZFNb@HoBS"
    b"U=`kbTzCir$^lWTwBb$_mgI+*kee9<10p{gjBHc2A&b7|9c+kYPK}7+37S2Qn$V=>#@bpw34=v-Znq7w8f4=U80VV35QBDPn|%iV"
    b"ygyG_gI%La7eO?c*GHHg9Sb%%htrlgMzkAH7*?7v>zHquTo|(ORnyJE3xK;tq39wq3esb`P9tmq3+m|Zdw5y_rycy~BJP9ZT@$CH"
    b"s3kfaIYZ;P*STqhA`4dbuql|C`NFz;UjUfdLfbG(Raa>PbQqHe*5Ij(b}Gz1w~PfxqTmxL8bUhvKhHu`Eg`<3wiDjHpB04Y>U{Y6"
    b">m+19&v5n3zq_Zh-Qc00@?@#x9!CDBND~G3zqxElaO~jgzjW^ycF+t|K&bwJS-me-JrW*%x`HdT42Mk2W&A`!<2t7<c-xHLmXQ6H"
    b"5?QTA*<*6jtX*#6I%HYi9=~{pEyT+E$T$@(J<je_C~ic_K9X)ZzohAma<FeswbXInv^qyMR<e%Lik!HiJVY{eF)aLrE`R_EAT8&H"
    b"b+64ne2N=#a)uw;_VEhP@iRM+I&WQ67B{a*uYIL>g#tz3+a*)YH)=DJ%H{ua{^z~f4)&KRv@lk*w<!0k1~uqrFN%P{!rm*dQC}M;"
    b"NyNu&O^+kFdZ=80Su;4i*j66aZ-CW~Ql-rijL`J8kN-4wVP$~|NmxD7{?M2+P`%F<iKg~6ZSq4~wrUi&ADfLUgRhbV<rvStVpu)N"
    b"0BufIr8qVguAiKY3tqiJJW7~$#?m6tG;c?}sWp*XO4N!J<r=%h_UrQWr5xIm%?ZJjLPat9nF40Uc`P>i>2`KfsCq_lg|+Z@=~xwr"
    b"U!^u4y`+Lxlw9ol@@l=PRKj43L5o#%vJW|NldN7S)zt9MBvmL|=bIMF?*LPJ^mqX{bcy9j?OGh|6jL{G4OQR=Y1}{~fTkktQArg%"
    b"pJfr!pcU{R6mS7TC73oGNP4$28%0XsJN@jf!?SORGdL!Gs~Da*S@DAmX>tgAP`_a)fG)NA(X(I*9EUo_z`OyJ=LIe8OCF-E$>YzC"
    b"6(<P$oNafiDlG!?3${`^zj<r@Kb@Bq<5knz(a}B;onAC>MlQZB@{q9ab%!?50sUAq14d)ci2Rv9R5Zl>Dh61DrydfBnQN8r6`Uq2"
    b"(yg@p6Rb`djt!tK%5<n&@wC;SSDl88z@Dp!z#~ZtEun;&+3*4Yq9>S1+E}+o$**B-3bwE8E}Vx&RgsoppoIO+9qfmB+wFTYy)ytu"
    b"D$U97b7H6Wih?Y{Z_aI6!7yP#@s*rRibCyn`$;#r&kSq6Yih49g^IJZcpc0M2HIiro(O{W4h_F!KwhbDu%wGyd)Mhw-kAzNtz%YL"
    b"=Z54H52%dt1_Xts=-l6gwGUhe6EtnE)YE176x;;|@w}aurc{eo#c6FRpukFB89jh<x^Mbl)~tDRf{I~h&UBrWyZk-lpK($8z2~ND"
    b"^ij#{gs8=FW=^Y}FH1QOa>6rAzUc}(slC@9Zd($1DH0rhJs9=>5Ch=Rt0WCc#5TgUP?TKb^_Mq~%E(V2zkI&+UY}Z7yb?=oJ-N(~"
    b"7mz?x14&lEd-lXsS41^L*Je1I#bNOBF$Wv-cArbML8lF`EqiYRhBs6kODDl5)*%xYO6-gD(Dw-tL-;*mfSSoYc8gCD>(Syv`=yVE"
    b"%v+6ob)s=O>(SAzXB-F#WyPWDFYXSIKGYIG#T}ZhxuTqMLco(913XAOn?}hT=XL%M&NNKeWLjMlJ;mFK(FcTwRy8Jbr#Fx{h`WOk"
    b"o5UK<49J4{%ktyr8J!9Qe*``BkLzIu#peES?V5t3)>*@%*CL+mYWfmv39JVAEJSPH&2O<9BC12-w7sVNH<UrnBW8DC%1nRnNOP*y"
    b"{gC0VsmjfX$JR;{FCRa{Z`y!Icbuy(0!zY5oG|Dg*E{v77pN%@frZhR3W>#nffeM5PB?tGhcKX!KE`+F@IzeTnn73sKef(+!Rv8s"
    b"6<?&h3=zjY6l1t?lSB^f7YxsLAHpK<xXF$Ghd9Zn9Svv!Tk1+F2I!;<rH>pYjt!FvAXNc!;brDr)1+dy;8Htruz-4(d;V1lpyRMb"
    b"zQJC(2rs{`D5X``To<6Cmsw8P`_RY6Dx-%iCqE?g@|9wbc(8YR9nu6JA($>$D2U059M%k-|3krp_@k5cN#FM;l>YZ?BYi|G)GF!S"
    b"Pf?$o90tXbP?49~q&v=J6H-b8WC84!sDt#Us~35@`V2nyVc)*S7TG<WOBFvllnAPSYG6{6aG+^!DzU&N_c+0z%aiHHwRP<)>$K^?"
    b"4%}S0^4gQRX(a`6EF+X?e(S<ZL)~7POI04<ASRjo-;p>Lr6#>5n8_WcWiSpRsj0f<+;WG&E&q+Fj3ShqIXxivrFfrL;qZP}zS3+X"
    b">#(mGgP1y{{6XMK5^0+n1hnzDG*lRxCSPh;@J*&^7O^3Xf0p0Pth4R1H8@uXe`cKYpCK(P8=mGTol~GbwWty}@3Q+=5NN(SF$62E"
    b"$<4gbBzI!&e@5K16jQa9Bc#>&1hdMQ;BI8-2CJN~@)AoNsOJB?4QLDXP$p&w>bR+WcckTomLt+ijvjEk1_ekxpIkKI!HmS(fP$wi"
    b"o66C6peti!%kNg_Z4(1)?1F^7<hq53^QvKS2)<@Qb^1f<N>)=BH4~G7vlYIQ?mSjhcmF`VlZK5jfzsHnFnl`xWJiU0R5wg>IGO2E"
    b"5E(={Oyx$r><w3dE=fTBp<dX9E|n{`7t1-*S*L1puYR>aex<nF{gSV*Tw+td8*fvVkK-iU+h8D6(0QeBRQs_d9dcSkfKM4(JNL(>"
    b"{1eby%LK;5P=CmZ&#yR3#9XiU6L}7lQMcF<>oMxq9TDVwzzSbDV(gct3gDP1D3H8uj)@xwE(Zf5B_O%Tb9E+$MJLQzwc&R{UG3RL"
    b"KfhP*o;`P&rkH-(a9=J5N5xvN@{pF@4y3(mpYi=a%8$xntM>i=`gr*>d45!30jM3eoaYM6v&_2(FI>t;#%Q_r!<5Bb<)<c3B9`hy"
    b"F~j+3$)y9HwUE!)e)UpRjrmI|6uYi>Lz*J$8VU8t+E#=mkPcF2|0wuvN+?gs8l5GVm;c%_Clmn7qinAOPbr(*qu72hCLNE7K~8Km"
    b"rWC~@8%_7G(UY<%DlTmk=oh46h1_KPjVZy`1VNZ!H?<9gMcx)=#w=B8XpsV3W|=X2^$@vUnQqbP1{Mtm>306e06S+DpH7P0yRZ(#"
    b"A&(Qre-3oCg$nHXq>})25Ry2_vMBv#fp!&(w_%HN*M)5n5+0<O^Sx9+V=kyzg@35-M=7Q@(V>V{5Tfg+aXI@@MqjZ+fC=sOlG`>n"
    b"YBb#MwSLzAlhBc!Lt^V`=R6aIhx0IejNK+q-!JeKDK*cEuomd9iiuG-NF9$iZ(T<&PkuXk4R-Gu>N?-3oa236%m#5@33A3lRBYLh"
    b"UmXjtZH8Tu+5MxGd8;w`@Y?RLqhn9WIG+ZC8c?q0IC9D9?FvyEr;ZH-0=NC9jJ}W<v3@DeD*GQtx?&4rC$Z!Os#g{5SI&L{?mqJ+"
    b"@6FXXBq*3}HPS)3aw?nmm7ekMiV8Zq&MU-u+6)vHRe6&58DACCdxo`0An(f^MfQ4RJN1m}BngO8j-e*`i@DYhI(;6^;?7mlYgDsz"
    b"%%p{aQ2VdN^om%#R@Wqd3p)vpjy((E7JznD3gT9x_<f8@v@+488TT<Jj-UR>uPkG$a231Pwh_q|GA44=HsAy24aDC1&Z?6rr+R<i"
    b"tZ~rfeB=QI_2mM5<%@Vn!}O<9RV%>Wt-}B(nX977VMCgC*FmeCLhhmbR&RkNxrpw<6`FV*e9atG6A|3!;g@TKGXYE;3?{f&>Vyk;"
    b">cKxSVH&Fk_%&={$hoJJ`(Y0+2}g0X9s8NYxC+_4>Khb?s0Q{+L*^ds(go`OKc(G^R!?kg8W*|wrZ$mnM!)I|eDqi_0lFb&xK>U+"
    b"jgU=*SK2ScO7yC;#H+{yc$f+K$iaq^@vXX%#O+OAY-l>*AQeiBZM<lUYofWI-jfmI#Q9;L41GJt8}T8+-A3#@(u<57ONH67sKKf`"
    b"n^JVgeP2II5q1i8SJS4tD#!yJra;GZFMxn40|#AV%H)(LO@7l2p+}6u!pSOkTOq??hw+?rJ~WJp7eCm6cPiTZQp?L7-zdo79QOlX"
    b"r=2nYK{jr(33W!P8~9-wPog;Q>03x#jvySM9|=vOam?6mxgN<Yp>x$jXWlcKuttZyqI(a`B$p$HbK}>&_t{Eqz>#sZT#;}wwq}lU"
    b"U{+LZ2`uJn`hUTV>LCmq1)LkHB1R+^2WP@TY?#*<<4Ff0o_k89+*Q2}cZU=V8JRZh-TS<T9EQwb_-I!0f)4+$x-u`G?@SFkBKhLJ"
    b"S_9u*lF17SUJ3*n;wZwR11>}>iEa=a+FRyE%P^pYa#|E!1zB3_*nllnEBWwf0p$h43!bPl^8b^d4F^&B{Yfyy>z2?)d%@(WNoz`j"
    b"jTs05XU@H5R-rSB0KP~n2qA#y2Lyz#D!`Dtvrj)|yylAC3@`Eh-)y*JLDpW7fa~A64lQ<lOZOtv=zPM%4o1;l?cK&=XS8Dvh8`v0"
    b"XmXz$s9bFOCLqcVYngc^k;(wV-A$vV!&?M-<`tMJ%T_WqYSeuBZHMbQ&DoVEjI^Cqg2?V}Bpvf~-fqdIIc#s}J+8TJXHFUBc1_dN"
    b"L9k?f8H*};f<2y-i8mvWR_WId1vMka$$^OlA}2BhNq*r2U#NxDZBUjWWP2P*jwMouLSYPZv|lq^6O)hA6=ohmoVAh47paN7LEw&K"
    b"y}Bdla4#%_nPAETzEZ;phn3U+e!xj8%v^Vz+2wA^1%X@@3}{S{VcYA65p%6Bx}^8+n=vHPQY)pyoXv@P<!G#fzBNWwZs$P0Aka*|"
    b"&_3+dy3=mqcxzC{OS9)+tTp40eC){_DPKG<798TGirNPZci`#hCS)xxuei?svi&ocl}4-&Cyjc57O?&wlrC!Uk5&-GjMxdC{Rw(r"
    b"ZV~?tv44ji<QJ1o9SxyH@fjc%R3bZ`S#Vr76QoOyg4AkXO8TYZv_h(B)*zs$NE;mY+KB6+(Xb{3jf!$l9Hj!Gl~GtYo(Jh6tV3r%"
    b"P7+O7EZVZn^Iy@HV6ALOwSK}voPcbSD{0Y>S^_#iTe!{^DXnc5qY%+Da7brSMK?^dK*SL7_0ts{vpw0!{`d|cv<H}-*<@wfjogNo"
    b"ESe)pWUT@@y7AGIkGG%^;Spdz`J(D})b2y0R9Lih(;8m5R3(czXMxCw<tQ7WrT0wckNG>=Sw_xYHZ0rZwgjFj7$K**jdG^)hMpT`"
    b"Ewg^!SPUM9v}d@~Lgz7qkM2gCF8#zR^_pk(Kpk!e`Ru{T>;se;SVV=x%un#q(2({GOy3Yb-Dn3+d-n~GW}Y5%IgK3L<a)JreEXko"
    b"4k!Vt_FZ-{Up{+{TCf8Fw?jM{W%>7V-HNcWLDTp@jiN!>*jVx3U`ARqcp!y9;+sU^cdY>K9&<0C9mi4)ym?7cf{*Qn|I2sZF%Q)N"
    b"X2gmKFHOqcFe5hHc#n5s15=IDlG&-|p9r(2Gh$*i^3w(5QxtF%khXML)OSDb1;Lyq6z&f3=>sR{`#VmQg?~G<Y4j}_*y&Ph8(P%~"
    b"9&VEBZ6wt54pXKk7;gt^o{&h3@ul;5+FjXDM?4_sUtaLx1T%2MtqN6kg7brq08KrO5>8@6b<dA$Mmc#U`586{#GqP~#{}=^{d3nq"
    b"7uvRY(Gq&GOO<a)69Bc^AV2E$=B3PKE!orZ-Dnm`(2@$7$G0ebKpNve`gjufWCq^&alfu`Lk=s%+k$!7%Bz;)%7-ia+z(QLi!`|Z"
    b"M`wA?^*&U^sOpnWV&1EvCV*wf^yWvCR6u&F(=*=84JZg?QkYB28rx<B1`OSogyeD5Jd->P0!XqWTws9r_%XJ`PN765-E(}-AFqZB"
    b"dMZO*-8F^Lds0`6QIV|#TOvy&6g1RUgMZgiD-UpNG{Ng)$uR|<x?=)s;jn)5CRnP5)t17oL9+?LFfDsAY7(N!NChvjr0|*Tw_~9~"
    b"qC5Ifejz5J?9s`b=^-iF58uMCx7}B{L+w&zIrRTsg!5|94|`DeN9xwuDdMu>DFs5)do<ZXPXuT5kMB(#NvYJI9W~15>)j_476@1p"
    b"&cs3stEQ<p8tVGDpthDBJ^n_n`Y8|&n=fXC?P}5Xnt;l$MMtG+jn9VY@8O?+k;cBjYH}k<3I(CfX@)y5YaOWi!i)xzJ6TVEu)p*L"
    b"<8-VJK>DQ?K8>|jAQKFJ^_?b*FoV4sv8_&GtS)Fmqw5`*XQ<W>KZ?~(clxeJA*ZQD`>s!!Rt4<-AUyqVuathP+t|;#n=x}xb2hbv"
    b"@lh}TKT^F)@H?41OMW?`*$BPeK&s={{phvy1SU&v30Q?Vg+k;kF^+>Hn3QDp2dduEqUtnja-e{R6B0nYa<4hU(@=zQL{(uWPrIiS"
    b"JWZ~sbORJ|g~NbQnLr;)$ePwHw6*}iH`0+x+0&k)$YwRO|6%crKRvHiio%d%#lu&Qk9cQ+h=Hhs;?bqX5t|6oZ!CQhIQN5+lJZ+4"
    b"Y@vYlk++pCzV;*0u;edlVr5)XJi{}eU{%fJ4f0!Ra@vori26WqM*CkUprhUlhsd?shSn2=xNN8PT8W(5vY?&04CmYkYB5Vw@r}Uc"
    b"R-`j};MkJHui*uKdG4lTv&4_!B;w0tFv!lYH6<=f)e>0qC2ubP(4Q|whwh8;PvjE$I9^nLFYORwT|fGOpH|*?WP*y1L=(!{cg>Je"
    b"J+c9}irB(6T5}tjk711RRcU)xKPy@&l|OT@ms;G$-z=rpgHg=YzKqAr`hTPNrj^L>LL3fQX3=B=vz&IXQ|FkCtS%-{E{zxr31PB}"
    b"5Z7sc@%uxf{rgz3CGv_ZaYj>|nLba*NS-#9rjV@T+?3+P$H4A|rK?CF)Gq6dMJnc~F_aK3a~OqVF|rX-;|6hq_<4qIu=0?OQUP8L"
    b"mrb#;5IdTB;WrKnKg(kUP~Emk8SZ8A+{f^eo-e16`$Nv(0Rc4aGYh;KvBa(*)mErsDSA1TdHM7l^lM>kV`C}Iv!YNTCb(Wh45-A`"
    b"*6P~v12NblNxlSxncn?+6Id>10-#YzQGoCOd`m-qyOU;yfL;P{Sm0UNY5qV8_dD`VYowWIp<2B<G&w){di-)@e4e@;+@3!bHE*du"
    b"yVDz%4HB8y2D5;OVbRDgszAw2pfrB6Ys4r^r+OKtH4R;7$zj4Bg&O-P+G2<rn8cEeESp|~B~iOzm0IZrQaWv6cNWs#M_7Y3hYqKO"
    b"fimQt@GYflAjWq<UyGn7V+u{fFfEN*XvG7~rmFF|nPjco9sRTNf$mqSWdH}HA0>7crv)uSDlLgyf_~->Z5n>M2~VBl`agAj)x0<2"
    b"h!<r1m8~izoX5ttmtzC8;I=L^N_XPlyun?Qg7Jnc(&V~H+d?<R%ik#N!YbOWIZI2kNQUB6mDeYX>WEo>rX;wh*UQizCBA~Ll9O4e"
    b"<lHbmUJ#i<=Bo%IDcTY=gzSd{&YY|X$v5#Ip@DIB6LTd{Dtq0CB+bmTg_Pk+V&^?E#6xRKVquJq3}A4Iuy>jUk)7Dim#Qw+KN0!>"
    b"B**|U9Q9W|ECi5zS>(u?XFZY;TnwWcdO_$;aU-2(wIGL2ba8Vp3}eRhh#`2gf#ZuCAJ)&7_ogJDJA)o_-a{!yOl;<OIu}1jFxt<Z"
    b"zJJVK*1uGn+ljP^WFZ7%>e~KqScpRN_aX_aB(h9PFUY+H22hw_Cm8J`_3=!eLa_mbdu^y#0y~yahqT_km)Y4<L-(3XE6HR&LYY>C"
    b"hr>o${DfjtbWb#7&~#5Mc8CBvTyg%;*iWgxlshP{z+sDcj+`~s`|XeTt_nUC&=H*9$6#9FMi7Sns#<*JE6}m^{#BheEgQxE6XXCe"
    b"`+N&2uUMm^7~H?VRqO4=y44s&uQk}k*a1B22xugdcj)CJW}NF+dw`w*OZGH%pVTduoOMm*G0+7Wy#YNmCBS2MZ|}2C?L$W%AxwA$"
    b"QGG?W!3-{C35~_G3<d~qzzW&h!NW~1;d~<QC`DJ|%hy=YCmY>+<Zt>uRo|n5coLUWZ*CHa!X##b{qvp!HU)w3y_p5_4ai7qj2iC{"
    b"Md}7ee5BQHgbB%6215MYBTLnjoMaIboH;%%C!Il|Vt-FvM$=pR`?EXt1j;TFPwwFkCa=Z&^#tv@gb0pEOrg=n-ne5V_DOKMQriy+"
    b"dEUJ9wTS{9{$-I#75%+BOffn*4M9N8lk^>><?8Ia@%VIg0Mt|<Eq-Il+gQda0vCf^NfsVIC2j8S$Gzz=5M@XQ50uiqr66Ez6<gT("
    b"P8a4Oo9uka+6a6d)H*<@=?37nzUCKNOw2Mpm_#2xXf2Xpt`3cdIwPfL4pOp>wWNN4sB9+)bH@HEVjIvLeg3>Li1+@m;|v*OyWAc^"
    b"7<s`pgV1cBUEXZ&UyoL@P7#sBUbN#@@BQ2ZA7@Glj^JUShCCs_b5~H55myfeJm(0&RcDGAn*$?CK|vh%MO*s*QV7`(7}FY{uE|^S"
    b"lb@zOMF$_Ey?ImY=e6=h`fo1b;}Rjw|LIk_E=S+)NAE$#P1S>UR%$H0rzO07EXgb~Ih3-JGGc?iLd0R2=8=BNRaMGCU1jM3v3Zlw"
    b"Fxj<Bxq%FqQ@Vj*)D#ck?D5~N2IVn2*t183Cg_fbBr0trsJ>ST(g#`6?2jy4ZL^qkD;zkSW0EkA_+G+NY^e0z+q4vs-N5y8-=@lw"
    b"GABhZWPOph_>y}G%L@Y+>PyIutY(JB4zEM~q}c@<^(Va|{22v-qGW>qRY}l&(JF2a+v85H1k8IFRy(Xh8SKWKfPkBu&ofX4lp6@z"
    b"KDV<~9g<Uw;S=O^-tMgw%#YF=+<Ews>yV&bsH7}OW;TOZHk1(@pFWg(VegHLx!<*4NeYChvItUd2ix(%Rvz}{Mtsj<hvE3{W)gBd"
    b"`rGikW8=8z^K24eXT>e<2dmuLMntj8Lyin7<*H3?-m*z&lMQ9h{F4#FHTp-<v_XvS3j~BodqkFU)aIxGUtDfE<$E?)ERuRr0?Mx@"
    b"zfYuN-e>}&bY!1?zuO}yTMEZ%Hw0h4jK=tiNkJ;an9@K<@_-JQGSq3S=|2l#?bGMd53Jg6wOrA7IQnqAXIt9dNBZ)DJz=j3&c^XE"
    b"JT_ji)V&*3@|eLc!6yu-zNg361ThIdg(V12vIvK2M4rlVBU6GY|3|(8T$E(a4w&2GZ(F3=rLsf&;q;#NmTab(tt|#VKch9#oyVUR"
    b"HPS9FYR&&+>(BS>UIbo76Ks31hBO)s+B9%&W2OBUcd%x!uMO$_-PCGA$e1wunpC(#Q1da%oVoir6fkcB(?EK1a#=e%c?1obqHBv0"
    b"b+KhJMpSVt=kbas3ISNh1S%N)03kLxkiqafaze@+%x2N2oZ$ZapS4&G*+yfDOetgBRA|x41)}F&pNF-;Q7PaJSctwRk<^W>N)1@I"
    b"y%@1*o&{IOw30!h0IT2OeFvbsMHRb^c;I{^Q(pOKW4cEc!!m<Q>xUw!tkb_BmB7JJw&lO&ENIj{6R^PFFN#lvz$aS-Guq!!Yd_L6"
    b"$VMp;oN*E_Ik%KUI<9)b%V)cq5F>kY3NHR7@WvK#Y3;|g$Q$49ISP!UJKp(ikb-5y1mmA5`v#mwT(i)REi|8O@asA=(s?^^M9xaz"
    b"uuMKQyIk|ClJwyr+%Ppq7WfmlzkrZA8&eCoEIt{TK){!J4{Yo&A(c`^w;KRhxynduH{~`2*O_d-ls1CG<)%VohwKyWV2w^4Q-_!h"
    b">bwbBgYC*)Cdh)3L6>iA+<4FT-a9!>U5rLLaD{5W$j(TOPQ|7DGSla}yDJ(j8pH~KAi(ON$bx43?NJJex7B}Svbop6i<9}guQ|Tn"
    b"ltp%`5{X#i)cr?1$m>|?R|7M3^%PFa6oL{k5tMkgqp)SWn$^O56hTVDAHmgHh!Bn>a9;46SzpDL+mb=~kdT^NY|Kxqs*eW&@$oe^"
    b"O#)o`&Oz88HS(h#EA|2J;qiCx3LjA9@`OOTsuhYd2L9&I#WnSx)U9f=-9v#~YR7m$Me-*F`+W@=Ux3}pAn<KCF2nRPM~yHfOV&3b"
    b"5UpufDBpO0J%TL;ePuV_Ck00p(PO%v+I}+z(kkUWc{iqesl6!<g^y!b_%CRg1<c43x+mr77FGWAg(Hme^Y@f7XVEYRHWpYeO0x?>"
    b"$aWA{uVyBQ9gEuJ07S)<^P9}={eX^5QvGjd9!U@nn#TO5|98xHi^0w5Uu2bn;M6DeIR!N&s;k7$^Pk1pL;?n2X>TBNNzavm-KvDT"
    b"{~4?5gX%dTmQs&dI0XrhKP1Y(SL+-~>>t)8J>b2C7dK<UBRCJRo<@xZO?7i%Z>3I>Ed(Fg;@>5r+ZKt%Hpe-1em4&pwB+X^7y!rH"
    b"%`>Mn<OAu=K=f=Ri`Qb_glQ}4irA13V<^Iyda6qoW;ooOx2%mT)M*2$bVQ28zH9Pgai5wvMCjM981#%_8UE<pomMn@z9N*6Ufrfe"
    b"mJ%RN6Ya?{V)YII5+*Tpq>j$Pja<AR&~x>fvNHS{sPRxu`LyRUK?hL8dp&f`vP&P$>vxbz(H2pFEnIIDj>l2-xxiP7j`51t6LC^O"
    b"D<6y14hY2VRkRT~JkM5G4!`>}{HQ`Z+nC<RB3V7*#&!U5sE#GW+rMxcsr+uSdhx<$t?!@T#X3nqr~;Yr+L=8*YEv*mjn@%IVQ<Nq"
    b"FF;-SzxJy{4oX?N^Kq;v(I;(mY%ZUa%`<q4Ls2Go?Y9g*w0R^6(lg&rF^eqRT(7EJa2C9EQ;MIXpFHNxs6w{ebJxm1HxTO7F<M1R"
    b"(-;@V8r+!wZRk!^_{~%^%aq6e;9sObUi!t0*g4cD!O1)F-@Uc7Vk;eZ6(@^PTYK=^im5kOb~yc$nB76J?wp-yD3W0UR#IEG0BZS="
    b"Q|`fW`&-t$)5k<i=|<C%_nk%&iShwdo^qz)G-xE&4%4q1`Q$73bLTy5BsYa~7lvLSFx=M*bof+<I%jb$cTub?CpHfp31H8k2dd9("
    b"Ym*`<`)gLuMYXv!tJ*%MwFcv)K0f#QJCri#HpJq{Jf9@%T^u{*AhyHr6>q%~2ue`*Jij392qU>B8L4W9JkC{2=#d_4a8^P>Z2|Jn"
    b"#`7($CIjbKn%*#}V4`6L!e{IWlI8Lw3I0CSu^V)Ti<{DKMqf7KvQq<Kvu&~+VGHk(bKJl`{(of(Mjzz<RkFN6Vy$x~=UQ5^Ih!5&"
    b"Kj#Jt6)AL0EOafZ-i3`$my7y@_;dbe*DiJP-CC53z_2o4(V9jF?$;42lx!XSa2UEo`m_!q;U%L@Lj595_FM%=4ZW0{tk;$P?UjK&"
    b"Bn6v4h|Ga;<8G-b0~V+0Mc3JP1Q?|0seE75Dha#gCYf=t-;t1G+hQ7L+2_@&gC!?uyB;7<nfN0y!s0`=!x!ttjtr=H*x+p`lZ}2b"
    b"w0f)&dZpX<fA{a4gR1BW0C`G-cRc&=6W%bcgcrXPvBo5Wbsb#}kJKzAZ4OaYeXiM(f9IJh3;i9x?3qB1n0^aqRi;GD84(TaE<kG3"
    b"Pdm7rGv03UZ-39f|GlE&MdL%E!$g|M8dWA*6fqrmIF*p~*AIRU%$5WR8?;|gNW9^~4@sC=Op`M(7_a~?fiy}6d>P|P&Jp6xTpC70"
    b"M%VYYM6W5!!&Z-E_Ip9hE4{2i0G@%f=Vzj&QWaOSfj{gP7c0IluE9pTcvNvo!ZD;~Y7ehGtAZOb!%8?h$!4a<d9tVCQ=byJ9LkqO"
    b"dj4?s(unr(`a-E4MEd<?y{#D2{1Zbmc*`c%LfSoH{bfm(QM)l1^l=~Asi@6TqH+5z737I6akkExxJpi94!)N9E(eA#CInwKaF{JQ"
    b"U$xD=cRxEUv$D}yN2up3f1s}p{m;KL^e+RPQe(RiIkKn6R<O<W^u=NZIA!}Bprfr|Fo2A1NU>=8!V75F8S*9IZsqyENHcRvK%xV&"
    b"%y+0@yM1TbL=(pX{li#6k|BpbzwDMz-){T}9EOlEqd>8MKtB2>b1Xl?>F_2cVb?6f@?WuOX4o!z@?8p%I{<YWY#AdIqo5?KK5R*|"
    b"uofaGB*go?^yUNkrDjO4vTw++5<dsrT3GU5rIMH`56$5F><b8x`u+CBXGfcTa7W39kpDhcj)z3+=6uaH*`>s@y2S6oo@MgD?Vt<i"
    b"B`d3nDBk)(CPKF*y6TxENVft$_Gcw$9E|>e8V=(4f_6i!WPIXbR{jCS4_BJeCBg}T0{*H8A$3&f^dlmcGqYS53o@g{$R*gA3_^u@"
    b"I%GA3%RbKU0itbFkA7x`mI)ga^(wiH{Ym-O93;hfb2yuEUYAKAar0gX?}mslk#yR>;YKJ7V5F~8+Z=uLkghJLwsS~Z_SP+RyW&HS"
    b"*I0-Sl9fB`&0^oq=4N$+H+fS8kZtpmPQM8mYXV$E9+Z>HYrmc4>WWN0|874db6umYAf(sgml<@1xP!ls*3hTZvRbCnoeN&UT7jwD"
    b"H#{sMixeuSBS4JE!+~AG)S~Y9DhkAU*yddAEO>S1rPfAVF9___<1Sdp0{DMS=vR#$=oyOK=A{+mTdWeU3~cKgBL2O=&@~e9$Fv-Q"
    b"M$In6%V~v5G08&rvLEWZ$QPF_vU!@oXw-7);f?4Fbo#gH-n6*#c;EoMnhPsWyJBtZV8*ids)&K0;3FD<LO`W&xBI%nXhN^?Iu~n@"
    b"u>tUBA^+l61B}$BIF}6XBu=ps3PBy6Yu~$i%2XB+b~;wCA&M`=RiZIutd(OHzS+{gw{8>wdcCWZH|p_d2xLdV49+WeqMN+D-+p8I"
    b"J(P;@d-l@p4p37iBS)5fJzvhp!hSrdcBmLQ2vzwUu->0~^ha9^$oxE`09A9^dRTLj3L#9W;YmU3!`MHf>j&Dd>z>B%YhgkPb1EJO"
    b"Ag1LH3mr_9v$)t-dY$N3ABDwLVpMcA(P-3L^$4zT;PAbIH{G7nXJQ!Hd*>NKbdJEbTfiISuNQp{=9>C2ypN8~uytx1KpLo}(b;@q"
    b"?mkn25gXB=TYN$<N;ig0v)4QX60fZj!X)V}IuP7dJTD`R%D0e!XL8QSwjZ;QpH0Tuqqw}1Exurr0ZGn&c_{G3?rG>kmVB2+FWmA3"
    b"MWi!C9J>a-p+ml6Di-}WA!65Nx=}?oL-2?rRiu@%Jlj~%U<i3k7#V4En#IiC1kcc0V9ZViTj}%Sev((w#MzG<gXwRITtZCAX@D^l"
    b"60wa<wHY$)3f=K1yIRJ5okZ^i3dTgi^6XX@c5uMNH9=q}f;X(1FF%fg3JSx;LVfXEN^&y&#2tl)@{JFycoV_&SD9<)$S=#9*)A>%"
    b"cB0F3v^*WE26{d!hcXe5ghcHDoQb=u;QHSzh);$E{zdI}qlA1EpCkB~27yl0yk^eke-m<X`^w<n*@1rcfqmu)TitDSiA>Qi@sr&E"
    b"40mO(vs>vfsDpXcv`=f9KqaI}$f`JiKiZs#HW!`hQ}2`s<L2?7K$ycC2ti5{D^Vi83Aq%p@ZzqiSo{Fw$~b~%s>c6_SDg&nxQ=&$"
    b"rDh8X<?+dszhnsV*6Yh>eylo?WUvv2gO`~Q<;_-;J^1v!DIc3a{A!={TUCjA@hRVI81j)3_ZaBnRmWq-QafS8ppC4ZRkBKkePT<I"
    b";|D42;~_HPq9U@wX&i_&jEAax_!ng7tf@YwVSI&PS#*wmfkhL73Al;VTc)Iml`cpRS>C7)c*t0Jw0eFaSTGgRQ}&(_&Vpz?SO|U?"
    b"f>AMzSNe<A;@@c-NjKfmp+v_^9Ya`f3k2-mDp@somm^nEP>gr%k?=X@<}FqrVC*x1ke6Xg)!Rm|57?*tpL7!?wG1SPoED!GW(s@o"
    b"B`OV0k#Iq{BsOw;oMy)wFb3;D!<4!v%Tlt^=tFHwumDh}c!TrcPt4O!XD*gb*ZS8Bu_$LYZ{%VGSZ;*<;A3E08Nd9ORnqEnf2Rik"
    b"lKVErNE0X0p?e^|vGo`fL+q0%L)N^$VcJ1CJz^x{0AZtoT)dgwwnq~iRWVichseKYpdB58UF`vl1v7Nd$>_UzNX!ewt3?IDz|)yj"
    b"LjVQ&@|0y-sAsPz&_|9}3t4j|JfV=x@9=WCc7K1#O{m;TB^9}W-X+X3WkMv?trs2U_TWAxMt_kUC5B;&QT7!k?U!eH|Ji0I*C~3D"
    b"xd3dnFQIQYjrgzI-5#eWu1$yg^a~zyt6<bZFs#J*!tgo}<1h%+)1mtb;NYWSp7&tD|D)Ev5%Kp*C}>?vL@@21f9UutmT`X*RJB$W"
    b"i56R=trbK5)}f(<lgxw47Tf~sUQ$#C%hfK{^~)k9<q$ta<86~*y`bj8(HgLGAZZUcf-!ABTpr?=_I<B#t0Z)cwqL6INybW59TD?m"
    b"%~6jIw1}ZFp=ot|<XBHZU6K4ptrtsjO)Q~+Qiu%o$A~Yd!uD}uK|ImX!DK#yMIFRryDWpTZxXeDEH<PO%C<+f$YId@GID?<@hP8F"
    b"5%{Sh@(V&7jIO(5%diFMZwOweBd#GDsq0~$kHeiQMPU4KCrPXsKN2(5t0wpY8DX%AC=(~P&OFPCAsh#8!iVQ2isFq_ADQeLh85NL"
    b"w6gtiRWFdWCGNaZ!TEsKh=)S0Wk+QsAgSz;P_Je!8)b#5U5_46iuCudx?I^T0z##ayULt8DUWjixM_&-X@msO9L~gc15R6UOe0NQ"
    b"VAJp}`W`+b$dN?RyNk3eLYcKsJqKlU6ybYhlS;|S#j$<ZBXftGBI?k@ZzPP}$?T=BCsxDm5671e(?Cq*XneeT|GK$}E)4&Iq({aE"
    b"k!cFEq11{>lAbQ7Q2>)-R=5IYYSacezn{8@M3bHY^FNq!F?R~jLiy@MA@Da?WHa~Zw@s&#)fr9%T?n#MCPi^oOeyri4=<xTrzrzN"
    b"`{qks^7Ir`7DQij;GW`k(RN4Y2g5>K!225w8WmTU&?{qW<^D6cXsEbtL>^|LSnQmN1k0~h2AL8OLli-OaQ8Gb*@xiMc|Rk@#qn0%"
    b"{g~?<f7nII&D=t{+0Dv-uo=zvMsI7%nUihl-tnKup(o9Ng4p61zMpo-GC0u=&zm;S@cKt5KS-5R-%M2Tn0>k}rI(Xy4VVr;t5Xa`"
    b"1qPa;!Ooo%`00q1v04-;m#f;N;V`8AJ?5c-GCgBWM7Y)egwxf0z9F(=2HK6(63svQ>M6d#uQK5uUhho#$H_<q${(>V>gegNWX+;&"
    b"4P?y&lXi-_wqdWJo6l=fZEc&Et+ZoH)fdBBZ5Z%LB5(Y6N%=lD={o<Z`><!hBWO;>W@@WHt)25<u@9Ok{(ozk95l50jaNKYCGr68"
    b"pA_feQRp3-7tbu&*ViP6r}+2_VZJN*&&}IPfwDNGNf?S|!k^STFc#!sl0rP6xn7#!+oM~b%PGFzlR1+Q(~i}8Yh^3Jd&#)kzOg)^"
    b"SnlasYnlxur|Gx1rqr}>&`Y(xbUHfxRc^0qB1=(J>F>|{R{kRtRipeMbU@3oXEUeT<z>l#Mkk}`F_VZxhD0i2*d2sA?9(9XGEAVz"
    b"#kzZY9G!sC&4pOVP5R-)(w$I30*MQ0d-2qrX;^O)r?-KW*mNQX2_cP&91QTX{HA7C=#$XR-;4OuD*2kZJ_t#6pB+`-C2pmJ1=EO)"
    b"1`B)?K5gNPagGQ@=F^5Axili3{8%b_;-a7s>~AF{atKDvpoj0W)paihI7~@Y*Tu$dBKRHbUtFBX+3_v*M$Io(95fSAsKYPI0PS9L"
    b"xqo<)vh`$10@JAqI-snO{CSo5^~ai#Gh#4|(eoR^9+|M=VUtt(vEdB$=VuwfX7jeccl*q!RD^C7P@r`^0Wu8QoWi~7GsZ`WE--Lq"
    b"&~K?@))2=c&0kxBRagsK^qk^T*WafbNJB}wD9=r;cGf&x@nI*kEIPPtC?UiROK*!<S{~(HcjU`8Dt;}=-1ipwjv;F=hg<=77IP{q"
    b"D2RL3DC3$HnJ*+?AgY1E`Y=E4)5)XcFL`fndLjR$5J#=us&*$f`;$9R-B0>9pyDOs4H=UVX5Av*%WoZg-$?^((*+ch@7y$+t7@2g"
    b"5{~Kfj9_woNC_`aUx3lYH*g68uyX>e5u>|X!3a<Ii-T?}6Hf47&wbD5pP~CZpv|*JYy*_^G0k_x>QTD6=S#hy-iacyS*8)*H^bFd"
    b"m7MsJ<R}MGd$<aU3;W_DyjceHj@Q%3>-*%h0~Rxz$fe`7tVAE7BSZ+0nDQ}k$f3e47i)s!{Y|bXF|PN5>zBEw4^p3-n#L_weZB+6"
    b"69iB<_U-KKS&6NSl&jh*wiKfiFHqyNZDPA@B*#C(Cl0tZyAmP4s%+7oi=ICt=&G%pT9g&h)vD>aR!H|R8CazPSQ@l!ImF(N=0I8K"
    b"W<xy{`Z{h8?jss|>FJ|bJPNljQbWCmd$0$4GGRmq7-7RSOk{lVB5Ko~9VvadoL`yB;qW@<sUNJdy`VQ1!Ya!l)l@w0+npfL){z11"
    b"W?R4{3f$hw2v#YFHEzroMR@0q#)Ax{v9y1_rHuB9yQ*pGt$ry!Ouh%BUAGmxq`uY!u!n|zT-N&M2y(`*bJZBgk|q!Z(eLY$*f{O="
    b")_@=)HtwZHtkK(XzPj%IFMxw*7VCD(_BS~W`EJ%Z<{x^6C+0K4oOaMvOGtm7#x<)>Ax(MsW1LZ(`LEyf|M?5}L1B7;nQ!=GyAOFw"
    b"@VTsh^}+T@oJ?Kpw@iWL!~;s@vBEW87E>K&Xs3=Rz<z^Y49I?DXhbO<_7-UfCS5-YvA>t6kgGKIET%+m3%ALD)=DrvANs?WeYznM"
    b"F|igaqO49DQ|lSCV3;-tk;=;e%G*hYudwKb8Ss!2#9t@D_l@;4i<06FSu&sE)DCGmN(NiqLvm0eIJHYCR@74gS6{v*R52gLv)+PG"
    b"&C~awV90rOA6HYi^|(W;*%o6i*6oT2SNLh?b?Y?Z4O7q2n7jZm%j|)Kqnd*6rHqdVoq*I;BozA^Wbz$r1t$kemJi05mK@$G<MWxq"
    b"xRctp-+6i2z!*uoe0W~8cT;=S{UmdUfuDtbYB)XnoY_2pP`!{qBT!i$u3|ddj)Yuo?zWbc6%3skD}9>?U*Eqiv9k1B{NXf<h|X$d"
    b"DKPkD#n;(nt@0V=C998*%y32oAg&w<4=L$)ol@C*OU^{Cse4zDt|n|5;?*=U8Cn~nBF>DyF*+iXmE@JQPB(8>&Ze^?^+D5^h#DWI"
    b"Ix%vUF)&1f-;zUp2XWd_#l-!a#(hj2B_RT3^<de59mFHb4&wA>4tcq`3rjVPqPyMx9=NsvU2ONf!Ht@{(;^6*P5dsm4OP8CMgdmy"
    b"SHH0Np-U_WYco5gIK&a(4PoJaZqDfRkd1d_a~CBddR!Nr1T`sxj_&C3FU9-&cudiPLSS<Jk~~g^1c^QjD|wnV_a)fKq;Z&d=wleD"
    b"5<vj2V*{|8G_r-e%4rOPnyESjgMz%yGW>PeFHPb+&qA<x!+_2)^^I-ffdcz3M3TlAdZ6qhZ+_SU!)bXeaSSv2QWQgPddh4I!psIR"
    b"lGSxHH>-V<gwXM;T6tbn@5B2C^>Ad<i$M@bB}C=xl+2dQ!hWQhHPC^W>5c+?;|5MjK^aG~!ym_|;l|K}IF<{g7livl8;gtYCRFWu"
    b"13v%Fam)bpp6w-|5-*=$>sJd3;!_JH2LjIA4s5q8Boz2tdyi<ysj(mznm57(EI!=@q_W?&>(mXAV&e8gRZVD#<kA4&N$KpUBjcF~"
    b"cp=FX%zdMkALfIPzMVW~&$jA|Eoa5H0&%VXYa|*D^4>dJcPSCA%(HPDaK^ifP`@16XR^NKRK(J%2=jR$EuE{JAE7pR9X8HX%KKb`"
    b"T2@w|U~a68ULIyWo%CML0%*s8AvjP^<D$j5?UwbCxI1eVWR7h0Z||7gJU6d39p4kH%Qno}WILr2^hi(7W&j&9HKSUcPS6lzk0JGN"
    b"nD&ULzN}F$h3rVvW*zg6Q}T9LK&6BK*_L?}IA1uAC|POMq#esW0Mog5D`lZuI-Hw#MG^w@{!_R9eTlLPF{;@LOMSY?D?(H>-zXVD"
    b"euL_li&#=)%jf55UfmtBLieITNOJXcL$*<f-*VnX>*afn8=lvm6|m8h)Rlt84(I+hNJo5jS*dhzkqjTYgYK=bt*ZthZTch03kP@d"
    b"!~Uvokk9&lFa{2iGAmkEsKo=#%f}|#^7zOJ$C-WyzOy9z&u}nU>-!0boHucvv?_6qCLZv+@O62<09lR+C5ggK1{McEL%9(gwqeaN"
    b"Ht$j2&Zlp!LpspxG{BWjNqo|yG>)VJg}J!~RJor5&S{qv9CXXjq-LXej+*9=#mpVc!=Zt?LnQI5ftZ2sWA^^3)%*Yf>$tsJduE-9"
    b"|1<Z_7@lo_yp)BHl#FKFAO<I0#PBm*Zo6rn-#*bxz07}p!86lfw)9?zy31M^;mi+FHmURw%2Q8r*eDUaJ5`{|XuHX9#a{)1RziFK"
    b"=Q-q}!PN5D%htj-P`+Y^D@{0<Hv8PO<yaEgYNpN86uoJ0VwqvLm1v0xGr@teRc3_mh(MpCA>Gci-b|{v_hpLtxucPC9zAXWVOEjH"
    b"`|ce{VT^(F-;LiKiKF~UncQb$fYDH3F5@n}JWhYw)~C4pVy_B9FwSkd(s*>%fM`Rwj*<cIxq!UD$tQ3Un;8?#Qcxe0MBiRm>Lk*P"
    b"$BukEf&;#L9cI?KXbY~SI{UWLFrBa)Lju)M1T8V77K4WBEg(k`*J7LKH|p_bnl8cD%1B*qXsN64lwx}v#9C+<WCcvoNXa=SeDHgi"
    b"xc;a9T0n6SN2H#MU&oEcEuHmNc>Bu8_F!Qzc}VxIO-}Iz3y7f<w+L|`_%TfyJ#>gBx@GFwi9l`ev+@FRc3HF=;gC6b;ZoZ)k8hfB"
    b"gChvmcOtpwl0(5xX6T8s*<1HbX}OClXt4KnXP4gSrK{9!q=|V3{`Jd=R`SPnA8AX&YywOPn~Gkk@86J5Qh5RHo1;UhJ8OG<-w@$m"
    b"vu2K{ZQ^-W`-7hSE0Df5=R$JJgpvmi*xt!h$eg;q#pO~E%zjC(k`wj}p?m!0ik~%>p^p~*IG=KiLj(Uw#)=JKyDD;vS<`kHF@QNn"
    b"Bq~xXzoqQ4|JC!TrzD}2R<*RKlu0b*V4}=pz5{NFF|HV^KZILbGhddJH0^gF^>s^>mmr`?cw6d1>%b#h?~hQZ4KL|xfw)8|2#Eo6"
    b"HW`Z#A<YbTSW=4C2u1qs)mwZ`d%d!Yx@*pvh^qKi7j=p6Dq0}6c*@}XVBjx_Jygsn@L;>8`*+`W^ae?@a?~&f_;j6{hX4O5cn8c-"
    b"quf(m!LAivb#Uv9um#UtPy#J6-p?`RzItJ9JLkGM7AUYM;G(;(idB@HTr?9(gg%1@#;rH!r)a^Cb~>!oMSD-c%uBlEmVpRO2E8pE"
    b"Y^=m(H!^VW&}a&~rL|!%doG-XQCS8lGNbk=NBkz4%Sv;}-J16v4;C&$JME}{P8unEcNbX;FVe9FK`SL#N8T3%pP4Zd)1Ph_wv$c0"
    b"`VXf>-z>!HuJSn*`{!bn&a!4{s;sbRGOA{p7luit0;mfI=-U7O7(m8?U1{|$r$MduhPL!Va}TUN|6<}d%x}qJJkH&Eez%+!S~l2D"
    b"%Hu$0Aspze98rUe0eN4)6msQ)B%k8O?S+&-nn}=*JompSBz8JJ$)TgN5`Q6BY2E9P=owX&?wEjK7pKtzO#A!<tMgM`S}Ip#Y^`KT"
    b"YhHg1>$q!F8uJzE&{+yX2ZWPLto9p2O>#CU)-9Y#!M_3C2?=*bhwWNxh(<lkDH(*A>ddxMt~d3_L-8-@UXIv+j-KnaOs5j6Ev4MX"
    b"14<`ElThJXO`&GXYShX&T5@bkx=^fiK6eH{@qq|d3yo?lQh@nTucSp6!NCSuLxL{`JOE9y<0CX*1Txzz5?cU>SzK^3Sv?}>EdS?O"
    b"Y938K0Q(eUG!K|T2+aT3QU<~gtlpCW*=6y#gmxFQNBFRjMt3~J7eO(1YiogE{podHrjoeEJ4Xc%YeOO=@8D{`<Bw;4gozR(tBn#g"
    b")KLm7x->!lys+_|n7$W>5^ysF@%0j^2$Bo#`8DrnoVx-E#hOl`<=$c8*MOitEkYCIHDA+pH%`FL{_=fb_aed5e{t+czWazB_WF3R"
    b"UP6EvjRyfguOc^>GY^A6n+-4#0bvA^M2@Y6KVDOt*%9{MqPbA`PM5`<z&!B|Z>s4S%m_ohfbt1JIzxuXmR_C}K}BZOp`b}X6>yZa"
    b"x4T0zj2&dVOWahbQa|L%mvC#RSq6V1B8|>BiUW&UyQ*Ii5&7aW`_=YMQIIq$bJt=#uO*>SS*T`p_YFgiKEMg_7j_MvJGBQ2KwOSM"
    b"HOV8s8Y~!hQ&D>s@s$v5yT)bl%MV+`PT7iU$5i_hf)jmgK8_1NzobTpMJM5p4V;HOM$e#%+4~a(;faJU!TF{Cca2#lj-EtP&MPUf"
    b"aq^yF$CCVLlNpmSQkZpEB8Q}Rz>>32>igK;irSF4?TF0-A=E;KvDo1CfZsG`vbWOBpn0AqodSpV-w=u~*PoQAV@zTxAH>*cWw!jJ"
    b"`6Vku?7^|;<I*+(cgmCZkju^Fu7|e7criL?@-Amz{)3$Mus&TYz*7ZipMbL6*^&5Dkm_fuN>Sd-({hhAo-i6i#m>ZH6n-EX{;xd+"
    b"2WS6OF6teL(6oG*k?y9!rX%`y5%pI(_FB3_D?3X7e^%s<2@X7kTg03ATQZx8ImVEa&ckZ1LPG4Xd^f)H)1MI&Chn=kg;aFlH@yja"
    b"OoXDI=S@{AbY4wq_llbmzRjSW4LAVrHN_6rtxySrPB1;cCJ<Xz@EWj5@FVkKn+TOA)QLp<m~xwdCGQrRepq(0v5ytzp7}iPOj6pQ"
    b"saa`M)NMhU=uz2MqA=3mQu!!{+RBCoUPiI`7zXlWiBa5bUZKfwMyJwvGHYjtPjWoM98Ml=Uq7N>GW0#OHF?4kr7<}XrrtEY;9XoY"
    b"Ux3A8m9nKvAseT14Je%}a2RHZtq4x@sb@1RhI9_m0x+sk1t7|tNpwoUuBTbG&kYkAC8KO&C@~Y74FvoVYJyP<yze}Z*=_Vzy%)^$"
    b"ze4LmN2`xgH!QfDL2h(?cyBGk{B)wI!dB|0z+`B%$?sO*)??!w)a#ve2Xp$I*3rT#L0o>5n+@OY6}9ies72AeuLmml9el%iRDRn8"
    b"VPRv`Y*%@NBz&H(&V*uSmr3_hs3a|GZLtevULckb<#&qyLBh?~qaiV;kD3}oJt~4gRt+Pe$1!r<j6m0(*(`tF$9agq_L|D&IBrKs"
    b"mS=i#9{FC8cqd#uITC2(ziii}+)PnCrhSOs(#g`PWj0-Cf>IrrDbaV1Q4kdo`u=RAy8eR$dti9Z&9aIbVj~9gx*zrmg{I(|m8{Ti"
    b"79jOeg=))bx(kTx23<T0GJ_4DR?|5%S>*@HROe}bTN*353kqPNw^c*Ey$?eTZcVJa&@Y~4;6kTU9#cSy#`|XkxA0-->Dk!!?uRj?"
    b"mh$J<9F$a&fEzWDZO7zLL=!3c0Kfjvk0ZmskNPn<Pz_ad{Qj?u`y`%<aa_fbAcL^n3}AI*+N@ty&uPv+Q8>626TMlM4^jcU#K_!>"
    b"t*d;R9kSuqhy2$+vX@BYakQN8%n%-F31w3AI;!jLN!b`vjh>|qgXf~ODF+CAKNkak?8PIgdijbPuIEsTYJJ+K2`GRe$UBGH;r+_?"
    b"uXuQC^vbm2H5agt#wdy~W+g_;kt!};m=g1}U(1j=m0)pGkki&_Jcikn&eSTazBPH`9N*6sCMAU$sm>U|l!C|}EpC7A_clR+e04#J"
    b"qVqleiMi$PWeVdGOLyZmB~sBV`~Rxp?U|MYE`VEab?^4ioi8u497Wnf<%B;dF;EAb8n*h{CV>H|-3NLkc|}*YA68Ve^$<1`2GEz~"
    b"^^xeyZ{eeStY6(wQoT}!Vj$O&je|%DP(g#$y&JHLZ(eR}Dpet*u?6qivLnf9g`bseZoS__aT$6@eNJ3*T17gM`Enq($VKtlhmGec"
    b"An7FW>ukaArWU_CP4<85YUKDXgH^NXQ>5xgd5QFxKsN^3@t0K_NEJK~gTV+)hjRj>u0NKRg=>p8qOCB0^_Si3=xw;N4|<ra{3JJ;"
    b"NH+6pSMS<Bt;wRzpm@yWKrs^>s;wh(cKra4NExC<t?x7Ce&qOb`9}~&&Oi?!pT9}pm(35DZ;gqnG#6sPC6*CXS-VP5JoOpums(Gp"
    b"_}iMD=0_~?dj(FD<^3@CtvcABJ~NRst7Om5eoG*g?|btBF<EGLRRDrxnyk;SCVIT<%w7+Q2!Y}WiEmRy{PEO~946*p^oL@a0ADC7"
    b"7TYI;MuDEsN-$MCJORlAR9&a*bn8tJe@uwZpG^U?&I)Trxm%}TY|Tt)!*&o{|Kc1;;XJKS4r!KC&Hg_g??7irK{4hI3VnJwYnylR"
    b"Zkiym`%>+IO+Go}WilmbnimSyP;9LN=tgW}^A7;aoGoFUUg|gSoZE1-G{!Z~i1ao4K&Vjq%YO9e>nbe&<{Dv&DS%m!w=_V~+LQ2o"
    b"aHAx!8OiR<DEGV6^|`Z@I0r!P9De=JmV^Uw%HUiYE;W5{h@)=|o%K&odivjE@=G<grw@JQIC$M}7^YSvhsy1m4uN~0#PgP-T&Egz"
    b"Mir;A|1YKSPI!+WpT8tI*IVifxnkH@Fqvzs+;*Lsc=RaQAN%)L`Ym)ets{oE78yeC&57ZO+J&YfS>j#x{VH?rA*s5LBREp)@TbN|"
    b"hAV147Zc7Sncq?zk*hb<^V2~gQy`hpKwd4}p!?w=b<zXyvWEK%<R!m?TAMjJ;e{qTpeh?i7VKLfcdt3PiKT?EvJ8t=LST%RC|#ZX"
    b"r2D9iz6d5a(2t%|pD=ON(~ZscwFJKEJ%GFhdhxspVaGjiK7Z8~^N4Npy=}6!T|A^+9#0G6kLy}`xXf(KA#$U#@5{9EeE{?ex>hiB"
    b"_+dNtYlwO1u}e`Jo!%D5Cq8R-Z(ey)BAsAii0f9j9>3^eIRK{V|7#rIuIT|@YZ~X|&YbW<UIwH-TePYvkc$2q@<bnpW7cX-q!fJq"
    b"LcP<h3V=k`#p-hh2OK4n$+WL<I4kq5Ko;ImY+9|RcsR~S|5gmgHm*@aVBMS3(JStqk?nhr{k_%K$wSi=^eBRQrYomgFRSZCtpDsu"
    b"r}g30cx;w3Xt7OAlUy|!o$;5tMfu=f1nW$88x<-~6yS+t&t!p{Ym%W?vNDAswM$i<l4VNQsn;&vT5#8(*Ax+ODedPKgy_)XDgm1_"
    b"iIbZ+>aR$kM6SDkqmEfIUvU|=C&pm`JEW{b-Cls~SiS!$vTK@P8pl06-BCjy4778Z+AYB}?Sdf^u+CjD{TCAi&7@VL8KC5>KK!#S"
    b"3_7&m-k%^ZiEAEx!4X9zU)IGOObBZhf}XykDHcwiO-}rLt1(|CF>WArJl6%N@5W+IHVU4Bfnh#`!s7!fst4~w5xK<rmBIk2v}Q$l"
    b"P=SKQUxt>ClagjUi~#T5yMS{TMa?l<bI)c92qxElY-+qUJx^v5c{m=_{^Wb6@LVb<UM#TK*3(6fn(c7kCt~TW*8{qyYY*B6QATgQ"
    b"8NIH(o12C0Yz=#i>}nzWEcHBR69CDl^{B(iskBvp9AhnuNfdMQO<D(><3OTnL)wa_9w?<ag|cIbIgC5QHjjgR6BFG@V>y|VnG&H*"
    b"O11w_p-krSFszN{14i@=uMZ{`Rk`*&YQ%ZL<)_bFBFs|2Z+jaOdAbCFm$tE{Fl(kub9s_8;AyVacLDb=``Cl8q?1@Nwt*;~->Z)z"
    b"<wUnEN5i%2x_wPqajyyrQM(0!X(B&T?_juR)X54<!9%jvfne;)u}sR*;Ru65nQ<=^d>FdKIaQI`prl3lF!WQ0od>Rl2;w%%&aG8h"
    b"vdep=pl?@yOb~E@A;3|^r_kvFiwhe_$!{%4&+!kr6W9tTHOy%o6Dlg*!#0f&>*dBZw;JdAFTrILmKX{kk$o$V%n8&KtDObARra(j"
    b"D`fiOPl%o1a!vUt1kFG>$6K9RlcbSh&|(7e+iV^k&#M3g^U_X{^18eg!y~4DaKyu-i_yOU%T?kJQupkmuhUk(evLw2Xp-&xZmrK>"
    b"(Iy6e><p{~oXFK9Zt*`M(k<=Qier~ml6NG~HOI7Kb|R0n7Z6UeaCNO8d+UK>^+^AGt>m4jjxM7=;@)kkJ}a}$;*d-geOZrf7F*A~"
    b"i^C<ILYq7xTE7U--SZQ!2@t*y;z*&_HEVOB6$EyKA#n8npa==F4}f{#@Mc05YDD(`;vd4=9R{hb2JwpwlXMz#1C_79v@Ko1^Jb8z"
    b"2Gw|t7`;HhfhT8|3no%vwM0gwhu4&!c9UB$oYFF+i_Q|zT)Vs;DG`#xZyY>XLLaFveX;}f+iB|@8E+0w;mwf39s_U`Wv(OUxa6%W"
    b"1->%k96_6QcslvSBF)K~OZ2pI-DL#3NQ*c@X-{`I(Qc8N|Lw8n<6c#;-1lK=r4+syQ}Jg4Yq=_JW8dF6x8`2+Z-(-=Bkv4rBLtsa"
    b"?T`ccQxCcjuXNU%#D@Sd9&w(|%VGc8e0{D2axRkSYl`le&f4z305wK+Ytv#?BW)6Q10)K4kM&AG6Xr>kD()93>!W`lm+LORxf5d%"
    b"_Ha88)nerhLZjre+#A-=m+;Vg20}y2>=8C4uRo?>b+Q=Wh3LS*=4zxt*3Mf_hWoqeR6*DKRz%N>_PcMKv!m{G$35vz0wSS#PX`@V"
    b"=(xNa0wIdygR8w{!lmHyVCm4D6C|GSo3!!G0tUBU+Lzy8_z?d-FZ>1)cw+4~viVl(z0c@8QZ419k;sa-VD_rdzx2B$T#Ry8GMOnA"
    b"9A((6`cyYj;%25K(NRJ2+v(=Mmp8H!(z8L$8bgV76$&(0ksih8ai*3U)xiLwlrWL6SdiG4N<k1s`s4)9u)(dKyX<Z%i5W*O`Fip&"
    b"RJn>CTP-NOBbh6Z1lkDL&K5zo#Iqk+&r)TEbtg_1f9=eK>GM#y;%t6?kyc*9fAQthc|Jw+r4}>9;+yvq$L1*aduwr^iL)}3j$r+L"
    b"?cl;FEBUKrLL@)Zn)=R1E%5|rtUr1TTwau(#{d|=wTWZvD=Ka?GGs8t+vD?M^XPs*ob>*WhwDVIUdm@O_D1t>Bs46E9yfwzkJukN"
    b"GRg5~@mizod9wkQ7npxu9;^#sN4kPf6Zooou}m#Ei^=kOY*N?8d7%1ZpJUisBqdN7YIOzQd5XFN+#JcoiYx>YK&P%bMdMG6A6;;t"
    b"o?9_?S%Kl@SL?pK7>X(Ic2dR;!Rl2?VYcaX%&u8{=dH8%+`KE4$zorE@kZ5UKxF?kgllpZ5IrB($^9Ep?RkzBUg3||S;WYK*;&Ai"
    b"5MQeiUA+>L|Hx#I%`C}03*-4xiEMzQq2uABp$Jsj&}%PnE{lB=R1P&k(T39pVF)T*GxlPl8ms!~)aLmos0>s9`))V9@4SgZ-+#5}"
    b"8NI1JlmJVjEQ-U$QsR|qrh_}kW|&>BDhpe#UHt2eS$BN)2`W}T4%N&>-!sV-0;h#*E*qs;WvueGb@QYTP7|hWF}tKuXoyGSwYAq@"
    b"&#;39J7(^`#|H3t09>H~gbA}X-=vaoVUUx5oX)`B2;NBknxw6x)z*f?`fLABv;_922-Wamx8b~$e`QW!7@E^F{}W(%xnJeT8jUPl"
    b"tSYh9ubLbYE*1;2w2ZZlrw&=|x0!SAsk-BwO(Ah{F}Wu4#uU_ea;evQkKc%ilNc@VNfo;VlV@C+JNt68;8C0Ql05GA;W~IrSSTHr"
    b"jX&JLbIF>bOIiNT%H>5Z{CJg%AY+e|cgsuy-8d3Rwv5)=&>d7$D4({BpS?n^Lk_D>sBBN%t^_o-O&7k?DDoacabVBI1s4SY?o(-S"
    b"PIP0=kE3yH3SmYNF)Dw+M@CD8e+eRl&V~Jh_`CY|czh%zE{^Muf36~9+S%h(6+w8R49U<(m!f2V_F?Fq!v}*)v~V0j_+N{PS&<<g"
    b"_l?Gu#)%oSOQWODcBQNio2j9NiXyO8wIm=d=pmvZSzfm%7J|SxOrc@qkEwda5uu4o8SKF1UpDtXsk7)F@a**JGUE!^Ihbt8cm;*t"
    b";$95?>e;e=u~msqiF(fEV4AO1AFo0pz-u-&|1hpemg2pKsUPFece84-t0|$v9+V*urz;waJSgLkKH>)%jHd(f#^T|zaO(#xX5+Hn"
    b"rE4M8zI51YC|%1%!CNcux29X5AKZv66P4ee2X{=Ydo;LvM5c#wwT+=pYlbv0gAcB89cNCwUtX-SIOw3YDdkplt;(vnZJbaj$<U3y"
    b"sm7L9IAEEHWekc1>VNCb=R<`7;HK)?Yrlx6Z)a7GzUy)X_V+IJ4v$7=ogKCv$av^obmbA!-MH0B9nK^UbD+(9rf+hzR4mOJXNpTj"
    b"L)EY&$PjxpHR`#O3dd?|EzQ4DVwB3+50N+1MNd|p=qnkW_>80{@B4nuG(8U)Oxq=FqJQ_mG5NmVPeLJtD4Zo-7Nmai*UJa_Tc7gd"
    b"hVg1))ch97wSS1VuFaouZjon~r`ASrSPI3Hrz0IHg!H1zga#)nVkqn}9n})}0aH*P`w19Qu*Osm5i9I0K15Klwt8eEVA7e#N}g6*"
    b"D+M|mC>FK}YP=+X)>qh9kT@D8@Z{wvbfQT#$4yJ^Wj|)JU$B09TCy*<m?_bsk+kj6c%JX&X!c||bUm%Ohw8&$8i1&_9cl1)x808o"
    b"tF=b1J=r)4Lv&y}MMhT3`HLkfAkUP_(#8~A=G$>@LavcyDWTVjG}%ZQ!u!BtrSr7}@-r<u!gOYIT$M&_BgJ6T=)Vq%d=GBbjY#V|"
    b")PXw3^Bp0!73@F88jv`-6OGiL70#cA;{(q>wOrexkP7s-oOt2IZU<)X)Pc1vc&x_8ulHGo^`Iq`ENsQ_y&MRmH&ndxg`#)Zo~|6r"
    b"R)iarcZ%TEZlrfX2fT(2(_@;vslTmUGxIz&hu;2Z&^z^5&&OjBA98*>I>9>S!wfv3%dZxllCJ!w<pm$_t$LyDG<TTqBsWR4KtGo&"
    b"&tN;vW*@38)^Y&-fxz|&V-P7g?_X6%luCq7;MS&t$It;v74vRE4E3HVD!lU9^U+u>ljfAZ(&JO#Nm~6M2eD{UPNN}#l65|(Hw(R5"
    b"AucoWPnk<D@&r|v)tvYKO?HgBpFC2P+t*R=`hp%Tx_2CNp5@A+Zj(%m<4eQ#@0JJ-!TAUI;yL>7OtKxDB_Nef1-9JS?)w6c4^R5D"
    b"`6U2)S%jE@%}Yz84FG<YA97b9>2!|>LA4O_f;$BAA%h>7I0w=6u-7O?5}cO|$)euvq=N~L<d0VlmLI?aja%8VCXH4UjURum=AN8O"
    b"63&FX6zhco2W2GVo<KnD7pVb7zmiT=1Q&X@O6cm8taiE0rG!bTw#&1JihWx_PjDX-8~z}-pXg%5V||aZY&TYdaOKBP9@dW+tXENQ"
    b"qPu>ZQ^Cgsa<A7?Lp<caG&#SUQRtQHpxacs8j${C1WE^)i$QTp-Uciezw&{~oum?W{(pqn7F1Ar^wMVHYS?zTtLi~V<A_Yli+<$+"
    b"-l#7C5XxKqp5Rr8yqXt%$SJGP($hzH;uPPB_(s;G#MbP6PbY_08)3O-!-toen!iTAJzyS8+bZaJ_Vv1_1I(Wr8vFztB=>)SkDsUh"
    b"Zj0;+P{kuVUWL&yBYZY*1P?C`0==tP;CSX;xl4`LOo}sFX+Fbn&ilIR=f)?(IY6qD01y$J%aG}=G=`+prvi;+I6j!)>B6g^IO&*n"
    b">)5nV92oVuftHY6C0g<{v8eP@gqW)|fpt*ufi0@Yc%^BTI{s5K_j+jb!U*|9K&(V-sw|t+(V45;6jDE58)$-g$t5k#BkN`@Gtz+1"
    b"X*Cm1er9Vy0T0ltjk+hD2?{eHUSQEkEn{(YY?R_%mF&3j$LIF7<bzq9!I<oMaJGSH)s{&TkSgI}?keVL-#YTwL3q?C54uQo=2c!|"
    b"#;4<t+7Ld~?DH@6JfsV7MCPqk>1mtZ6R|Mkle1tVJ)`2q6Ub=PEOE`;iBF8Uwm@uI!cb2x_x5dY{lTt}&4GveUKeMgSZzK~hf3%3"
    b"ydwHAVz!*T25&=awj%6iS5e*W1T5P#)`P8oOT5k!EVVW<9A^p$8T|X9PmW<51ujsVA_FANnIQr>=R}_xZ;P4Cr-E@s2N$g}x#&xB"
    b"JONaxQr+sDc034!N1%AxgMz|O|51h|4BGngE2?YxsK)lTF<+xEn1+2+%DgCCFjrfpA{ew@``~og@-H9%6Cw$QsG;uv*WiFPKL|H0"
    b"98}|=kOTdqV^SPa_ub&O`|OOfSAX^65i`AF4&CR^ic+V!JM01G1iM^UEL}8$PZtGGgR#;32e&;o@1dH+h%UOmqQ%bnG9Mi{Kgc|5"
    b"Ks;#x-j|ctM8?4q^e}ZFFt=aF6dUBej!#*)&rA<NtSosZe7}!Su^{)?eT?@K!;O{s8R7s;vyb#ezR7hDcr5MlPZ?-!Pe9MUu>ZqD"
    b"SHG4;fS68zhc|)fgIxLwAvITccnLdl$2w6nc#AYH*OZS~Kf1wO*SM_TcC)%?LH`H^EP6<#NWql4(sL!ok59$f*I$Jtqn*6JEzI!p"
    b"zyXy3Yk7qt5y031;tA>SDY9w_p12UzEv(a4aIU)~vxgSRhET^uzfdb_Bw!oyEs}yDLr$L!no%(vP)YH;L4`8&&X$e;8rVEsg_@Ri"
    b"VUI7%cUBe3Yz|K~!Ev*DA}oF$8&q+eHlNBxb=3&i6BWG6!96QDX`?w^40?$K#L|8}T&4}D@XUeO=xNxzNVAP53Ko&oUJlJ56sqxb"
    b"Qva(jFpw*<gPKW#`|9}uxgLR2776L;A{XaFzM>(S1=B#i41Qtf2y)2S>0QNVoJ`ck215IBMf3UwD`j)~+nkV#b3J>((6=@4Ui}*X"
    b"pM^Rc5vMIy+@AXK<GzOVv7>8ob0<5)kWhJ4C+pPCGJ0Rc%`$y<R{8{l(c!zONa;I)51R#f#yDL`?$J#Z(~fm$uz10gUN%XX=FTO|"
    b"OIl7k!=bNB4W#Q2r=?L=q?+lAZro*tds9k2SKyvVsT4^sGtT5%4C5-K209A}+e?uDPAU!#_k5=bgY84u%fKc_8$FqMtC91Hkt4M;"
    b"xz*@zYI*I|T7JX1qI1$!fNX$lDgqIXp!pyY7ihAlGDZZuc<cCMN~r~3EI1ojwn@A-_Yiwr3N{}M-@a|zZY_O5tl|1#Q0jbAMA8Jm"
    b"yYTk#aO<_3T1#gcvAKDAH}8uL7%Yo<mu$*)_mHQwZmmF&LK+|}X2HWhX+EKI6LvWOCu~PS5%YOio2vDS=H1!szCN5M6hTa89mQ<S"
    b"`4zkhn(W2q>(fB<XU#|6amD>yN@-5VH^QHDqOZi&h9c=a#t@c0e~!BUIa*`4Hx^v}h527sJdk-P$TE2$sp^RX*nTa$J02){M04s)"
    b"1tEfUZ1j~Tl?Uk$LilGs@kp#wF-pWEkVM82gmT{Hp!=*>WqTnkzch$FX|i_Q2J75S*>`2MW2v0gcS&E)N$1EQKw{(_2ecCMgt_cd"
    b"fm?ghJfY)Fj7|(PmKRd7y$8eD83`OtmD-B3O2KI~7}joP)DNt?u@n-?#iec_z={Pjx|g}E-YrK7jF^bp-j$j22d9^-KGkXmgQ9*c"
    b"6#Ixk^$$dFmAin8Q?c#L<leZ`ogqx^I7>+kxTnFsQr6uJVcdK9A^PA?X2>7fFctk%=4R=cfH#iKFwkgQH^^A|(y^b0`w9$<bh7!k"
    b"vP<-k>Rm~gFgfr&LBfpjUY`1&FE_O?>npt!mK~(tMwe!Vc^?GD=iZpzAWS9x9rhce7%UmCz#idZvvccZNMR_1jX#01H*d^#-Irz8"
    b"FycNXbPLY96?k*%-lKQ7*ivfR`V3{kw(MIJefG0U#wgQ=`Q+N->aFVUU6hc3E(vii_G<7OjWZtR#)s~E+B7q42>k9Qk(aGz4Z_f%"
    b"UibH$Qz5Msu|Gscm8im4S=k+7Uy98ZVhce$PUaE<ak+Ggc7;bRiE-+$!Kz7gNcm%{6XX|Z86FshoPP7jx0_KBDD4h4zj;xMhLjYI"
    b"sP<0DKhP;Zi9>Mc&2-6@Eo{(nK<Pc8Y>L34ef#NTjJ{M8*t?IBIzaVTX0(BVT^}0!OO<j@vCUuC$}tH{f#wKxi;oz%sVGRI0Ye>t"
    b"UgKPeu=TXiI(};aLCW2=om)k+LgiT8+}iF7?6rqRB&b<q^D2IVov~-`v<#ozuXje?qV*k+s4MP6-K2%ptv1G@&HCRraMfQW5U$}b"
    b"9Hz8cwdR_=L}J4+{s@cZujvj01<_g&Taf@A?{x4KE=;o#$*_g53mrh3UVWj$u)B5!E8`YrMdeNz)bX>Tuyp6Z?BG19G93?PvY{s<"
    b"y=0T@F0d#+S~VYDH2ie#^Pp}#@zMb5@XF6IN>gj2#X8`=q6WR9sY)10R^UFVAq(Q8B?1*E#?yTMNJOWC@S>*rAU|_c^tgj*Hwshm"
    b"na9;j9$)f4aDRK-(w$c%zYln-UN>Zo6o6h1H#t(TV5tB|7SNosb}3GTQBOUbI!~ao9a@9tbZ&E#k!cihE?Rt8TYkR{^0>6a)^q2`"
    b"5i1>s@8MjepM(U|WH3Q6N(uv|AEth<*ZZPPjMJ~BCB9<JajVmWd90Oum35J&#7Ud#cvXHJTx^z$$hC6*AeYN?4bE0_*2>>fn_y-w"
    b"|6AtW*&ukgK|(x12+2h3T=%67F-s(8!zkD_Ot(wgY}JyqI_JW$N%kvnr+2*Fx_kk(Wp*g1#}Yg|vrhy$O;%#u!@GTnUeyb-)tRO="
    b"*7se;z+a<^g%EqBJnhfo1lCT+mpL?_w}Apm=K^QzyOg&Al0Eet^~_<@S4SEH_3l9YtS<bC<}aOm8DF$Z=>{W90}=$JYMoP(iUO0Z"
    b"&Ln;HD}Wh5K6*jld%S@zWnvOJK`{luP;fd-Xp}Y(eHbG9doHPckae4D0<?fk*mv&yQa#xa4N{!C+Ni)*mxahF?48BjAaF4f9igL<"
    b"BMO|V<cD3zUy=yuyXZ@XpD{XDh*4u4_t_DHn4CZuqvi-mIC55W(;YO74N@1KIr4V;0W3IG24UAVLvKDDt}`I5y^r?W%#KHnmr^xh"
    b"qsKU8PNHO0(S4kOEO;@6^zdC{tw|8Z;L9}kdF0g7Oy_jhjt5c$P45rLwI$JN#Hy)p3>p;J$zt?e$LthUzz*~2Hu75(sq%ktcBkb<"
    b"DaslQGkMXW3~v<NazuuK6jW<j!pHApf}se(*V*%TVO!T6yRdY>jqzQz^NaaXt9I{#CG0MbDrn_yffXL5?;iC(gR6?z=_eCgErPa6"
    b"xf(ZDR#~o&=r6-d2{64upp7cYLJ-nZ7?+Vb7Hu->wu5NZMd*KGSgE)Hi)Ok?SY+VO={MI*u}#jZ?TLJ;hgTZc?lHL!dVqG|FRMzE"
    b"O81NMV@jE=*2cV&EU7*Gf9$@H2dE|iuGW`Oxf9k4)+d5G#GHC?kTk*nn2))pIP-Szo>2UE#Aq86CO@-cWw1IV2gKBMYL;Y;-y1PM"
    b"3~*KGraToSX!QOyw*fTg&q`@$u9zxV4F+d$G=StBnNHW})~v)a!7i=#5VGGjAXS*Z8`uf)v&*ZnP(x&0s}Q(Fy604{uSX_d4=q3j"
    b"e}p5%oCEY@U1e$6Ayok<dD6PBC{Lvbm4tjC%@dwI*g8@A-*l00qcUHKOuRVAB*<FN=GJXQ!4sGG<|O>VEKOca{9}oNKUA9euMarz"
    b"Ie`Cg%Z%-+kYs-xLv{sIt(Adq4%cQHe**S3!{I)YC~2z3kgAG+2f$lm?;K1S3G996rB@Rld9F*xHN(jGNBc`CiCzbiuyC6j1AT9E"
    b")BFtX3CV6{YvR`@Zf4mBZXXyxKJ`i~+MiTL1;$JHu<Ou`DNfiNQAT{Z6v6qlD~${_3aIqK+qx<t2XriYxx1GxgV!&=GgJUf%%JrF"
    b"Lh3MBA_C~6mdWJuJ#9f>wRxVy;YKqb$bz8=(*6hDk0POmIK1Tac+&3_2Z^!~8nadrkraoZtZ#*nL4J^XMZ*i;)XV!exhG8-MrAuj"
    b"d#!`7!`I|oQP=+=#E2yj%>b35m4#33TASqd|Iig)o}dRcwB{}je>Z97)b2oo|E2YONV$dNQpnfXyUT3<ry{28<1&OtA80u76-j)o"
    b"tRHoECwDlkMI2bjlHg9e6N40UZSz$_6h}kU-}PY`p4h7h#Z*1(u)<T!tl1Oh8XFoX*&&;6N_FGQd(Tb>cI_GbC|_{>r>OHDC_5Am"
    b"kruNzot+qc?8_tf4EiTlK#=ma^>{018gTUEQV*$IB#TixEixT(708-=$VfHp?q}%;02ouJC|TBijLisN>N0y-@&>IRdUtT=etLuN"
    b"hqznvmNF>$g(p^Bzdl@Nb@7hd>XKH3IcdOkkAUm*??>VO_meI3SVVx}g;FPKbU6{0eJON1$3T|q2iF84L4cj64O>fe_iriVR`Jx<"
    b"%r(ETv%`u7(QF9Ad6$O3FfIw_XC>M-%#Y*{-0QFL7qqFN>z0hdER?9`t$J=3FzVE?jI?Bs!7T>rRf5pU8s|!MBP_#_AQ2Eo7t_q|"
    b"*f&1w(ZlWBde~k=nQ}Cjexdi2%S~eSfqB}WmdPJL;4uvv8s4;(%SNCWCz%A_a4@}>CP+=yfiVUCNZy~aq-Hly)^0G~GhZ_nn!_=3"
    b"qsJ$0$0jUuInc7~>-C?@{iYT~1psdN2&_utGX~7Na+#C-b3+!uiN9Ym9v(tU<;$p*o;3oiop*@oD-E^xIXUJ~aA)m#;V>@IeL|o~"
    b"y{u#~&6{Cvq6lJ8v+gsQtAI0%G4n2I7Fs|bJcS2`%n*j+lpTy;1MCod`+Ka~Q1PI{5w83kcYc9M5L1)PKe$0eYV5FnOOm(DU&k1D"
    b"UpKL82^l$P4oNYnrRvC9xlYsE-62?M!{8b)=Kv4IvTNeI)JY>#s{p>RbH4Tgw(|3&V(hMgMyZ2#Gxal=y>U?`<qL=%hl4)<JjCa@"
    b"26sxUN-c6wv6b!uKR%M;AaKPp7p2s5tp4HH>Rk`#A1M`OnCmSVBKm`qo_llD)h4M|(KU1+6m;BZyvjI82@F<>J;;op{rh{VCwiWe"
    b"jWlMa;ARxg<#|dOP0GKY!aRA+U1+%BagPky=qJ-t1fx!ul&uD#8FDuydRg=(T+=NDd7LZuDyF39^-0t8vi_Ppc>^wY?X>(rrQ-8~"
    b"QI#LrCvSqu7-F!gXbt@eiG9rizK)LMUkjc43Q$E75kiQc`cJjT@g-2R1D8@_S9BZ5p)ddy-EA4O0D21H_{WO76z}Ts_OIpu&ktRA"
    b"WORkdVMg&3NsaI?j8Hi*?~Nowu(jaD>udrYgg34go?Gh+QEqO>ouGVB((Eb$PP>K**!5k}mdZUh)L<ANDiTwjQ<1Q3x!IArI%All"
    b"&}$Dv72>c628$r&be;<90AxIzQ4V?zo1b9LeKx^{=gwX<f6<FD1-=)`)P(U-+RMqed|{l5J|!V}`Zxlf>hA8z-#Eq#-<Ycm-F<J|"
    b"-hoF4uXzU<`9?nB4B5C&@5{9kykm!(<N25lB!hPD*HMLqSW+fFFDKUHEQ^ONKbz?#?4G#We>vc3(E26F=GfQ?W9Ca73*GL^M!i3B"
    b"W7Q%FZW+|SLsqK%+@6b|X35^I&mRf+D5BHsXHO=b`!&SZ)fUu4)nDWBEs2%OW(b&w_wEiYK*q}Uu}C}Q`Y%Ay?#r?>BAHn}9lg@;"
    b"b$^1E&>z3BYQ?WD&4{cWNf6z3#rwacHt1wtC36#cGf1J8l%Ozj(j`+%47%pJ0zEgR)+<VrB)|%_8xNeMi`8_3pWT(_w5eY!q)QA3"
    b"lI8#yU|Nn#8Y%6tBW20V!t@?g-+)48#2wL^vOEd8kY;SWV&x6ibZq+9$1$=<q3fzt?wY}D^-G&ew(}vYi3pWH2yYot1EfX`7~$|M"
    b"q8*wM!lo1<%I`EDmgQ=;Zr6K5jRh@v>VO+IX8D*USJ?fod_hUqAk$8}%+zblitQ)(VaP<JEJ6}0<=-M1-pz*S0=!{NX_Nehtjo#r"
    b"MFTLDun5hU;5D6(Us7?iItROlx4byx6Pn%hv?NIdLwWba?8cuiu-C!xSs>KWnHaqOL}Fp{b)h3<*MKu-{`>gEK}I&W6JS3A?78wx"
    b"apQrY(d_cy@fZs#k~@eqOEc^nF5CS>MUnCSgu9;~m0;>rG?c3UKJXs^*9=NRV`=SA^R19s>s|PlTu7)MGDsV)LrG84r{M#a*}PGD"
    b"O0;XEMr;Lamzk7akR@^+q%oZktLI%=f)%WYK3@d%&VO+jJm_ke`n3y3RNWs`ucJLyFv(;ztPix7beKs1Ya!HUW`;24e70Psp^fhx"
    b"0;I4p!ShUHh&*q6m;lAY9b0aT?xtEM9v6ti+=GN<rC!|}##zB#{8c$pbGjgJr~XKF7IAFuP>f+SP_CT2ahfU);GXrfh~S6U7+?!("
    b")0-!L`~wWo^|_lSgkF&8V#tdl(ErX|nbi8`FVi*|V>EdO-$$0BqLKR+=;t}f)x;5ZbgB1b2SvI>Y6H6Grz0MXbV0v!e0SN+cUcqr"
    b">y;I`(1;`Ta@3?24Cd`VNhpo?8((Xm@ujm{$R~~or=E<d{p5%e<(Fku{(0~ZR_JF$gy)vzibBiwg&G6667`$n|CEj?6y`H<?lbUe"
    b"r>Z5F8~sU^g-k$(t<q2U{!%kyjzAGw1B;~28<cteAZ41~gYor#1uZ8x+JB3`0W@0N<RsEsEkX1Q&iW<B=`2J*{~9>QMJ*&f-|<lP"
    b"Ac_mLl~<)Gd;EqCr8CVR%79@%<A<#m1N|<O*gNmjv1IO?!AWQHxoO(=^so^{uZ&$UPS4ZC(i0gcsFGES=7dYa(zUBl7*3#l<%d4="
    b"jn0OX?DSyu$<mk@a9j@4C3>If*4*@JeK-NO-@}kds|1>*uO1D~ic@*%{f>D~-yB~LZJn#9UF<S(s`Pp159CqY=JVO^{!+dWfVTM%"
    b"o~-?{4WR#-H0uJYS<o9d`#LGDoruaCro*6oE-3k!EdDoxnkS<je4EeAxYHno6fcKhQK;Z5mr>F<_>UI1gIUTPQ_N@zM8@f;j1%bN"
    b"gvCj)sqXx66A2rbQ0ZP@{Ct*$fCje+`MW;a<Fbq1WKc41h?aIEisroQlp;R!UfJ)B4|>dudSQt_SD-xz5%~#s4PZH<s22155uX__"
    b"_!FE<mV}#!8T&<{mv3haL-}PQ`bzl(M^3}~>`*@7;?2#%y#f4Grgkhm(>~^d5ePkwcwWPi!ss^q(fAnmhaTW=m#;5xF&eO|KX*D5"
    b"!cVeGqc9AhEl{%-TKPp<BiRk-@o$x(k+F5Jx4WLMN}$|i$nA<9dX?!Td{rhe@)q3jZPH(+@5L4Ohu18Y$xvBt3P;k<S<~)&+_+&T"
    b"E{k9o^mz<=MM{#LYtg>~7YK}Rrj=6<;^b<l9yQtdxuSJw=%VLgd^c&65aX&u3hRw^6)Z?lQ_UcSBHC=7cr$v_euS65AlvSZgWTtD"
    b"OAnmX+sM9?0mDBTNWfr9E?^%~Fah3HZ;>;%#G->4m8}FBt#W!qgSl2l-*U(wxsS^_%FOONwuhv6&K0r2O7r`e_9W-)Bc|2RbSNT?"
    b"@$`j{10_1^lq@6^9TfLO)3H9GBpYt#zFG4sSB>>R!|28%dVZ9umv)0bWF&f?U(x@lZm{nf)eUWNY^39pF{Qc&FjYe(=Z@^-VSOK5"
    b"p#dEuH(gSpiJDHOlFLtFyk;#vz?Po)i!0!2Ee4lv0=|ov3Q7FJ*5BqX$pQ&lU756j+zotGW6hvEMJM;v92+l(n|q9C)Mx8*q$~}8"
    b"qf1^?=aigd`hHG1%nO;lf3NGuHc1i0C}hHSpA+IUd%b@E8X*`os5kOuFWE(DY12mrc=#}q|8pO2+!~d%m4nXT=!DILUUAt_*@{V1"
    b"V~<vv1Cen-SdiCReKe(kbLcSg<Mpb(P{T}p2}5=GLTHi*nfvjiz+_X4eeK26a0A+AgyXD5uSf|tBy^%3t9dJQSTAU4M0|&yDIjOw"
    b"Lil^+MPn8X1v#N>8Ue8t0-Qm+nl$$RPvvD)<{=+^EZE<$M1IFJXP>UbwWk8wT~dgc#OdXd8U8lIiVs8F&y<Qn)Qv545#rsrnXn?{"
    b"r<kBeppAZrwH6&bI4Db3&ACc>MNkSJ+l&^sueCTaBZ4&7m~+HHq!a-%Swa&@U^S&U>cMHl%I!ZU;yLd?pDcH4td%}o0M#qn<+O5="
    b"6hpY@=p)*k5hqyngXU!i3@o)@eEpgbFk>X$=cFCE-89dKBNfb^Dh$$c>WDmA6f&-)%n6-xEHv`>hi##Ix9NqABd6!_>X@XDE8YxM"
    b"^tmf=%Z`EvovU)JQhjv=TL#<H2J)S07i^uQs>7K9Z3Mir`4-#b`Rm~AS46jP9<^U?paG}ufVX2TI;+cLEUp_Ww4`tPDQK&3M+LR~"
    b"^+(SS`ge=Ty>D4d(P6g=(DLdIw1AsEw<cQma6cnp><eERaAPQ|R{_U<#A^@QH$1>EhyImBLQuE^w?Yo+K~*5KPvTl`WKAZF3wobi"
    b"J(}I(y>@(^yM*9mf<xEZM!QJ3Bjc?7101CC{OA;uA=}9RX(Z_RjuNuD!fM}T9tDZ)kVMiW?GPV#&J+~{Jy;ySO6VqZ<f$Aki9rYN"
    b"A1@2m<H*{!2a+yhY5y0#o2+w_w6czj6G7z+FKLhO<uF9@-&m>N#z`Y!&}U)8e&?|x5aY1g3DVLYF^9_La~S~ybSu5%Thd)M0B!!>"
    b"zL{vkOAazg-WJ1?GW88UxMTDHzq%tmj<JF06xdg@p2(;r?L#XZG4z!$IGxb+bu~~n1Q8@DisP_p1j}n6qPfBd#M8`7g3Jk9oP+X;"
    b"oSfK+p3BM8F}SW45OQF`hGnG}!Fv%3?auYB@q}84gJOZ(z9e2#nK^`AX9C`yZWvDk!1JT<i_9vdAI?VZX<e0m0ff!LPZJ7A?vgN*"
    b"gIft35?SyxA~5l{-2qiNA28z);%VjtQJo<7K-xA3AXCSgh(W-UydxFo15eG?XYJudr=_?|)#&<`kZj?BIfI8x=4RvfcO_<0h&Ns0"
    b"CL%oV{<~2GO9<}hFE+MJ1Tc}Af?F@dogKEizC5{5^PmlTqUwexkUeyvr7Al&SDRj<$ilE=ag3Bb$9TG3e#UB0{Ey`+yEO-)t09zt"
    b"Ql8U~t9}Chqwk{*C}{qkY8LuTgQ*p&E`p-P!IYDSNFkdc>CMK!Sie`|_r_Oi&$Ey#@;>X^9?i;#8FMkX(04oR>x9zv<`vFqYyWu_"
    b"9ohqf39=f!Fl&#cOer1Efp4jeA9Vbs*&W7uvbCOU#UJFSXCd|C+Qo_N!j;)R2T9R1xY~+B+2tvoEU|(&;rE#lD{~E%3}a!I`PH$3"
    b"s%izTDQSPx-FPUqU+N-DUzHPDK@V9G-6E=nbus;mKL{E@W8}dx$5vcu8W6eyA8=OO+~<4hsJ5cEnu;!};i_Ag5G-l|M@`wKqG!m_"
    b"y1Jr1r9(~Xw<4B3W0c7uq}9n$>yU3i|Cr_Oh8VTX5-lGa0NX*G^TzAiDF=du5eMcQNRXam5CAM)f;La0Ne_B;3L9R~1!KXWUoarY"
    b"Vdlyi4(M5<<nqLHvn=r{rCB9tBqsbY5Ryhyr?PC<ejAz7U#h$oT+HDr31oipj>FryTH$7)z*QG+AkS)%!>j{$7PeYj?ZhL$=E(CV"
    b"MpdMRzE?4L0`N!+)oLUE%K7^3nQohZUtEla7CFAxG~|!=X_kDyJX09FsD*8GOd_`NY7O<I>MX4WpqfSz*%bU-1}b|ucg2h<6yge5"
    b"J~-Vsm+wLX9cY*r3;#~BdQPt|Tnk$t40$HW<LeWtWX6iR@~v@Nj<Ev;K+@C$`Ii0h(Q|+U;lY@kWoG!Fz!)WDRgy*_zt5)Qq<Cw+"
    b"yW9lHn}<0!nDNSV<SM?o4;l@~Xx@$<bYGdP!Z^wtVzsuX(Hs@eJfenV!kWO--;ZDy!jsNULa&XcHqE<r@eYx&6&GpzoNEJBH~?oF"
    b"4qVkdj|J;~zaNyyQ>H0GdWLh>3SQ<cOYXF03?LT-WF(`xRf%87!WKW`s&;UqupX3P-oHPbU8O{$;Z4N}k}e9_SFm|~|KE*4`HO4M"
    b"_ZnhL@B3&?Ds1t-a=6_u>P737*vYI;i5{hMz4aVqmG3RyXIXKJ!#hW*s7(I63Wh@pe<hK!0BbUSKY1MqI>yTZr<0y*_jKd4>-X%3"
    b"X%v*5zCZ~tu76g6(do{!@lFl?3ltKbS>D!Kqs?~dy%$2rgVB$Ang&tT?}%ehfWRYAcFE6a=LS4=WI8D;Xm#SvC=ZXMUO2AB43J3s"
    b"{n+yz;UhgRVefY<y%fV@Uw-ZPnhx?gXlc?Se45`*SFa18i`FNTaQ5{OzRI$^O<IY9KrSJgU;du)TifQ^s{M#7j+sA(mj-FUmD3M!"
    b"L0X=aR0U+%Z5X_f)}W}U#|cV-8!xhO<cvnaqw=6{KCcMKfAW2;_}Cb}XFX?rauXpI2}jq@vsrklRD4hM%u~R)ilBQ?YU^w61<g48"
    b"-d2&iW^W)f(TW6u`#S_)(wgZaoAw35-EMfu%Jn!<n~!~Go!kl14d?FWhIeA(C?Z4LCWsa3WWL;VU&~xlpy%CUPt9vxv*=qXN~Wqq"
    b"yf`$5uSOV}Pr@bklX68Js9ew$)LEBPC+%xC!=A_kDu2>^`{7Q$O>OS75Rr#nU|?x+?oahe51(*Ex@2!MA7OY*HtAqny-58cL5D=r"
    b"3L~o?IU1zTHhv}wzsn`cAw|QqyQc$4WAmL7x+ByI!rZbHEn2Dtm#v#B4p!K8wVWFH;$h7UV$gM<8oI(84$>2TLKg;b?^29f8yL-p"
    b"U^sdUFDYjahy!68_PNDRKRM*k4PTd2DS}j~1lw}JL)I56(N&(qV;rT^{Y92+idS;ww0MNrkX0gp2|3@7oza<#4$0Gya%4D(J=5Uu"
    b"`i?RGuhFHMh*hX%uQHzLa{fuDIoccl#V$&bgPtjC_g7S)g1eMSD4dP7Ft<1YSo#OvUkr9!{u=PE>M_2)h_Hk0Z^WrAS;j8xw8O`#"
    b"?%yX){XY|fC(Cc?)*d@<Y;$E+om}cbx#O-~2E9}&3}jG2NoAr()?=+Tee|0r>gu`B$p!T6&+7pT-<P_v?e$x^3ZJh-gVsiucr`<@"
    b"#g$I*;ZL#0i4v}58P;13@w7@8f}69W>0H!N#$)T%InIvmXCMFy)&e5G9A9!4`bBeJgZ^s_<fpL~_w2VwO4-nwNbSRz6FF^7RcFj;"
    b"vNYfm*36<ec;>hC+*hbQ16v4kYn#MbUbe&t7tk~)!9@A|dN9PF_jC_dHtm!U3CPYOMO6mX9XtI%_-GTv9S66@3MMk*h^Sn4CRK-F"
    b"CiP?c3B&a-bU94dT~U)sZ8yV<FkZHl=gi+W_J6HKb|peZ7qUBzR;qaxDgd7<Pr~m9OAa_Did%H89a-2|Fn4$gz4^}8&hjLhr)FDa"
    b"MAqi!RQevvSIjX?tf;gU-9m;v<?Ni*CjnqFNLOzB^bl;CXX4fpTX~QJ_C%JweNzY5pfL~oE*;hKy84D&XpQoyM@il`8cVta_sJXG"
    b"jlZR-?vvyPWzEhWv7I_lZgaTBaP8BM4YVRb`$qG^(2%1VP0H?1Cl+~pNDwYHV2T6YiOu+K?jVkuy{K)C6hl};kNgWkAzRK}*u~Hv"
    b"%@MbzafGaP!z&bED9mYxQ8$6nbkU@S0X}VGOozMS$SQcSU)ZSVVKgXi&@^iM`*8zeAvv3hIeacAhqWcu0Z(OutbyP$RvFo^Pnrmc"
    b"h--#m=ET`QFx}Ysq9wIW)Mc?Um@o#f+xYA}L$|?s1e>234pM>-T)*y*x=sumlS<fQzjyuq(<DgdphQtLSU>R?rL|(7)whbNCL?ql"
    b"di{B6sx8HgJ<@o$b8@-P_a%^4A5fF+V;uK}`|C?tcdi(h<-<g(P4zQWhY0`P1P|rrKZc>?>N=l)0EHukaCR{K8=3PC6&j>YineJ>"
    b"I-WwP?5|Z)rL-5qD;DcjPi$tRf`$%BKnV>J(`ADnG-E)c_nvzi<#E^MN0Ekhg}NPilYwL*r#ot+`T(TNH_w>yilJY1Jbn0!({Wh^"
    b"pF{2Qkl~${22YxDKFrg)&1n68024sG1#4nrJJ0tmx0zFPvBX#URtR};3gTdhcw{n+6>IrYPVCpx-qJu<x?E8Ja|@aw%Z&##I9RXX"
    b"j3g|>8!}p#WqXdQXkPNVtyWUb4T|w0HI>1YMjXKS45>y2QZ0B1MLVMW?%j)`2KFGy*>G~o<K?|kwOQ3pGI;Cib8E0B^?Le5sTQw3"
    b";%xjn+=lArPPyHKRffP7o%m`0?R(mZ0_egE2;Z*j(iZzLA1{dBQ^`9_j{~K}X1p0A3i!bWzKVsh%`(m4ry`vVcmI-Xbf0u%L5FhJ"
    b"f6+y|hsDRJey?d@`a;U9A#-}GS{kZ{mB0E_5V#@H^U-lyK9bX|njwP@&DglQBtndh*;g4bV`JlRf>e`BHI-+cJ=-2!+Jb+h<ts^Y"
    b";l#wu9h(@F+R}-wo@Dt;awo{d4R*MCfq;qSYkWRKgl|<SvvB1^@HGw*Lq?Wm`Su7i-{pJr7AzMm+rN?blip6wyfn3aH@|)waskw}"
    b"P1Ae;c^9z|w4j_rNkVCOL<4x9F26lrJ<%Q{d0OLSlpdcX7tbOn$>XA8USSjnu16=CxC_#JM;0NBK*?P@py5*-T&3wdb|4l6Zpks#"
    b"T;=bYfhd+r&?9Kd<{nwBpb;A8AnqRWDa_$*sI0J7)x;RPf{;05LIP<f6DG=&L6=P-M|2j%ZFhTt3qXtaOHt)w$&}zixGZZkY_m?u"
    b"8>4O6op4`x9c6siMu1ExzvTN#l<4Z4P(c*k43ljF_rAENh#3%ME<Ye*T3Y*tjnZ`XYt>b@JCH+Nj2yV>9A|*;*O~hH`2+OA23aX6"
    b"zsb&V7H+djgq%74FV@-xcWKMx?^-zK7rJ|O{EvMb9qk+9BFM~7fN{pavimEt-$x;=u(S{La-b(%ml!f2Cq21fOEUk4C|l`3*LX><"
    b"oObezx`vR(QuUo`FX<=o02ntX>&LEA!zXr{u4|G4+$Lk3gWy;SwbpyTn!wiG0&CA{?~KYM<xizX{KMh>?~uB;+)YpMKy@`BpN)l@"
    b"B+7u@I;s#@Vdcw9DnMgbEer^Yt}l-WF%W{Hp^{3iZEQ^+^Y1H%t@b;1OMjTFw4?TJYu~XJX3OhiS+o_MeSl~EvQ1Zg1tIqeha0E|"
    b"_plbS>>4^LMMNBTEDTsQw70V8{{TGpD}{Rke)AB1)5&uq<ZklSC>Bg^za)8zc~KI5zPA54=y`bgEPsEC;(wLrKf+0;zPjn4Q~t;a"
    b"QgtJ$xbs!IBT=NM5KXvRIvckCvXj0gPUQgfG=?cfn7uek8oTFIGG^w0c1N2_`Cj~g)X19qh5D2IfijAr_#81OCmnMtqzg?X8g#Ns"
    b"jtMU|Bs#!dP>o4I^0zB_dKE?oh!>wve6|&Q-tW2S2jpuMd1zTc3PR=6`ERceXy!MJRbeIuiT_^kQ6YRDqZv}ygk;~ZWJe;b1S2_?"
    b"uEoJ{xmT!AUQYSBw*<DDh(;==iQGn?&F`!ja$`1u{1&7;mTA!nF)#Vga8+BD=>HAv4VwRA-2n<N^xVlYsO*PF+MiU+)gi_^UJ#jh"
    b"Lf;{}BO?G6>25q^`){BAY$_bn^#Q|<B+HkuV+B7g=oAb8T=Qr*Kcxu{1PMQm&7JIC<-x5&ch&NKk^-^vS0qw!`|*klyfx`YlmusH"
    b"WI$EM4j%~cSCjOBm9?&jy7(92&o%|om=DTbfHS43_xgfhf~ej33b4=L<c>tX-&|30F2<LJZEDoCzB9K!W4KQ)u$DG2o}~fB6JK|Y"
    b"Y@M%f8uFhkANP3ZG3(a)M!VzK;8Gb13zU(MN7CN?3MhH<t=I^);JwL~?-T}U9A}Af{G0pF|4gr9pz-gc7vKj`>VlI>Zm~dFw1+pU"
    b"xypjv!Y)3;?ku_aWU_}&D82(KTo$!O&r7BE^kFD2N$qSBfWbvvFG9_3?TxlH248RM`2DoykFk1$xB!lQ@|3{(1!qvD;EsOk+Gxbi"
    b"TsOoCU<&%1HZ99pkJBZscvfMu%<86y-TCC1Z6jQ-r>(W`OrpaVFl`sY6cJ}?H_GYY6c7g8Z*dJ<(o)t;RNl_xK`p9Vk`)2>;azHq"
    b"+}0kMG$mx$Z6pMUTXdpnI6k*CMYgpo<3$sh^!)Q%u7C>{+CxY=P%qj4fUNojyXkWEK!LT5^cr*fSvSGmtMFYPXH*{|b39uDRVH2+"
    b"{P-FXZI3m&#j|)o(V1X&{2aqFd*3&j(Y|KZU~<^BMJzNGt%r^1^q0Je#?p{e%t3>Gn=X&ywN;{XEa7XGeMa|}pa)PkiXbH?W;?mN"
    b"gFx!7wFls!`s&QKh<pQ}=MYBFwP<F`1DrV;aVpg$*f9(nLAkB_jBky1n|Gz31pTJ;Jp!MJ#&T)<7iO_;;q`o$tnZITdoVyDAkN#3"
    b"T86KwrAv(+9M!m@Ck`Qv+p?x0MoeM-l#O^Tck6V*2Gr{r>D72CqlVH-TGW70MiM=gI+Uk*ouz+%k9m;k;Hd!JmG+wE09Kg{s`xVw"
    b"DQ9J7u=`}Bjk8v>T|>VU+`6~FQ0*x0dL39R;CY}$J4E*d(&J(;k|2EgGDz%~;HNOuF(E6-o@p$nevi>&X|~V+&&m^Hpq^nISLh<f"
    b"o?ep4nn+#prs&xQM#?BxS#@^`8`A?fIC4g^H1gX>)RsH0T&-xCKrES3QHg0brpB7!Swr@ZGZ*7|an+`LUn!TLBdXl8?6Q~pYS!BL"
    b"6-mz3hg*Vi0UpMcOYG3xU$zetUJ1r*vnL6}GV1{u{y(ltD13{aIQ({y>4j;s<g99=4jHE83w*O*y3=nQs+Nr2E6DzIi6y^W|F4R-"
    b"rX;LdL6<u}%IU#b92El5r+nY(y*WTwXLYxx+g~Fw@-wD#lz;qJyzU+W@LF<iM;VJo2451$CytL;u9hWkzg%PTU?&d4%0+DPIYtLK"
    b"e~49;Mh{W5cea$nAux4ULwEErm|VE@qr-PnGSd$_Q8>LJ#W^-)8;<chbwFCZpMh3?t?T;BsSc#!%>E_vPH<@CVP_O9A8*&4#7-bV"
    b"Msh`q%tBKxJt6(-%^G>58zBgb1=fnKGQTWsxr847yHo5wl{tFy|5oow2?oe&=j|Ng-&COg>DJ#xi8MISNxXUI$b0-d8fV(FhjfF+"
    b"`P^V#hguV_<0aVc6_`1dHsEeh$tk3}g6b$Rtd?YjN}iUQnvg9DQ*82a21rnuHG&o1zNY2`or{Gl_VmZ*ymfLxnRM@VR5?j>UI{kR"
    b"k?<rNC^h&A$bo4GcmG^53@w&5hc34MpP@>^oOt+1rvSee>-5<fHGG**RsMf04AcYzt-3^q=hg3qS8ctgd(dU!s91CFw{b|YyY^rw"
    b"H`NJL%D=tJJX_#rL-Ykam$eESJ>bG<_z(3m^J6f_58V4=grfEM|FY$XQkw+;0OeW|#r(IeFzhb?i(jVEhnEO!y#x~E0Im_CZmh)x"
    b"2qxfDP2w$GhEE>FrFiLxc1r~6P7*I&xk?z4Jebvo>I^uOdNqjb&i88)vu&e~n#~$hIrC@v*S0?pi@vfW^1DNRueJQAAdMAkUce6R"
    b"@08?XbWH)2cfvJ!vMQ%V9hWng#>+@08VnR_a3Yce6S3SE{}LLhsv+G&&*BwS+A$4*?Y7OEvWFP2Z4u)kT7k1J+grHTx9MjR>++vp"
    b"7z|VrjeSf|@62^G2U}V-*NokSK=7TFwFI7Hj*L`6vx>v21%82NKr_xPKx@IfyEXudeaxY)uX?9C=lZYb(?go>z4`mxJf5|}cw6>3"
    b"LCNn)Xp3PtNu?MjnpCl+(K-Coc|${Tqnc76`>;!1nZ*(fL2F}=fNQKs@_?wY9)-@eUnQ*17_BX+Ne1omy7d`YXD?hoF}-ABRX&U+"
    b"A>;Y&vYceR)6;)3RA)DS)WT-&K>{18J>GFL1R(z2Uj1U$a;y_hcQVc`#{pSkskHVmN@QbLf08;E6&W=})+yShPB8bMma9lmJd!?Q"
    b"T~3W9`^T+oAn~V7Wi}qfiNc8Ced2we)pg6Wd}_6hM%e8$4Q{D$!36!nbfj9v;M2YdKpQ0JkVY*3tR+9bum@MXV*7v4Z%0P}VBZ#)"
    b"6Lb$3e;czltC*Sm?^}yIRZTo{-o!xjixf#DkloZ0jytMB5&Q?h*yHPTs7xxV?rQb0>-;{be>$J|=RPJFOZ)?V6l1{gP=O1(p8wN1"
    b"Pc=|-Us6mlyK(B4>?A_&L@##>Kc4tJ?0V|ywtWzpB*SdZY+~9|>5LJ8*h3{^jLL-Fk;TNtl8g{oh3nPJZ$i@=;{^qyGi|Jd={U^j"
    b"mU7Jxcv-=_nP7l~5WGgi>G0jd>JNp(B_tM*3J0DFe=&BBHUMb6Wq-lnq-1$D1yOP0$o~5jPHC<Ee%FkbJICB8LoCMYFPvf9ye!VN"
    b"?RAR%$(*>NoT$h`umCD<;%^3_amVtG_=X(7L9iXL%^s<%)W9^h!%NkDAbmsaN_5^Zpyp$66bT?{jk@2ozmUMF7Rr<3!P9PQ!AAjl"
    b"j~kvcCmp%QmeM_VS3}y3hptfBmHZ-po}2Hgy=v7#6Kl=1!#|XZyE1|;*YuZ-zlzp5zSsDa{;pmqI9{Ntu7RNjje1dlwjR1NA0qpd"
    b"yfjsO{Tig}f(XgAOzlXs&_CH}BM{KU>2soz-|<6kkH~8R<XwczsZF3HJo@p64remk>*8$r8jPSPuld$l<WQeZFYQ~0X=6zA)r)?u"
    b"t!wIeo(x4dm+^@<bCx^q)u|4^ZAs&eHphGfe1Wqex32^xEb*@r4jl6mINDi{3dJC^zJ6<=<ez4dwji-JeF$v3m8Is9^pob-`Fw+F"
    b"&potP(W2})X*~#vZV%p)<%f2h!}se{)qRclje0uw-G#ymB%4sppl^Usm6DE1wA!L~Yn&)X%siscKy8?Wc1b)LZXV9|pKYIz8);8u"
    b"&1c`*0QQbSpb0<#3nHGh&?FeC^;XEP7A-g%@rm{f0<jPHNESRqXXHFbGemp_wCFn*Y4HJQcjG*gD;PdW#f(Z?uT)L8K5>fKD2<q2"
    b"!K0`}@uWuF&Lo{eR}WC~csgm~6`L+|p(PJ1HDtlm9wIVevw4Leguxf<DnQ%VF$<|>kkQcf6sGnz$-TrgvTsc3E!xtBsD)Z&wfiRi"
    b"5xV~!pr2fxWQk>vN935y-%4~wxt0?`*7F`$5Y_9yQm8G!{E6wk9w=%39{jtFQn;b3_sJ?y!&-OLo{|IOVt8FdH5MDd@j$rR-BLA`"
    b"ZtmuH*$vgC9j5P=&21XuG>m~AIP>GosU#e9rOrGV4i8J3%(i+w{f0SKS}4;2=(`L+zFF%1S}nGQ{a|EIIOT~@G;JSfW6(xR?P$`R"
    b"h%T93SBZZ}u}i?U4>hjx;OEUO45Qx*F)0-J3TRiDs-Tm3a=60aJ(qL_1oXpfiIzGqkT(z|vm^7C=(m$db`eDiA=1DLj2Woa(M^X$"
    b"Ls<&81u~mFH{kKJ4m$E-QeFQoN-LCeLwk#}`Doj93F7=L(*m!Xd#f-c0Dr_;b|hVrFmFb`nO+_VLy|IbxuS6sv^Cp7-!nlS8)(A("
    b"C_q9>jf_7fje&-QZ>uS#aI(U^0C_=sx7#z!4+cI2#J2pvCLH{Vh9Jk(4ApjJuhn3&_;z1~^h;nc+N`5J*wfgEAmtE>D9f2{mcHYE"
    b"Cr}NA5x@^FS!Zi?;}RGrza)!a*Jp_vlG%92%1x|exBb~o{LcV5GUi?t>P0WY!0U(&S1koA7>_u28AzcUyUl4cfvA|$%#OLYnPgf-"
    b"!;HGIH)#dV-AUAEyvY4jdb@9J(LiYQYXi2Q7~)&bowPIp(AzTSe8o>78ORVu(5a}0y!NXqw^KhSI?(NQ(zVO+|9z(fQ@AaCTwSjF"
    b"Vf&^fyKMvQ>u!HL$|K6FNpP6xzN5E%F)rDTXgfs`A9<JFz!ykLnuuY*#m5jmxK3c5B)?TX6&e=09Ag|^q<lg~I6awsWhSVR2MoZ9"
    b"d>pYm53Zpc^rE<t@VD*~F_w@Tx(Jgzq>{7$VQ^7r(4G)5SnyHZCs>K9>GgyA59;y)?d#YB6k(9FS48Qt#V6jwc8{*^+Xb-RET(bn"
    b"OAE|uuKBL955h-<gI-rRmuX!cwV9bAaq%!kfLJA|{gD+A(ltjuSe$$Jd7j$O`RU3P6kJA#bsI<)B4^uKd1Un<ihAr85v0u}Nu7>W"
    b"VkLDVp-<R&R9@lU($#5{Gqi$_c<dB;qyXgAr)%rhknOWNN9dpd62vyGr5sncTe{gM<C4K%vApH$mpeNd1noNIXy^p%;C80-Z@nQw"
    b"*E&;*QME5pVp2|X5(18Oc)T@lggU6Gyl)D#irK7eYKktt*Ha|ms>ELJBo-@=Tj`uMRKfAuA|epf6zB2zqurO6emIlNt}f$`c{>?H"
    b"_>qfdt)(o{1Has|UG1}{c07-(?yfW2r3fXjp`A#AtI%cy6L*f<NnPuLj@Zvc0f<NALUB#bD#k4NETWsJoh-kh)tO0hkk5xa*9|V!"
    b"R5XNDsc@qu3FN#fr9<q2>_oXzo;CZ)S{a6OliY_|3_zNHKTp<;#N1YTu8(DIywJW>DCoK79-=FdE&bp@(Z`E}&iWV=n%V=P3*5v="
    b"Py0rqiguNjyE#W4-um)Qa9FbggoJ(8yZ}5=y)EMNXi=`=7~H&0N=lpoKE;WGS_*jXTwU(>KODrBEsc-y#<~B4qqvoPIPE#C`ZUb="
    b"{Z0!7bPpJ;OAV1>6rJPOe?X3DK0JhFcxJzSJN1tzjw&eBWd>j5==>49%~d0q2-E6hF8!G}ytpeNooK9EdCJW}LpjppIsnChpwHN%"
    b"E}r@_RRo37evo2eGj)m%l2F*80Rb&Z*i^^0iG_}HynhgLGWmQ2Ghq?%(F0z3tAuG+3?E4<5CG5XUJp^1nBFvRtzvz{8(cmoHw%O*"
    b"T42RfNzcDc5Ql&43Oi|SzjA9c?L&jdxDf~uT!LvFt>izMX;_;lvgI1iR_wF&Y8=(5>dXHdES3SlMJLO;q;v1v_cKIEHy~I^CZdw~"
    b"Lh|wMO5d_EtbKXgz+<AW^o&j&)d!H=k-6{FK2RiH&>0SjW{9>bpb!S@GfKl_`&PPV4*otP%u^K(dqukB+2pE~vT>I`nf;jkH8l4Y"
    b"{Cf#oc&@B<m()Cw0BVeg)^fjn>3N^Fr~z85X}B<;HN5X!)Fr<uT5a3s{!)hi8KjGK$$)`>=Lz_GS!*H;ch2E36zhR6U3k_{QZYnO"
    b"HhZwNSY)>7RBTy}Eu|Pt3)jCUHH+^Db5bsWay`W4_9r!8Rx&&D1(Bq#<xPix)$I$bK7D^CI*mneIJHA)15&!iE~1Ds*rw<+!mR1?"
    b"kv_aOlje4xhQ1;wa{P0;BShWTL&TAi_F{Py*|-Z?%BDN_qh)CO)8@=9&rk78en!8#+|IJ{5G{iUq=@gT2OnNm3krUz3fVe@csZ&i"
    b"w;1~YSiE)@iwpk-CJ_ZQ<gC0>{czb9i}GS+b_}O~1D|a)kkmzTX=6*<uGFGkOYyvATdtZEAqUyAkOtQBZu}>*B|iO5LQglLEXay>"
    b")`uS@q@56<MW(KfNPI_Yr6hKCw3)oPiE$VR8sm9m-c=w`x|b%fU;e7WTnYOj5NIbjK1c|QqKK2S>07+X)`PUdocHp%%BvOctxp7R"
    b"LPyB%Yl?Pt5p}PVJTlB>jGdfvFJ8!hsq!BZqu(0g`?5_a7kiA}IWrZ)s}&;VqPZS=4-*-c1ypW8YfEe!_(S_`r=)Qp+-tVvr*=Sq"
    b"z)auLBzr)C3?R*Gf;OAr73F|CcKoNX?%w(1)kg-?s=ha-`faI=*}R5!B6sN@PV-H=dF%T+zHuZ;I)4Viw9TY2CoH?ojV2)qK;NQ#"
    b"gQkua5oE|RTmcVGG;bSqQtv(d%Y+2Tn<Ftg&qd1}$ak*5#iuDc5uSzb-!()y)eBv<x9ck**^n32i5V&J(n5}>v*uPWO_Q$;l0m3d"
    b"T+kRzWlvQad7AxoY3Ijgmm(R{Gq6{tn;dwQ?+CW+zB=l(Xo)gbdcErkzSFm(TN=T}E#Kl8R&aYn&);NvScAQ^|8q<KX@p;HhwkJk"
    b"=qJk`1i3F_I%2<A5iV-t{9gGCBH1xej_&7`G`{oB(lVtg_}Jdq=u)dG54x(XtAd$XR0%pFavsI92KMZc{r@db;1B1o(f&pqp98ZR"
    b"{G$1>M%&J3?qt{O->3Rb(uek6^Kt58f#jNC<G_D>U6(%ILkgx-rKhkA-*KeJBjDr4<+0en29O7MnFkMDzM?!2>BnKnXu0A9PB=&S"
    b"+=zm>9L~??26nL|GNnW%D5*}(@CV^q8sb|La!BqZJP)fc;BqoDF+Jg1%Nfl5NhhFlu}a#VOb&WOa)sUyReUhO#Rrf=v%RQNvmca}"
    b"2LGZPJsm<)7%RG>^9#AxuicJ?FMZ8P5KI7NmXY420*2LGjkK5@Mze@Uyi2lMs}c)zX=4@VKrz#+YcI$QiWW%Q=csxsW9gcp<)1i_"
    b"5abQN7aTzg6{^5Xf>oO!kN*^e2^#rH@R2ApHmneUJgAsZn5L&1$AYK?sjqP#RLdPWU;#}Dt>p9mxk5tRg;(H{HI>&Dd*Ezjfbu<t"
    b"4LW%tf~UYRYMu!W+BHaOL#M0Q%0jZ{CZNQgSZc(%M#!x?vdp-JvJ1g@PjoZ{8Jjhlx3{My?=*a=92d^g`5WR5&1Y$kE3%SP;{paO"
    b"SZ)*65~e{dhWV&Hv1)QW1gk9xOuOzXsWypfkvMQ5dcHZlLRB;|D(Rndj(NiJBQYr>y{ue6K4(c`4H+$E^VWyDu$`q;$S40W39GX4"
    b"Y_nN8{R&ZIwG~Fx)K(8bncmHkq{mVh{#Q2xQ&8lOW_8WMGI4!zJFFr&6(p8~EDKTWC*LQ#d0gP_4>HU4b?~cPe}l;;80fQn&V3(5"
    b"-5>Li46YyX*F#<J9r8~(F9`wh=@1f8M5CKoTJEn^hC1{oAE_+}yj5_NFOx5N1Avo$wxRyW;qYH&9Y(@J`t81t?HX7@7C9@)$I#Nx"
    b"reH)cB1V8t1ygfEc~B(T1g>h^rv<Z5dN7}h@+<`UHtC&JAbJJv+~<r%?ln0gfXe>lJ*~@VALC+s=Ou`d->WXs%_gCh%nezqsW-?j"
    b")OT6TKf3=f|7m3)h<NGv&^}lSc0~!V+<1X27*zJ-a?%MWh`hpU-luW7Rh9V#9uCj!AiME<AN(L_PcN@LPs6nl=d@p}m<a(LcrHCd"
    b"Lu-e&oBQ6BhI`262%J*RG{Y+-o4RuOQ^#UZs>;doL@SSrIiE~Gq|#(%K1rmb2!K8E1YE->lYwp)Jvx*JqwP0r)u=(&nBf=w$Iv(3"
    b"-mUY{>IT|%=ZG~U9sM6YN(`diC$tgQjF2tFMw+RiM~u&ebO3&#802u8OOE!JL4-fbFiwRT#i9~$;RNG^YQIp0>NjwxQ@&?7wS$2_"
    b"O@Oh%y1KrpagjO~FqtUq+ANI0r{KkVn6dAnu}On?MbQaN`bi<SPh2YgyRlJ6)uvL|V7*jfYY;#ln~NTvZz5O~CG9t?rtvW+;9U12"
    b"hW(Nl=842}mKE|iFhWW<2T2BmYWXWW@tW@q<5gyEO>mx`fTA4OTKG($KL+m_NF>~ZSR?EdpyE`FMsWQ*N6+Wi?9#a}9^x7tIu5`k"
    b"l5++pyj9_MetQu?vf7yF@7%2q#kNpD4_&`0i2&w+P0=Zsdo9xzSE6Fd3IcqJSBu5d)pe<l)pQJ!(v8b2)L4w}Y@Huvf*A4K?o&=c"
    b"RUd!!0lkVHd$*%eN`HDcUZEhXpg68yBl-Fowxb<!vi6!nLj?YyZspR0Wks7Za+PXVT6(fXu9ZCSM$h<^bqC{*ZXv5hF1=MfnxI{~"
    b"+5G^KBa3{s!eFKq<cbAsaHzHtN~6M55w+SX6Bf&<c4r~A6qnsIH4TP683vtb(=axYe1>o4-JKGZ<1oR&EkB@1l`WiyNNbw%yTTSX"
    b"S{3mWexJcj=ue}!*Kh9ly9$m{IPZ9^9*~+4-evi0Oal-d6+c4sCv&=vh|C7zjqC57VEewdP>v@K&%L?c(yPKC*xZhha$^@)tb-t{"
    b"6`}eBnH*WM&d|a|i%=+kAE1r8t>LejP97VSd??Ge_9}Jjv0%YW#bHF5ul>?vF4;WWFA(nYFn7!oGY|Oi@n!7lJ7)Gv)Ae9`jJ(a7"
    b"OZehlYlNhoz<uQIRm}K&Cp0H2dwoqo=qnmhTRf<C62NYJ7!v6D5K>ObzqzqR*K1fDup9GF74o4zJsMuw63Ju)mka%+bH-KK5|;5r"
    b"2d~2A*z`VDoXQ;rgYc=2u;naIVA$5FSm^LGXGQL*9?(z>YG>5dal0A0*FEng;3oS?1y9qxqKi;X4(12fg(n0YcjX~wd9Xqv=w5G4"
    b"JgjP<jBZ!sod3}p=9%&0HhSO_Ysw>Rf8%YtgH$ZLv+DPbMe5o<iWbt+geG)o!|Y`w!U~t%k7^%gaE3B{zg^=|lIP}9^itSTOp%9)"
    b"el&{uRMIp!xaQrqZmaQT^TzjzjP(mRuf2ouZtI|WcXULh=oHxbT3hjf_@FT8HS{rf^5r;G$4^aZ=$pj7vSAGLz>b&%Ue&sSmIw_n"
    b"Yy=_TZcP_BD2yUS$LkIezuN9TqBGlM{H{U`^aB$&K9pdGlPO9gEo%t7<lbJLC`;p#IcjQ~0H{cKs>Wt5TD1&(MB~WNZ%OhSm`_{X"
    b"9Czx=4ACowYapYK@u=yv$m=*YkZ$B$7jCu1R;&tv`jIHHjjU9_v0j%3y@w{Oz1slqKxQmGvMW^8ULIQReH-o!#&k)-jbY!WNK<&b"
    b"h|z7$c%uGp>y3>r9CA1lSoL&+XdE!F^^JyLq`v9wfeVRMJeMHhM-JE4ACYr+BEDurb;Yu=z0dW$jE6Qx#i6iGOmX)FxhKk(z{KIl"
    b"LB2*E8}qeeD6Z+bj+{(Az~2GuJmo3x$e`zL-iF&${U>}<BxLP=sYSS}P12ZU62+%)7$m(h0j?ZiQXn}qkS}0?;6%!PCjOsQs?wTq"
    b"W<?4zT3kUN3;551rexLHuu4ga=s;V!+qu7LmpHsHTJ-knV|8)$nqWwtC9;MsTZj6n@a);<4ryDsCn=)y3*u!5jT}qZF+Rs{JN6%t"
    b"#Y_8PQN8b^4r#=N;^?=M;D?{FNf3gAQYaV5?bG_7vY(p097*81KCGn0lp*(hhSiVYla~{0@1dUuqq=D;m|v!Ha5XEKHkb54c5~~e"
    b"!X2zcO1-9F-ri#;GS`wRli3LhkoDT@OTk-h0MqA&6Dw8#;I-_Lh%NBsp^G?VKHdpUJ}puug3zbB|E4pUxiHtxi;?7J^Vp!SIpiQF"
    b"wObEv(~UobnpP)h6wH2L>5bNSNwF;DQsU$bgEd~hz|YH-Xs&I#`f0A!`{r!|c`WsXW$Jb<HMSHwXp034W%NA{5%)a^u3xEYMuxH("
    b"%2Am){=I=dmSbI=$u8rMd|kedfF)1y1haArmE_S5_pit6`n?{SN*^`@M1#96Ip`vU8L4-c2G}h7Axg|iXyAw}-7yry@{X}w$OCzH"
    b"g+iGuCfX-?GwW6w&ZKd1tTO;Tj-$HqQA~UR%4PU>vHKjEd3SaxNQr6VOzRI<y&MdggR-^9s9d5QdJk~)JjwZak#k96|60i$0zvnN"
    b"<9#gaRw%q-UenP144l6VuWlaD^U@U@s))%#OswUF9qgT6B99yDxl_V5O58mxV<(Uq-j%%5zdzzSUcGWA3HS+eD6-<>9Q`m9-4uTw"
    b"Lp{VLgoyTEtiXxrg3c1~8OOF`;h4J(qf$m~2q6h*T$`UgU$jamR@%^E$Td=1xg2n)Twb_;DkbWU11L=`r_HPk0hf%@fA`$ur3quC"
    b"SQ~4JDm<hudQJIem9YJn*MZaL-4Zt%GK>}%mxh~*d?#&>V6=ewz2YHDi8){NHI4ef@BF|!$_PSXbhk>zJ*OK;S?p^!uY@%^q*Dny"
    b")AP{gzk(stq<KUT3Rq1N>ZiH{_&)6&421;+?ai^i79Eyv>D`v5KxCI2h1-c+*MRVSOC;!fG~rVf(q_a5ca-lfROiL-yj&9<`|$Oc"
    b"DEj+k0K$W*976yR9WzYllMTr5qrz>nS!Q*r6XPOhj;pi7-oeB!)DddK)p+51j~>y8(Y^O-F!<B-i3Hb-4!6SWG?mS1E_^;|Ox126"
    b"LOpd3->f2a*U-NQvl9Ou`C8g91%?-WKDC$QLi9f^0bhK8Hbq8r%VjmLY@*$8LH51ZZqrJvq?)o`0_$heZCNz?A%Q>pVN{mMkdtU#"
    b"JL~J%wOjf+fJ`*N?{c?yhp^y;ZH?NC`=hsohByFniC=XrFM?6U#Awf$&IxKL#J309Z1Bo3pvX%|kYB$41LrLm(fy}wWJ0+~J2D?m"
    b"zrYBOvD3tw(>&ae{-p?|Q+;V+vn|vJ-y19kQfnCzUn5;HdO<MptDE<jYjFg8!h%8OEUE)l3M5%Djo8^HQ=AXhDI<vQp1ljiqfi`2"
    b"qA5riG@IX9Q71GDu40Jdo_~OlT$vw3^?T*)m>Dry;2MKgM+C{W6-jsS#j`qAb3vld=SL1Q%t0>OBvDi$3+B{owl?4nob&T<pC)Mz"
    b"SgJ7~UY=tc0-q|bVXc?3O`4gCAEB(lau3B(;1IiqnySdG<ma7$(@r$-KBn8(8hT!uq)9Fv>?4V$fef|W0piyGo_5?k)pvV9udT3%"
    b"<WvEO0uoCx50gJ5RUaum{NQWk{of5a@$Eg|e=qb@s!acK!|;{ajjz!i21&5sWGNc^_d+Fb3_JdhaQ&Gk>I@^kLkzFBd9O$m`#pnG"
    b"wyB@avnD7R0Rm?u(xB*!sP5%&B+$D&e6QMx^A@8JV#Qal#^XdA78d&X$17wu6ZwR{+}rT)#Y9Ou+^l|vJW_ru)tZdFZOU0b{6&eB"
    b"f+Z@}Wonxy4)l;88$1=JQM-453cukON`4|m{?{q*>C}V$d7|0SyQ8<A91(CAqdz&^K~)9NtG7esp*2<=Kq}6*&EvG8bNdo(+IQJ$"
    b"oi_S8^#XFbr2lj2o$gLsi-#wR`jWy;B|Mk2U2PmlI+0NrNUSL2gjQCZlof$};;al@mP9aVL89mCh*W;VTKS;Q>lU;Fu5uZ0EuT#J"
    b"Jf@PUC@B}>zbWazIW_pL<SAW#*Oo`8HHgu#T0~`H)aegO7(40Whc8nK<<55*;-d){!`}T(urGD~2%hdec9W=gn^Hdx>ptJ4YQ(%&"
    b"hAfRc+!1FQkobsDgXX>%D$vA-cmmncag_%7UCkd>=<^^^L|K|$H=~5V*bniDeVG<V{#_4|S!JXV8CiOrr17kqB1g{CTZ-D+LM4?9"
    b"b;`PP5Y?Snha5w({qfrDU+VN6TiVW>g$|FhjXu8%xE%e0mR@Dufj^I-T}T_SiEfBU6={eI?7@#RFJ5se7B{Nm`O5U()s(h5aNGgZ"
    b"xwrO{@0X*>B$Q7e7uraDTQVn3vQ5V5(~e?{HMrUuPERyswLOWo+4t6SJ$WL^(r8);uy;QGGK!VSsni5smkLCeQ~e(lT?{G)73+@~"
    b"HP372DxRPG3-V0>m6mghH-o@n(zUvic7&tq$b!0i{4e=3sM5Gr0H6<S$F@h9jIRgUgKJj&LK79nZ_+{V)kNY3@%WPlb0(409K%LS"
    b"v8a+=Z9bWGQ$$@aR$W(%#@PG%$PbnSL68-Rt|=NN;YErdDkkMLS!I%5E8<&-1a_BNkO`zad@E_%?_Lq;-yi!8Nf>2#VGeRp5E)da"
    b"Ac5Q$GHRqsEVyke10~bUMsD~u)kXVt7G%y}0&N}6Xn}#&u-(P~`j^Es5;3t5(y0A$q-Vsl2cXyFr9VGCL8q25X)FxRs=-q^hY(&z"
    b"7!}pT+YXzBWL%aH$3@H(AVpi-LMXk5Ob&HS?hqX_?CHoM^+bUiO(=O9eD61DS+4w9h4_G{>DIrn`MU*qP@`-5+^ig=qkXCpGs#ub"
    b"wi#5&PDVgucm)ac|9??ecXTMyqnllK`xvUKBf$bJGpay<U)f#dhB!f}eoaHw&4`Ut+1CUT`vSnf$ec~XXAxhaBk$%W1xT%c6Vkrq"
    b"VERp?x_D`^r*Ks3`#Sp1sJLb=aP8nVv+odtliKb0t3Y<UEAI86c?xD2k#2pe-fu&E1qnO>`6#DZDwd>6Ae-bZ>6KG-zqlfwE$E77"
    b"Ybj*qN~P(mDz-QKs_NtECHpsR;8k`(Y<gv@TnxfW9<N1Ln6joUuH{i66Z6Dvdq#A<WCl^wQ4E;2sLQ=hl+_qR%kI+wQ5#Q3oUo{z"
    b"qz|%))WMDS9#{_0tvg@-_FseRw0+lZ;<tm!k~H<XHdPcopmGv_EV9t|sq_4rP&27>dtA_tQ3f-v8v*B&iXa^o6Gh)I$|0Ak>}bQ_"
    b"bb-Hg!_28;k8c1ml{fx<JJE7l6*wnJ9M5DM3+XAoy^qc9`|=#7bKUrIM}+n<*77FP2Uu|v=a|fRTKEDgK+BUCt6~$2n8^8!l{K=x"
    b"(E|t~i2__ezB4Rc-^`O^z2EswhP4Q>90~y4;1Vxih8q5Ysamo}OKPcbCIP?Bt3|CxzQ8;|%RjZ?wB`RbEEvwk9+Q3W5fMVm%R%b_"
    b"@+{3$*b>3SmbkM%UZV=vsGq2|B3yCP?IfS9_}CFSZGcdsJZh{-S?Zc_;1ZWJ7}wMLNE1Eay4RYV`&f=VeUti|fk9m#R%x}>?rrT{"
    b"$Y}(YeaDD<<}gtxrTd<?rZYO!rF=R80=w$TsP#oEQX+{3RW&#PFLfWGETwPR2iWVLz*mt?yY`sMBSt|DlIUrMkRLXeJP8+pfZqX<"
    b"7Q~NFgTQI;*uNU*1pS=-GePuoF>g2|Hpd`T7S&0=ffxwZXr-qOK*uZvzn56;day!Z*^65$59LcY^*_C6PPc!58%he4oquPdWm@()"
    b"+iE|s`*vd89U}0u?g&4Au(4qg^C+pMAk*MyLrpE54T0_$e`TatFl8|r_HMa~2x6wa3OFj%*m~btRv0l^QnfWHLL(&rHQ7)iQ7)V@"
    b"i`i8GQ+7VflpB&32N?<i8G{jMr7AB1@taXX^*^>=j>ehS;5VfmH4~zh26W=9y9q|=Un!D{b2-y~7FO^YZe*m)kNI#&4@j>JM%?Wl"
    b"eQ;Cn7ik-tf@Rxwifpyc5RCHpojBdVgove8`Jq!WqN|qGZk@Q2s;`AC1CjIH4aU?8yH%xX!<b|R=6MgMyN?nD@|4;wbKtooTf}hc"
    b"0iqnkqt5!yjKpZTN=1bDa!K&wxR(WyUen=a?&S_KQT8#bD}^9h1qR3oy|6~zc`F8PO(>V>d+w8~V%nEIYbx-?#0~P^@BnXg@OJ`m"
    b"ewY1daNK*tuS-wEcnMUt(HZ)VDhr~=4(rN=28i|E_PIBy5dX6mZ}ChS5D;hVO<TwV>w>of_z{viptXwa5%T9$!|RcpRGL0i`o%XG"
    b"8pi83u|52$G*$y!nBi-PJ$jUnK?-QJb=s9uzIr(6Tmc=HL<CUyR!jle(o5k@c9;zPE{92qOOGT*Q0>+>`L8nJ039B`ANzS!F+pP7"
    b"{^G)zHJ>!y^>;Kw#Z}O<WeHrPm^F8Nd9PbW92V^MHs?(i<5s7LyD6HA&rU2qzA>URin@*)FrQO7(i*mvU)s6}<hk!Ytlpl0c*&pg"
    b"w`R<8^rc%&{2`d;$vWKN--0wW<&h=y+*@-Ijg8}usuWIFKh6)Q8gPBkI!F+4a+cmjGf1j~;omrPPgCX}HB{XNvHG^M?Nk^`7w(Af"
    b"KWj*M3Y`5Jo`tih9sQ}B(?}=%Qmesd2;$a{*jReig_)B-x&FbDw6ADSG&`L=gQ?dRxdO7#gpnz90_K&Gocf&m2Dvf98Xuk$Yo!Z!"
    b"65}!K6yd|Ci?^|Jn&{3$ufBvgla`^u?-`W=FvnRY9`TbcbsfI0>Q<0<W#<NEQS*kn+{P!1^pCziL@c5TXc7MzVNs|dhnmNmodp6%"
    b"&N9&KP33Npzr$)JQe^M)rq@HYcv%E@rYx@kW@1fQ5zoxV0YmIbepCP+H8_h29fH)!anZ40)6eT|+?q^?n@4dqYZb&)$hZ)VuLz=$"
    b"W~&4X;4C14dS8w~k*bw2|I%dVh4IUg@kW*PEh}uTg9`{0HUgFQH!+hs8;{6hW{KL<H5=W7E;JlC<5~V~0o1#Y6;Ois6_qXn{)-ZM"
    b"JM0I4FvK$~fudVM>yAor-p}a8Az3YF4t;zi7WJ|#;CsVc2_5$Om1bZq&S8$1HN<rdE-N@yjdKT_LCbdWScBUqa18dy?H2&(Ir06M"
    b"G9}1^p&VMJr53G+u1#As_PQ-IUHb&leIfo!M;G@_76P01qR4@VV4?{{q7l-&$PAvUa+Ky!Zv-=mZXQ@gA*#-Mib<cg)2!kZh9WGq"
    b"Fo)$F^glU4RT+`yM~|dCTIIZ{11+I^6)CqmIF3n-bIAv0QDx<R*ye8j9^_!1MLjiATWgB>K~P3Uxm;$X?(^uIbr3;kQ+yEa7NUHO"
    b"Kd&WajK<kZ;pL>omBRF2`X{ta+IhR-r=e-^^HoliV>XwxvL|EMkA83<JOmC8gd`8r#_i3N9a{3vC~;p~&^Nb%iJORZ^@^)8pECK7"
    b"HkYng>WNYq;1hKL9wHQRz)ae%$;BCmjQC;RpBo;eLcmFl=o^5Nlm<h|w-(sI+p@Q0KPmOd&_9t|aG|Ki8Ris_((tQR+p1#{WVHJM"
    b"vYP8I!(*2m)k{_%M^%VA*Y*7a%fAaU1`I3+y^(G__LB<UP>gSC4092~wpYFyUf=KcvD--XX5JM7W0Bq1vc?75xSjjozCln8qcWt?"
    b"Lp=Ew(ACNagN)E^47%;v>5V<s+UTm9os%{fAcX*M?MLGy8m&t8EsLQLs5$tvZ)?k4<T^dKBy14pl)dQys9{m>JL29beTv1g5U-C6"
    b"4M5^1a;0b#h$#C3+WzM%Fq!h{-+KnhfD3At1!w4T@_fR2B@+A9<HfLF1e0UiO}F*itN2?>o4Gl+qhyeP`Bmb4IM1y^ra=;z$yn@c"
    b"){yHfUl0H=NwKOWf~j%{VyObX`8u^<&KhhQnK#-jV)|vW<84Ht9?fNtoNJ<`Umk1ZLEZulaH4}KV^essJ3xcUtg@zEl=5tiP3oG>"
    b"Vy<ZHus{M5(E@$jQ|;HH0Jh&g$}n4BL74PtIH2vMn<M1alwW`;FQ1WYZ0uIw{q_ibIYaknU6ljL4qPI0beTdA9v^g-Tb9yt*`V>g"
    b"4OZ2Sdcp$A#E3o=YG_6jVc7N$>cNWcH^A%QLL0=<c%m(O+U@${Ew4yC&Y~ySb_dJcaSK#L{%FdmsoHbK7y`^pb~DOMMpzTkqQZtg"
    b"DJ*Gd8o<v6pFOQG)f2fxjZ|afFxpc{3sX{p7pflL`Lm@m()df8?Lh`th#N1O8{>D5gteY`FQw=E%hsOf%gXvC_;e6$Q!kZ~kzLNw"
    b"V|F`Fa8oziA(3eHeiAf5zJ7ei$3{~zh%;F^)|X@VQb46f8d7oC?5>qagje(_M`Y(yEHYNwFEWE`^eLZf6Bam0t`5cqUXI7+!{Fe4"
    b"iI9#FX$PJswuDE-U)4vrVbYKBsg22^-yL%Yud9BlrHM&trvnS#{XlVaEtk<37pq)9$Jt;m9C<TAiy8xrO!X6)m44Xy$U|Qt$Zb**"
    b"?Axj~`cyXD6s4WV!8%w~uSiPNJp^=|0t2YOL}H{*V2%W<VHH%o=v|yPg}N`Fb_(re#@yuq+F?{~GAUXOn<mnaa>9gYS5LTXIng#y"
    b"gaANxN%qgvamZ+bSJJ=M>_QJ@V{s4`DRsHZ>M+$QBUd2m<*rMbI#oi_GWX`*1V4DQAL_N-bPR}Y_ZxYF8bkjGbch3jeE8>yEgYl1"
    b"yBfdw_QYm^J`2{W?J&5j!K-vlvO|Zq+Eu`kY9Udna5t;j50igimX;W0f+6-c19)n6OlwoZ2g+iXq^^KE^Td((#ZMKaPf3Y`=(r1!"
    b"-OkJa94Cky2{FIr)P8A5lEC`t(I781_uu*VjMNP$iEUkA=ZP~5^8^EuZLvx)ch@^jhg3=@Cpa!r^gzpi*eNT~`jMr)L-`IvxLt~m"
    b"#lJ5&>KS-t=fV5fh{(;q7Q-_C2qOUx%0wnzw7_darH7FAd#3vVV?k0Ki~Ri2<X_=3h@7h!ZO1IvyFq-GZL$tlRa964A;x&MnTyD`"
    b"NWRVmnhnYIY`$QffV8E!=Zklv@(U+aL_lQGXi^<SM<YCFI~`B;c(LflRDzC56<bia<oOhOXt{=+7x;E5U|?IN4L*_OjOl*oVV<#c"
    b"-eZkyWYa(T%8^k>>jB`|Ph=h5&k@CR#s-pFfq<y5{b_~b@@9gK6s{DrN_ok97?o&{SGHW0ziD{d7riZ^`XXp!#Ow}%oNpY57CHAi"
    b"9D40rDIZ-`r%=ROr|8dDTjyRO@f_X@)czLvo6ooE+)#!3avr3Up2Z4eL(LQO%S-kBx+4@_Rk6Y7<#v3qv~fcnv1CBHw&(kk&l7Xp"
    b"@W*a``Mc8P<{0!s8Fma{S~yLy>0&tFTVkkQJn*|NYqyW?SVh6!@Iza1Gu=LB`FZPoX>D@zHIIFYb%^MWyqC?7c%iN^@tvNCtkCYG"
    b"q-RqY&KxcY-MQvYYU53VY-~~d>*a#X4yC#Q5Jo4dzMtT`JIo5iHlyPMS(z~PSJmlw@mNHg{gYbJx~rYPJfK3_tTe#0xp+<{&!R{|"
    b">h!XoblC(#^l6R-w)cuxBYStqq9cFSg$?Jc98L3g?5ysLV*)o~%@rm~GR#l}#xiiE2v`}SBU>0V4LEwEKw|G|LN~=9LlIc_Ysum1"
    b"{4DZN5aPESeP*JK=Cy6J`e(2f-;`{#hoY6U!gQN&p684e#_wk*Vn7H@pxrB?YxD!ODY!pC6&N0XkYNcfb(F|}+Bl>*mX87vzz#y("
    b"Mn7&dJ{KX4M_t)R)&iGb0g-n!*pZGJ-dgZ3WQCoEF>#L<2a{PM1?I95ww)|YLH34Jk75Uts5tv%sYDY)_t}RuY)DasJ&>DYGK61p"
    b"oJMSJB#Q@bu)3toXmN+~2RboD80UyCmG;DbLp8=PkDNN$+)yUe?R!yCNE==ZF)n<UxIy{}glSO_Y7G~KNyh_ro@~<t73%PBV;F;$"
    b"jLL$iFk5bfgf-m@jB<r3G$2Xq4s#J3x+FFe%!?rxTF4Y-*%3Old?6Q8X1s}9f;YN!=c$P_nGGUIPpp)BZgrstT&6CC#z%kV<<d|P"
    b"!=DqpDy33}%;$#W^hit>>B6+%rbB89aaSq(RDXOt8yT6=GP{ePD|te?P1StMLU-4ViG1GMhA1}iGWM*lZCF{JPgQ<odSnLOyg1Th"
    b"WeG*0nrT#Zl03@JBT%qiags?9=NW3;K`7EnziGm>6}jc-{ug%h=ZkbUqSAaV3heLW*9D`6{aKhB#8k~$_I3a7%BK+ZIi_>}laA$P"
    b"W#tbk1@@OHKQ71c&UmHk@-i=k##bl;J`H9)(mn(@PRnld7m%ph6LD|Jb=&dT3}J62gGtp^;$W6;C{KLFiLL#Ah(z22&yGWlQK+X-"
    b"FniT5$~W#76KdF?rhL?{N80T14;;z#|DJiaau|QToO08p+)C|7x?lEo4b`cm6SATcKVbZTl;Ar8amJhq8xq@)aGmSP)`9%MQgfri"
    b"(~oSD&{Q)H<Qo4>o~0PNup$&D7>8@zPhHjbygH!}gJ!^yGqnnqrAg5UB}C!GH&yN{4~-fBr=Ic6m@t~?Qd%oyBzKtS?=oP4tresb"
    b"`WJK#XkkFR@-bS|8#jw--{Uobx#cqhDXE4RhLqdLQ1`B$st=q?OKL8fS846Lh|>sL*;Pb%!!9v22voXyIR}Xx&6i;NRw6OI{@@z="
    b"uF5QYYR{exFP9E@wU--3{T@?3Bwjmhd`J#XG)`C^e7wSa+u&chSG4^Btwi*<m~|0{UF0Pe!<Nu0&Bg0%GP~P7>qa$M)nC=^*aaut"
    b"V!B@6L8D<Kzz1%{Q_^QhS-_|{oGN1*i5otlR^+!W8GK#dT?wv^Gj&UZIR4(2z4?5`w@;HTBukOk)+=#SqGX&0pN9xZ-7NQGGLpJ@"
    b"*|%mSFR<JZaYtP-C@=1AC1POP!%|^t+Qwv_Y%oy%IzO3}cm!P|m9Nk5aT%p&a2^GeeUQPdzJv^9dMSIb$P&!;h8_Ds0lr1er%QXq"
    b"+k61m&Q^1GstNhr8j#Ve!tok<tYL<}w5rtRZaSV0SAp-?!@YTT$o>JgiNXDR>D~6nV(pcGzd`IA&g;O5Y%FV-Kdy$4t9m=bK~%Z6"
    b"l!zKEr`9WzRzJWZvMuP-gi8P_S0#0TG{x}C`>DRi27-V@>~q<LcpUh#M=I-#BYUrgO1iEy+vtgrOZUr@&disrLXuB#ePUh`s*Kve"
    b"z0(<bdY2$xSd`c{SQ+G4_L*GC-pd^Z0V@#rCJ+fAu!y42?Hl7Wv|@iJ^0HEM=b3UYnew~rMZ~l;3R2c{#s3KiV8;->w|&koW8Ea~"
    b"!6#X+t}SV6CBW{)>W)Z~G3c?;Jtkhr!R>n<-Iuja?yvFq`XWKn*Hlt+lg>D(=RwpPIsLuBTG2W95|u9yrh5;BcuD7zY-KA~(|riO"
    b"P9%miRPd!y!wC9^<a2a4k~jitEaDB~EDIf(o|)<v+W1QeSI`t7X)uIF43?c}sn@Qk`5`p{lk8J?BvDm>@86;HJ40hH(%Fz~Tgraa"
    b"rR#Kx)-D){)BlG%ayIOfSqhL8_0i;T11m*>%2(t_?H0_d8pFwopd^-$7$%q_V|ORIe~mp$eDa(NC-++GIbdL)%R}lYWjVNfJsC4V"
    b"O1~<}amb(KkS1cm4=*5He)ojG5P!H_`r0uDL{8HuIf!*`iw9o*H6OA=wYl<y-INWV0xOj$3^iqkBT(w{Fj>1dY>4)7<K2@1Y`wd{"
    b"PEv;59~8@M;Lz@=SFbw;5!J)`9Cvla<n%mrj8hD|Q3O@c%O~re1|5e}p8P)@MpUkM%OOm$p@OJvvZpSG)wR#u6nJlmv8uTzn2Nx7"
    b"EQi}=_Yu<RR-n$mcvl_WddQe)cU^MIPg3$0F0bsEHM@|qV@ddJ)0q=VwT?aR1vCL_P#c>4&Oo<7wmIe)@0BgP!hQV{G%YU__aEG8"
    b"TkTU<?cCJ<-i5z8wQ;KUVbcY;ak>*rE1V7x&##I&UD#<^mN7;JO%jO8$d5iDW16aIZ{@6o(F)v#-|#07SrUa%(0fTK(df4pEjX6P"
    b"$ZGhFX2HbdNv1-^oe^0!tUXqYdBu<X${M7d2-|CTn*45mIFnPk+B;ccA65}v)8T!DR+@`iz#J~~*EG$Pd2)rXRI(~`>=FsU-~(0q"
    b"6!z<D@(^pS1zT#bG_4ysm5@`!pgWDp@X|SrTS31ptvZ+z!eSz#eU=hLb4uBQF+ScL4T-rY4nI|J<%SNIRmKGyuVEowXsTW=f6FJV"
    b"f@+t|>b&Z5DyBuFRNEZF3EILITmx}tG<p(H%V4I8QkQ!m<)t`1wE(zpRqmfea6=^z71QWyP#gfpjfKGR*PshL)#MR7rgRK*MO{#^"
    b"vLFWlPM)ulvs`%8CIv0UDi;AfCD`Fd>Qr#GEGboY(Ib}1Q!f<qnr@ntoCjL-=VQi`46*-@1(+_(tqxKCt@G-?<YI%SpZ?K;K4c)S"
    b"z!S+`<W=n)UdnlBd+^C&R}Qp1xMB}2jKx-|$5|Wtdb$Wg#KqyW8IR|Ie1AT2A5E7$nX&+*P}Hb$S&f=Wn^+K4EAW!3)9}`0KOQ*{"
    b"+zLd#v6P1ZYA}p87b~V}S8{c3C#4UU_gT`aW)_SDyCImH?qFgLau0RY116$N97MT=Ms=|3Y<NK-I^r-mHDbY<FO=<Anx#yi#W%$h"
    b")If`%-#dKWEfaa3?v&AEIBRJc>P-(qJavt0IG+|%o%U97y4HfQU53^Sbi6|5#qA(67mj=M(SzGnS`ze&q#=R!r!nO2>!WA%deGoq"
    b"Od!6P-slmlN~Zx34jy<i21WcAzed*Lu%h+~6Tg&~K!31847o>bRtbc4z8#~cNiW7m9w7{jmF1>842Bf;W1F{JNzNflJq2=W?__v1"
    b"e(rfC?D&;P4M`7prKYI?EQ+NZcTe78cSM9`;yf%&D_r%#0BcORwb+1knoi^3@u?Ah9Wsqq2SVeD8?~wJx`rs4xs{6b&wnyrd06mL"
    b"KR0(AX$g;hwqu|Z>4Sz%^uGUlN3SAi9gnc{4=8G+FLfV`V>AfT$?V+HV~ak6GgNKEuzJH-0x>=Xus{^tHjukCF3b9q>E)>c)kFZk"
    b";kub&f+}7r{b1JB=eFof8-!l8*M)ymF3?dtQ!4OGo~gxIAdyn6ZSGJeT3CY20qR$Coq<i3t_itw8^uTU=l%fAGp9rMl4JW)O%g`V"
    b"`fAVMqmEfv9aZw`W!Lw0y9etnxvcwMH)Tm0e|_4zYkBLTk&M%JzJQA8|5bV(i%S63!Kx@5!XVFJN{cy}r~-{QcRxsN=TQO>!T8xB"
    b"3&4D>PB3>BORQ=A<QW^6svQ{<HNA}Q`qE+x%iaDdwPuBagobl?)%qP-*T6+H7P|nC9wSj)up{x#S1Xhecq=hZ5un|b&m`TXQh-kc"
    b"Zc;tYOV`Wi!%<h;v{`l&A@ypR(zo_;7#P^TLCvc#8VGXs|CuD&+(sV1>uqqR=kJi#AuXRfgRLkRB{ISwT@g4LH>D#Maz+}!3rFvw"
    b"znU=7-MwcxP+kQ9jTc2>+RTO>*-Gh~BiBuq>Eq%MxAN6e!`wrj-R;bhT1WIXc$mxVP?U^-K7K=XeZOGW=@rP33Hf6sHq^2S`0aY~"
    b"DPJ&OdtRtFCp$*P{FTd?uDDf%3JAUubPJ!l%|Zd1LeI%~)rBK?4Dr?bVw~kX#e+fh@+NmOYhU&@*(oe~#!DcP<rzBCz)l#7_=np9"
    b"fN|32=HpvegkJYNg3;EP1?bZ8E+_;Isx}^u3LT2<dEYUVZBp4!^%e)PU}s+1$vm$C=F6nst88a<?&8gTe^-+Obm-?J7HNzLh=&7y"
    b"CR0EvoKcvhS4ygd_A2Gv+Z0xHyvk~wc}l5;XqH0k>cnu=)|H3~dp1;r{xTxaDP@sO3=(gVJAsiW%ghV|3X#7O0xSr-3mI%mau})>"
    b"32h=_4-|~=jZxCV+6dTpM7sTqy8j)$C)GY|EM;TwUlpRzVC*MP!#>?Z9l!J$QMsjGsUZWFAhP_W$%-x%G7=jjGPie%OyE`c7IG%$"
    b"Y_|x$eF7_&Wj>C3G&qL0xog}XbVBJmbw1q6QTg&HYe~!^uhvN$@VTIa@A5<mO)f*QsN;EURpD&iAB5(c`>f4!iV+mKuFmm8j4#T2"
    b"#Sm1}5GLVN@Pu4lt96<YC|Y1*#ve9-{RF8LiK|F&ZmD6fw5aHn&)my{W4;v&Wg3TKF9D;ZYfdkabt7Pf!U+9_CURv<N+xD@KP(c^"
    b"ckldc8RCwYC>9{wjyuW%r%17T6Zzh=D(oi`lk_g)*(?T_yuqQj^@^Wx;Ru1DG5-fI%B&G_G<)&bba11=U$%+loiZ31<(xq|R5#5o"
    b"qL=GWCA#9#BG4S4t|aD$`T4{@3;J*~OWi-X&>vm0u9GpxH0p$3gU;6ao~W!EC=o=P<Dl*GILA#?=9tFf(|MDglz#HnTY*ofQzZXk"
    b"08aV@uuur=wWNnROS>6m>(CeE$<k*xA1CQ8LqbNY+ck8E`kVCukmnVq$61r$%yh~@;r8R8%zgJ|OqVUZ(#7M$c|Vv(!N^pz+k^tO"
    b"QVcJw>u4d95=-)o*r4baMaSYto*KKo*7;?^%GFmBUq)zl{5MNBLrx??Z1j{i*R7_4VJH<J^Yyy~C`B+Z9Fn6!T9g@RrSoJi4~s*M"
    b"c4hDJf6fnNPe*9tQrGy>9AMp`d<1=EEo4SuF<FZ6=}XE6p?PRwZIutnjGFbSCDG~2eS!L}L$KLHUM(TuMsG^SMJP4oW#AcPwZRzD"
    b"c1)Zxjn7v&cLRo1Ug-Ku3i4}fq$FzSawL7bg_JsmzutIc@gD1=NGOyi9J)+u?{K1`D*053Gg&J+A@;!zA9YK=Vbuv=*GnunKsd{#"
    b"q<Agm7O3Dwt5h=sNxt-rD?ahzCMsyBbTi<i&%{C)b7gpZSK&4HMY%1|Y7pB~>Erxx!A@(6>3PPx;4-);Jw>q*JDo6T>M|H!$S6eW"
    b"-*1uHL-h(|y>`*S0H6DijP+sPE#SN{uPvKm5jHKYi046RvYdSbMiWRm+rpbU&-MN5E6nZm8ua)UjDOl<6&6?K4h3R8lKI~wZPg^&"
    b"1W9o!D7k~8RJ3FN__@?ex9d}R_<g12Y?TE2#=Yo7N`36K@SjuLG5gaiiIAlT>t#z-?GX?K21}vjORYV}hr)+S#DWpbMNFC_HVLAg"
    b"neJ!+78x;pT5|E`W0o>RqVZQ1!qB7b@k~kml*l(P1o_~V4f7X8NjU(r!xLm;#g>lYJ`>x+g21?og_A2(Ai}e;I+0+)Nw9h*BO?Fe"
    b"tYnnE^1KdW^##JoA~h=td^S2^Dv}F=D>ADR6Lqk>Fr*3DhS&p?G&NU0`Oa8xpLT1Nwy86F920g=A5Ca~i;IKl81Ay8*DOfMZ%sEL"
    b"{~l4LP=VX9<5>A^990vOo!D|j+gO`V@e*yTIvO$+CED&c<FYa=k;FzCQC)w_VWoxZJ6au_;l2q#z=AAA1U*A3!D~UE5(%O-T9;n}"
    b"Jbo(3S-*FEI7X?&xc}Z;S>G6jV1WNvL_(NRP%=~Z0<)@XGQ5Tal@@*O-9a5FXx2Z`J&HP<8SZy#XE$g)8XiN>q#ve|^%C*R<I#Gc"
    b"=S0ZMJH%ZdL5@-^RsmqkDAMT$!<du%(!b~gn>)Z(LHCax42uIVASQ-#=x-r}KjNo~({qMG`o3UEWMK2L&^z>g1%gf9%N3+Trn+-r"
    b"0o7SbC-|NYt%!Fiz{e?V&`QL8Snla_hq*W-QIWYJta@D=(u9Mlj5j`HZW@ylYz~I$^2!EAiP=fCq%#B%MLxdi6lWM|w)H!!(+C?B"
    b"`}*Z0EmxL(dbKveB6Gf?vQ^BZKF<s4f5v|%<-3HJsvt5|N-6i6X^et`a{S|Z76t#1p8U!h(bf1VbsqgI&aO}ra1T`de)2DHS7Pyv"
    b"Ed8}f^4Ig5+W~fKLge?%a-1Dz3bFGgZHKW%GvFm=VV;IZKk~4A00yFXWqgk#1*#v<1G7#Zbwx#-O%dTNB8U+iQQ4li7s1(|G$nO<"
    b"&r&!Xa2JpBMJVC3wng+6uJjd+?C$cUf_gB&y~p|SSahVn{hH~2nkSN{vuLcfWqq;a`3>-Lk*w4^M;olZhMYSKZC#`;M@|Cd3})Bm"
    b"QUJeaU+1+y2MehCeQmj78YQT=B^&QZ%d|Iq$B!8*cunQzus8Vit5rx>jq<T4_ClD8g3VbN#RZ$CiVOXYTQ+p!8P=^Z{B*s4n-Ylq"
    b"V382TSD4{oxjE*5+X0L+bA4Wb`d!sXSt9e?*3cG#@B(A%Z)oflNz`Fi-}|2ob8_l$rW3O$7*BqO3L9HKWiuT6M?n&>il|<|J@l;2"
    b"8ypVM=}W{}8c;k%_&URzZB}@zUjP?1OC%0V^$|*=B{Vd&lcOgBH%{^f-dVqJND;^JlAcHoqGu-jI8LL*U!oeoD6w@W*Z#m(E5rA-"
    b"80@~B*2oI3%^%tX#!F;#ig#eNG_f>ySn8?NirGQS&2*l0zO~@HLOiedW9Se$6w;FqSBp8Tj?;T^H|eJ}Tos`J9ASxSAV6Ae2dj%V"
    b"DI=ZdLdW?69vusk!T*OFT402+kn0-J;2H3Y8|1XhdXd`l*NVQE2wJ9g_S|1*_qp($0~BjhduQ3}k7~2F>4)EPjH-ISwa;zcWQxKB"
    b"Q&~oBS+fV>S}s}$=5RYfqt7D-Rg`?!6lb12gV;ROB!0TBv))(wb=YQ8FpdawJ*AG<$zPMbELkfSQ*c#=+9ERSKi3Tyx)wNYneFkz"
    b"_3~p1c_$bhiHW_S10O9e2ozPW40L9S913+oi7PA<)oZ)ubsuwv*y?fME+=V;3%@q@Qr9t%!Y5#>#yiW1#m|V>qF78G3O<b~<J&XB"
    b"ORjtfY{sT-;LYjj-@Bw0Cmo(}w7XV7^E3(qdsWA-Zx|q0f_rD|)_sX7gzM5%Ijv(<PZ8YGyv0tsyO;oqb6%?Z((RnQUv#E#dy>Y{"
    b"Jn$5$JjLNLUAPX*G-)HyIWg1lRv@Z(e)a6%A7_ilh#r5)i5yuO82@}#1!b#<;4<U{{W$dQ(BBLp(h2pv<}<mJh);3f!r#|^(flPy"
    b"r!SLhO&LAs9SW1hTHm3sE_LOGqc=v!Rqw78ZFT?~9<XF}0(CRRSIm6I-Q~`aIJ;bv6>1hws=@d$mKq~WfYL4(63bpS{b*r0m}JbI"
    b"*MEkDoL)NO{wd!hhbh5`MQgLa$3wV-r0)f_1p_N%X0M?S%o{fV#XpzC%(fquna}HWTLJybfn7`Z(2zG$i223fwh7!zrQR5&*p+)t"
    b"h_yFurTynw<Jt&k&Dq<IBMubLwt$h@T%_Fo-IjML_7@#D)XS1rbh9bhz){Loa*OlsmUK1TKdj+HRT>*kCTKRNW(QN9VR(LSL?D8e"
    b"lm~el7XF%?8{Jo#JBR_!Hj&IE1b=E%JS7znF281Jx`s{XYeU)!X}n?D*A0HMdKP5MA4`vZ!en1rQ^(yd>U$;r#pen%G`uk~no`)p"
    b"aAp6x$8qZnOyMa;;oL@kshNVZ^da@J_J8#fRz1x}3+j9tz`g*Dwikso4L?vKfWv#S{b{}e`_Ni&23LZt+C@HMgyM=1i4WEeN!OwJ"
    b"b5*c%?9DdYAJT_*L&-JUkcrhb@&p4Ng>T|;Eu@5(1q?Qv(i%U(1spV~Q9kfxCWVB7K~vf(Px+AZZLezanVjJVw*{mf|04;H6Yv1<"
    b"K>Q!w`Y9XueivhtiM^?zQxWDiMaTN&{EVaq7oaeL<y9y9vS~zF+QyrR0L?z_278*GkAj$y$0Ty&>on?)q0K1TsCi+>anU&>06_1L"
    b"XR>ZOmMq*#cCv@~y~6L4dUw&BDJom<3_zRD<6Ap%`PR@bja4Q8F$v0wYK>#(R4^)ek6O^4&ihsI24}3N^u8MjCgS`9hxv)I%3@P4"
    b"NP-AKH@QOMO&frCkhYl+;%SLp%;F+xn1jDb9PL=wy2fOv_x+<J=RK@{^C7;VH^2TPAWRe#ghaTXrBJGgGC7SMd9NvTh|E+jt1Y@x"
    b"k92l!$Yap-)m4(cTc#5576`co-z|K$+!BD%-D8&VUm1V^1M|GO9!f-U{*35jM+ex*$C5PXw#T6aq-vR<Gc02Sq%UOF5`p=XK!xqg"
    b"8MCFp_)BBL;|=2_2H&OK`I<0Uo(s!=C8@KYT1X9Rm`fG;9;6-Ofo1GDJvMSI>6B|TZnsYxJSYI0BhK>~HXauW-~qnPIas$ng7~?7"
    b"?l50T{Lb;CRQAY>T|2CcuW|^H(mzIgYrYf3csbe;sA=Qz&cW#hOL%)DF{(71k0#LjY1ngZrrANU)eP0L{&J`$9G=?|F%IeRQ=H+X"
    b"gCaWPg8soC*u5ylmn|SC)6~#SIk=T~0qQ-U@lyYYaDrt(U(H*R9;wO}c!!!EYmHahtgEYW#Rr+TKGxWxn*O=}*p{4{5hK+FvvS(w"
    b"hK+)l(un>Du-b8)9;PZRc_j@1;)g7_SAgxF3WI^F4mD{;&a0ah6wnB@K^$tq>UY^02_|gsqwsX*wjD)SdEw{PIr)$4Zc2bZ#Ma9;"
    b"*VU*qimK-*RDv6Wn96T|6eN-T%5kk9ge)nej|n+tvCO`qJpt%>15?0rN}I(zq54NW_((#B10fbtNGw*nXEraZwpeYcj)k7g<e|_d"
    b"5ozE=94&NGs3jI<K5!HV>l;Y`Q>fEauOWi%YvLPdpUbIzPZ7qJPWaAEZ{(>w?ZZkdqzdnad|uQUjE$-Xd?b4+q)*^mfB~f=U-F!p"
    b"v1rg7i*avYj_oUSZ9$||1k%oFjg_LT(kkWQL_Z8E%H;!l$h@E85cD`L1ErbBLCxaB+4ncNrOE9!?A#^rYVpsci-`>~166tKN<t3q"
    b"o#q(r<*F4eWlAo%yq&K6V9?<&i~{U6y9ZkN000PZUfj89hW_JMy*FYi$l{T1h>+NN7(y!4t0+<of&Tq44QZJ~H}@>9kz8lFAFG%#"
    b"EQcQ^X2}V_jg8sXyp%1}{}$eqm-@3FJ$9Z}y#D~6TbQk$<eN8Ch1w9B`k>NOfOR7ec#Q9$E-U?Hn__L(-NUo>-W(&B(ke-DO!f3n"
    b"Pf~jhgNVP<!Q1NoqMOHm$CYhe5tXGAlodh(YtR-w6Xw^Trr21{{cHO_s8;-P2ZZpaiYh<y#Of;g880=Z@Rg`^f?3DiEHg-t;I?+h"
    b"l+$ZO!ak%c@ICd+S~66D7fpYV!2mlEZwBiF44U5vGtcBqaNqcn%Llhh(7cVfUmYqw<?8|SOmq#Ax$9woC<$u|zgw~WLm&L2L?lN3"
    b"Wlr)|sTSULNH^)-Z5UHwSST@TgiD_3oh57}x%^<P;?4k%qA5Hkg3JXVDq=8qIwUtCfP#usP0jH*>gXz*TZ@uaBw#;NZXK%DCpd~g"
    b"tYWoxM2shCc0D94@qv9S)|2j|uLRC3&xgz?7aS6wGDo;QqQX^eJ3HvB4BK0sN^EE_31V2b`u)*YbLj49b`MZLQ<WQ4{3>LqJABEg"
    b"_RT8@BfZ3MjB+XVVboBxFCCn!$=OEhyC9TA2uS9|<}bXI0T~r6a)7OB9!*6Sf(MB(oA(V`eM`|gf3p80+24AJreJPXM|e?bA-F6Q"
    b"BRM5l4g{*y+OH*0Q{4oCnp@}~bIer(m(UhXJzWep>>&^IQA0c}b4(mQB8Cr(iWzT#QC$sU3Qer%fo}=9v&_q!d6i%1XCoHMvitGG"
    b"L+UC33MSGWjVMMRj!76XUZu_jVs>TKop>Lm29H44Jh<>jcvK!2uHo4*L7LqkEr#atG_=mU!j>6)4Nt{zps5Z}_GikB?h^UVL{h{("
    b"I$to+`XzCLl~(2}d4=r+dO+PdRh4`(Ivzh2sC_f4cD@5<E#CMWc*px$t68v+Bs=voyO$OZ2A3~mM4GF0UEm&d)z8YSzX07&qk2tz"
    b"ZSA(qcbhErgSk&mrM@6$M83y!kg0wtHkIPy);m3dFoI=>4Bw`c{*DkdD*Bv$@^NY_)S4kIKx&42FwV!+wf8jn$nvXq?}nyhrA5}9"
    b"C+;{1#Q+5&)#(_@ZJL@Q@mX3QOl*<eXq_}*!YO0TTdkzwn1QRe3{ao3h8imW*u_cs;eq0(^MfsC<e#Mni8?TR=m}b1dH&!(Ns^-1"
    b"=VbX|NWXZrn?`3f{$COI6$p)o3R@bVJeS6-QN8}(DIfP7<vntj1T>XFc)9v3{O-Ps^?2gY5vhi=DJV3#H0d%`@%_OGtrkO!M;XzG"
    b"L0No-(H7A?H0eWL`Yt;X3Ciq=Dsz)^VE%ll{C?iG485Vgfx?>_K*|^4>?oz2M}dB@7E_)hHa!u>SA&lhH+C2si}s*znqrHxhPb^0"
    b"3*RA1(rvzsDk(9ig<BMNWv1O}HEvPn7H_#9t}u(7R`ntlL3SBduIbAY#+ZY;^W;y;KC+v5_5nX4kQ};_wOz_2V%VlN1IIq~hoOUd"
    b"v+r{yqEUKly~lVc6vWK;2JKXN(>;`uFeG_KLWvF4797F;$sa0+q^>g@#${D$$qO@OX-E|SJh@JinU4>7agMd@>A^P0?i%>8lsHQ$"
    b"R<thd%r6hT($1^3*HnDYMyj8PQc-$dD~-A~IdCWj*Y9u{4LiS`5a!^*!kAL5g~4l;TQ>iA8csT0VR2A(8K{#B#<^Vt6P|#}l%Q*!"
    b"^=MRx3`F@HM!I(iYSFp@uVedWxFRNA;VmGxjg)f2p-v@1HQZ!cqPPkn2Pqm)<LXpz9u{T?X0IUZ@BGqaNv~^dy%AU#5p<MEycW>@"
    b"1E3hZ)YA4{3fH4j>xX_-!s%4h$jMQS{hXL*#h?<#CU!g#UL38H|5pNO!A5Xe=JyUKGAps(C41UXmE4TcZnmW2%0XB%4;eGqX+#7E"
    b"4J@}5rX@YgJ1gHTj+aQs?!R|y1&WQ`F2GDf*>*|qd=Lm9{0x{PW&)w>)d}0bOlVfKp!RFe91!0dhit$o7@a-tdzSwILQUlH_4*6o"
    b"duCqxMA;|x<K`;ki7wUPCy94}I$S>(R3t9rbuSNAOFU_TYIAoIpen!friUm#d*qLOtKIL8Ii)9UuLo$Jv=00jOwf$0w%Wo;A$|iS"
    b"CJ;7}_Yh3&D&pJL@{dQS+qlKQN;sPP;{H+=fMnWamnxQ!CiB?{*%E1Wuy7_WCO@^~iuTOQ28lu`p#})6x>$Pjb{YQ=RsGuAGA&U;"
    b"vc9Z=60lJ1tS&VZ!O0RF3(=^O+kEibtPSw#>*;eHP8P$yH#=_t8;uc)%pVX-BxiR?*t9$-lE)Q<0!NkkE&r7W7A*VK)c>xMa1R-G"
    b"Dx&a>s6mkPT!`aY_MSZ8{C@gn3h|XHR~SF^X<)*|x-xY-f7t1g+8IB%G$OM|UTFAjLD%I;8vlcPC4t4d{!50PDk~>dggJ9ce$!_j"
    b"aoY6Y?f!0$aBPgti?X1meHaAcDA20gVq%H=CBaB=T_ssk^sA}<>RPNl_pgn7lq%7lXAS*J_A$jjY*UQLP@AnJBCg9NM3W3(<IP&R"
    b"{wfuYu3*+Ey?#8{w$s&Yw=WEJGTc<Tt+%W`O@`|7{2o+Dzx@hLHz6dT9GoNVbaGr4&d)^wr{<~!W>@>e4a!7z#b}O^JR~WguX6<V"
    b"#PbVqs-71l2$JGnJC>M$fUD~-Eu`E&WH7XAt0>Zb9#C|3H4Gp^y-4rU9{jlBUD$<-MpG-I<p5#A$q>uj(t|{M$P}bl21{KBbN<t@"
    b"xBP56s?2`R5)AY0SeQi`2xU$ZSx~V>Iw4~?@tWt$?xNcQT9v>X2P%gLZ47kaHFL^Ki+<?Bl_T1M)bzQ$yfA`3*CV4X0(1Q^yId<b"
    b"ipfP=NPqxfz<b+c&G^Z8lyxif`@vW+aHr4mH}Bg(WGX7*d8y5CvP_9CQFtuM>1VC%Ht0W%(-BsmCynIWdz`+O-2uWtk=rnv@V3VI"
    b"%>{;RnB;>K@?uD+!Up2+te|)4MO#5}fEkw7(-S6DAq*dB9skcsW}aLjP$rI;Beopu=f%KnDiCiZ9H<#OI?Mon;gAWtFNK|X@To)K"
    b"5EO8zE-~puXXNo1wXp~4uhZ9K*2BH#<8#5WP6aU4RVJb|Y_6|l>j8lSUlyC)N;asA?1@sgn7s4-NCfggQFtE?(h~}IcA8@CkHb<J"
    b"mItWHlM+uPP4Xo_|7paJBoQ|cI*g0%U6P61ULlX`u;Q%jfso(iy=3a1$5gJN8^Mht+Teu$3=)p!8xb$7AB*~Xwpd_JmzhZrOZ6m1"
    b"<nrX-6&zq)bNkP1@2u$Unw+Vl>{`e9X$8C4p~pKa%T)~kzC7@Pqof}M#gm8RYWTp;4dAVcF`F(h_<oj!pZ(@u+J`P#vv9ep*sG(2"
    b"7nF9f6h$&3A0eq%e*poF7sWOKL#TQOhAl!Vz(W6qW0UYDyy|d9o8-_44N*^Q$V-3q#Oxx{6$KA4`}Mn8B^+XTOdM={JiCpe2_|2T"
    b"J>@{gAe}33^(Y@WkB&s-eW`@LH}WpRm^yH?AiycM9i{PFY}v|I1QIP~O>R{cm@($*JY%g8`jexjZwTz!ed(LlMLWO_B<zoB-3m6_"
    b"l99-kQMKkpOQuiC+Bmv*2@uxf^-EPbbv+S2FyAkX>$_AGdrd$UR6J_4ckXk*H*WjO4A{CT;A~K1x^}0%!tF3}OrHVR7@v01r-}(7"
    b"_objEjJlBDcJ5yDH*Cg@qbe5iH>c$mh9wBVl`tHQU@gQR<laqjl0o(T0NOa<k(&GLmox94>9UFFrG{FwTkK`^iXpuKH$6BI+P3jG"
    b"aLAzeZ@Lv9$r36J#rEGvb`)fmgSPP@D9?(RHU`*TIh8Sgj<W77mY6~}c+8prJN&~kZyC~g=47~+<GQ9yd*7b(Ax?U!-lc@9tTXn$"
    b"Hy1o~?c%6K#T47uY^#Dah~j&Y;%bE0u8?I=Xpi?r1OWjYlCYU#rD~iRmzd_)`M_<+a4VlU)UqO>M3bW%x2hc5+1!cJk;x+m?B`3n"
    b")JrN!#+}8!6(`n<wa5{M7MeN}-+u;1q_el`K^96Y@<s<+mK;}ahHD?=Q|iChe-tLRPQjGy4n!SRb3UyX8>6M+V7=>E$!wgjau>US"
    b"`n&r$bSdra**Cv3*G#h+C@G1-P?^;Y^A>T59kPoq$1qw?q&O>yJ!RS#CW@oBWm#}J6A^>5pg%OwrZAlaS#KVMhmfz*ecAv$O3j<N"
    b"d}3{|ca$*qXfUW})Sk)SUpTd;^T*6`cJA#EM?}_aQ+&aTKW&kJq1qYrha(Z%7u@lsOI$Ejc~W!-3||oJW>0w>;DD5YqTn9l5R1gT"
    b"D)O+V%zW2~GLEM<TE2N4iB&*?KKBZUibSscYrcFOA|dB6DR`jPJQoR-o3K<D{mlriQ8yibFt>SvRR8;NWAjn8z>|I!t@9q)?UXN2"
    b"2B!Y>nsvk_b(hpx@Jggr4KurQqx@wi`gYr7-V^*+^?@+7zV`^6(RXA5?m(DrI6beh^lL`syuI`%D>RoW#VK#=pYpH}Y{f8Aa3}q<"
    b"ltN6M9KJTm{pt<;yRdr{%|DPW=;8a$JrJQ!sOncJ_8EWhH3=XIi9V=VYiZ~gdf^A$E4{avqX~ACX-4Y_Hs~l0W_9%1%BsV7-{cWV"
    b"2GjW^BpqF;!LnY)oy%?-us}YP{W4nkRq1v3cU9WoKqUU~UFFt0MtAes9d?#SeVN`%g9By!ZVn|**BNWW9eWB(21f*)Cc`I1O~M(Q"
    b"X_hrmr#-%A66oUJuZx_8hP^)zqx{2^kIT(-HrV7{e*uDAMl_#ngxu-cG8#>#wRJr+T+Nr85j^z2V2sb*=J80)L?#4|0ukQA;|Xf("
    b"9P{(zC)p7(rfuwN4qrvVZtX-=AE$o}D(^ScH$|M)n?q@wH>{9N-oj8R6E`t{nD;HQ^JmrL;;ck?g-RQ_NjiCo2Y#nXReP|gJU_tf"
    b"HL8o(-jwt*Zw;Nrr{kl^woGPysZ(7c!T?4w)eLR2rtzy%|F$e75a8W=*Ru(lp37Qm0vSAy9QnQ4f6L+<DnHvF-xt5iQXFXtv1@2w"
    b"=%IT9_1({}wc0v$4+%U7<->$wMs*{{IzI3E3~F4}pURC0@=DUm2^i@V(dYkE)M#}q$ssT3EEFy$u~hK3B2=#@N7>OZQ4k$K(l3I^"
    b"4xV7%CS%kfDY#gF6;`TEh}Q}Prh-MDCn*((K98Ym4r)9mGEwRslUlYIYX^q@LdxlqVtSjvg$Q$!1Iy1%Zo*3|dJ;qf(}aE*Cajx^"
    b"TRmZ@#UkenUMK-ukIETmbO#}tq$f&i<5sEK_<F<G!iA=Ie;|SiS-nUFADKH$H+AB|pMehHCLCoIqQprW_`Kd+cC-Vf(@I-7^8}8X"
    b"=^EL20=|AIE-w*gR!MmtDFny)drTTAVd<UUCeVc~e~b9iROrZv!R*G%o{*$v*qS}`)ZHdIDdoTh-`msXR<X4oQ;0`LY-&5Sls96)"
    b"!n1@-RZ0WQfPIRAR7>izy@t6w$r%k=DP_vG?r<q(^o9L5Kn|b#9JsR?sut7D-I3s$=PZo+N`DsHDH46;yQDGK%Bxw*81#b&U8B7!"
    b"v1aj`?G#!?hCul;Y@8AKkVn$1yxs2!Dqt(!w#HvGucg{pP0l^vdXXbwBA6AGKMM&-qo&-Aq+AJ-#5su3SBm|JRW42(OocK~A{2wm"
    b"1fxh0^H`w1P3W5WZaZD3=`D*xW4&1KsTf!Be#M2*+>NkLYnGUezC_<z_uqo=8&#<(NXCVVi}>0bR!DqGD)yWwNjA$-C_#G!QrKzF"
    b"?lRxQzvDO_A-nos^p=11Xx$ZRH(60=CAVOpdDO+r7#D^3v2z^zBMi)>&=%)>Nu9HQPBu~U91^J|P4?Rr)Y8L^KicHYCOueUm|$3B"
    b"ga2CfVr~_9fE<mB(_4x4&>20Z&PuJZJKt1`+<4gIsIia1UI0hri}x04zjvj>#!Lw56Bfmg1WC~i8nh1Rm>gLI-&`Kn;IJqtq5ewa"
    b"+K!a#%2PO%bC`v3+OZ%>bCOUnD!R)N79XtLkLYUBz3@%EW<EKo9pUc7<GVuM!z2TsH~Cz+>P+Yekxw<ra*=#vi~B1+DL1%*3Kgn5"
    b"nx}`0SqU3l#Dlk_=^Re*4qb+>WL^6F4vt{mK#Iir)aKx4|7BQSgs1rd7pI>3V?}PTBEm}f$NgB9Ax%w%NcSkNmhN|x-cK(TzE@bw"
    b"tnZ-~tFe@2vp72hvM0h95ynM4EA7GnL->sD3jI?rDB8TaY<SaT_`#p^T5q!Goq41^8J4;AFT@jxSED27KteSn#5T!ca|Aj|nxHGQ"
    b"kcEVS-Yy4R=(_{j*Z_Ej_^Jo-Q-Y`6EVMJTq`fp+&6_ax+~D4=K7N|f^4-w^SYMVLK}p;A_L>4b2dA2--q7P~D6ClEu2e(t25dU)"
    b"NUPi|8WIF=ZG_jGK7%Oj4c6f10Z*atqXEjLxN`_uK&@OK#CaNM+r+1X8b-A&@ly=pH%O%v=H(0klt1v2EEN-M7mQ0^OGLMfdPHwG"
    b"T-n$RozFf=6>j{3c<@Q@vW5Ik9Bl+_%?uBE+PqId<>Fter@QkUhz&pAx|&_A*lbMMAwn(!a~5qKNr-&p5Ex2o2ddeF_hj`n7a*JS"
    b"_r@zwS*Zxpi#Lf7o5)YP_dle&0$8Ju1C$fT3k=Sf*_U@6@tJ|8Q)a%`;{@ir9E{Dua06X6qAlZggQ`*bSmwNd7ueo<oiTqz3Nn=6"
    b"t3WnCp;w<o|5$-eojCRc55dJNfSU^xR133Z2&^37s!FZXi0U_R?HOWC=CSi!$U3kKy;U$SU$pErd6WGB!)M(leg2;rJ!aqoSO;{f"
    b"fw~tQ=6&Iq!1Fg@$#Aj2Oh5N*gDvE+a%R{fM<1aPyR6O@UtG+RTnFTFf<Zid#g6W{z7qDv9cA{%I1h>db1zUE3o?*~R@U-epxVy2"
    b"ghTnpKRu8{+oIHYxb7$KY}Z`Vx#<dPsT?J7&MQQ3$y8WR0Bl~j!5za%)H!MHhuS3AQL>{j*g>H@akeBP#>b-JgEtI_6~^5zhK;+V"
    b"%3kd{q_K*dPE+cNXk}Wp0F#Ic9*gOgn>aXWNox&6^1%9pv1f~(Hhrzt+i6q~%R$w<ngkz<a2X+0cAqy>`dA|~ZaQz$r?$N$zVGs3"
    b"iWmeU(Vm*5#PPKHLV-G=xksHn9F>^Xl}>+a^fs7qI<YM9;x{o2k8fQNz!^ka3wZ?Wgj1vgaEIOXJ$8$AO_*}jd!aXhr+)N27CC<O"
    b"DRjbEtHvWQGaZpz(~j*)h8!Xfa&WxLc~uvT-jKY%CGdJ(9{CP)%j4Egh;raWxsv_sEgU81@3hyia$UP59CU+-(J^I2quK>gV)tcf"
    b"*HPqhhqS4~if~zzIW09oE!VF2`N>X%P#QdDLb=`PT4lu@8gb;XiIcJ7hx{A3S7@3i8S?q+UdPQ3eyW3XyS4pS*h#zoRn{5(*Ro@h"
    b"k>6FxW3UmPiDCW;uE=Z1%y8*<p0lgOLaQoBPs2Y-xk43y%qJ$?FqM>-amfOI(I@i}#7rU4+TLD-H0oS*&Siw>!-u)1lbBm3*?)uK"
    b"0Q=NX-1++}qitivAFofnXT&it*0X8x3eCTpMMe>Y>j9bXInj0C@IMOpgpdOlcDay8`Ta(%NaZ#C{b=&kz;yqnwcW&+)6zsXXO|WH"
    b"jqBKb2!5PcL_Ow`44a@!NtZZED1D95mUe?e!5I3%_GJm83<Te-uQGFT)CP3|xXeN(e{FA3+LW=(33=r@=!>f!5I2#gSiY(eLEvpD"
    b"ptmP9ii*G`CVnt-8<DZXlt<+V(qygtj4mJ>xlh4x`0&Y+ZdzVTB>%G!%EhGA&o^dJ9A;3iB8;5JB_IA)QYd`#pxyv$id>4?z9;}3"
    b"nrg=U-KphqAy|&I-2<4Mtr{8y5N%byuaCcb>SBvLj`22)EaDXgq{)`@>DcI-=c*3xFN1D|H^0v+<V)dgp2a=tGQ0`3f#DIf-zpkH"
    b"CU`}+aGn82fN|&QX(4Buh8M?0R~I0)x-3Y?40n)>QXc+BzCZHKya{x<P!59T(})YG$5?Vy)ewPThrsJ$p=(=RXPh2)yAEuhxV&@d"
    b"m=b{DK<NXUi}BgotY}JS6!CqWnQmV~9gjbCxa;_^VqzAaw%}$iJl&h092*)N`?VIFx&mxvI#e!Zbf{7qI5>cHXJHiGnb$|B{W%rj"
    b"W1{vm$XJL~C{Rc)(+(&f8TlUm8>cnvhDf%qIw{2FL{<s7!?usbTPu>k4pRp{lnmsLYU7M?IE1P353;KBlLBl1hwVp0z!d$4puWJ2"
    b"ZEOVV^{*I^Av(9kg0Ud&+o_f)M<>a9T4NZ^<^J@?u?%!A=yD}1tdXuF@V0Zxo~^B^c!X=7;M05q?OYT|jn?OhDvh@)<gyU!z5ZL%"
    b"6D5ja3%~=Y5Ouq}e@KC-H_Vw*m^<NG8oUO5aIbq{wonlRh6PsUm7WN&|Ga6!M(WgU_DlankS3HCvawDv;xv@)y$hg{B_k8$^oj<g"
    b"_yhkYl%6l&ijmcRNjY|uIM-Y|$0(2}%i~Ml6pK5SeHz@LPk=wu3wDcV9PEV~<Yx`6;CS}t+k)%n1>+d}CkZhq1-1tA&qu*KQ@LiK"
    b"mQW$9_)<@TRi!g}7itfHx*J#9my{FU!dBTuU7*;cB};5FBnXx?2Vz3C8?4<_p-ndhmO%SuJ(;krD=XPnc-a8)`Jg|=buf#@$E($="
    b"zd+TRK$t|*viO9(Cbv@(C!(b$F+O|-EDt|PUJA-Wl9~+(pIN0OSRSfmg^S0>DVlMem!N8`-`Zshm?KgHCw?fk&XlfyP7WveLEN4e"
    b"EK3j{7h@<<Df-%144bQrDH=~2nzJ=YxkX+JX)3@8zfzn(ooU}VGOua0k}*eAC-LKErR6p`M12N!Ht+~kNXQxPDrE_27H;uHetp2x"
    b"%Dtp|p0d4SSoAelW<331ft0y%tLEN$^>oeY+sMZcuF1@D2&#9nQT1xiaV>LuC+arK;vJBBu;v6rtnTQKe@cx6c8qN9Mc11?6_ULp"
    b"nH@T!d398<aYLfkn>aDrNen2iaiD0T$uNuwtpqjv>~QnU%Xfc!-i(3iTSI1re+rTZcO_n&l>LAuezcYbWU+QdFrI6LtRb}#uoRH6"
    b"oNVb?raK+X4HEWfpP4Lg#?0Oo(OrMrq0!lusy!EV#VA2nH#O(5(SYgK*A;>3nwKYOQ;*WZzHXy(d%dEyJ9_qv(@rfr>&{B}rtTZz"
    b"_XmyiYW9-lSKdEL0u|htY<#<g5uOB=lqz|zAaR9HxKJO}rW7-`3mq#?$6FyX2}JQ_a>Z!28`%j-{AU9*UsW~Y7Cr|zXp`mRn=71y"
    b"#?ubLvU!j$tvePMG@zy(Mb!!7k{Vgwqsbm%MLP;|jqU6m5x)>W>s!1R+jL|QD((HhCQUkZ-qS-e!eA6dpifm`Lb}}6?-cav*SRd1"
    b"*Mq}6dcUTdj_n!l@F0Ld!a){Io=2jF&1q#2qdz)acj>(%@)mi^wc`KftX9hS4QKe-(X@Z=fxbz6WXcHKYcaY}`WBVb>ceK*S#tqu"
    b"#4zDOI)d!e98XfqF|XH(^!P(J#*Q=_zF5_HmMO#wf8r(g41EJtnwwXjaYY>tOI50b^%tOkBT^KJ%x|kA9B(U|AOQl*l%ICm(J4u="
    b"!YkN`6f+;hZx>v)oW&TJXtfi!@gW4@ZXdXE2xp_Vg>R4L$I4h!wwJrO@KsN4(I0ZdG>CvRCqx73p3zOw66d1`Rp3OyC*I{nBfm;3"
    b"(=`!@yxp)`OhdNu$`%Zy2Lr2sC}UWN@_Mv|%%I-dr;2160XWfXpF^K^td9B1@R|t8{eJVTb@+~$O=yq)JMZ8+asXaOi&KIlTBvtP"
    b"h{7(m6)%FiI0-UA*;5KWZm+AGL%ATCVPAjU7YnI}XxYsnF*F2cC)Yn(;}Y(X+@VRTYcw{nr)prZ#=FNz$5^1K*<w%QYIuzgdH7S("
    b"!vLs46j4n<p8aD%NH1)~c%J=r7|}^HA1C*VzY4hUUrm;Hnj7^z0(1(=6~5i|St6uPq$<%{UTuV*^XiXVYh@h&X=#91Q1}11KR(}o"
    b"X8m5Ayr!4!j!TwV@K(skj=#&fe`GI!OI}y^+{V1r`F{Y#o=;nRCU-H``c{L1IBW*isk-NBMdWV$r~2V1T~;&ah=I>iU5oJf90Imv"
    b"W(eaU^eTC@L$KBLU0x_daN0`KUHg_h`a`tF0}m>*O(L#I`AkHZ(_kQ2R&pC)T;lnd!jv_!oXRIfTmb9Q2RIOmVsnuQc1Y~pS}6Hv"
    b"QT8`w8R3w4*|lzr?G9{d10oubhGR5!G-RVPYX4c_Obte3#%D4eQeiir{%lZ%_I*uBHJvU5zK-Pp4D(=l>ky^_4~@WBS3t?Tw|k)("
    b"Eq(Y1Zo>&|AYs0YIQHNmL#=DiH&Df8qLxw_F^Ej+gwLPZ$^$~P$epD2F{uZ;cWc1ZweLo-m$JQ6Pr0b#$2SfJZ($Z{%2~Adk*DU3"
    b"3KpJDPy3<89!0)Zhw`I$YIQVeDfru|=;t??iQ)MFD>2^q(Joy8HT0tX5Ph>7|3u;C$>8$vM_Q1bux1$~j)zAnH9E-E&2_`UYXCML"
    b"{3U|C>YF65zM=<ZreC;36JbZ1V}I~0TkyAhR?}L2U?cCr=^B(OBRRn7%Cw&Z^J;q}Cq7wdHz=vUfru?ME`Y(<ze?8Ga6X3FYDzv3"
    b"=@sKcl;F<>a!YBE^FHp`2;^IibM)>&E%too>=PAsT+ZkLSbU2@&nshi*Pds6zgLNKEcWXgJwg5YB<vK94d!wbCi?ENlM@)iqCp<t"
    b"wPYx0zbnpwVyxH%V?MpFo6u1|tPrWjo)BT5)6hf_UK>p1?+l3ot21qvs5@6i@`^k%w^=!4*_+v)+Sh^m!AdD^Svyyf_c7<dGsugY"
    b"R=K@fbuP>P&4>WyU>I2WY<7hTP$x!}5PiP3eSRZ{<=nge#Gf7#+EB``6ou<FEJz=gC$M{3<i@2%;Pp8{JQ^+A|8s=E0vHTMn5v%h"
    b"UfRCG-v<0qR;Jr5wN1ZH?3$_CT57{cLVul&TUtl-UD@si9BptPdd-h#!hE}M;9fK4_Ev(Ji4gG?9y@w0!b9<;5eGLuDOP4MaXMuI"
    b"eZe*;LRKlfq$Wf;C-h~DSbf?NTS6?cu^Dy0H5A_x!Ln^K2b(T!C>(g#)ewGRf#gp8>qZp1Uyrz*^~5~m(r?Ya&#Hku)~zV9d(dUv"
    b"l8%JH|9p<Ungpb-j%-wDNw=&D@u#LXWES(U0(#n5N#!-YzF(xTpDs-fkW9<CsZQ1*=b{TdhZ&N0nfCB9XVQ~MMLn7oST}q)e-udD"
    b"(LFCCfU2)>0@4+3`rk84NN68x8?*(%BfF)ajO_WYP6{d|uIwrMWF)OjP7KggsY%Pfjscm=Z{J#}0)xPd)-BqMWq+j8?xiw~db0$`"
    b"Gxw)Gbj)5=5J!}xusP^}*<ffzH{Y&@GD`m^2_5>Nvq2XC8ZsG^x?{+mMtGqee-^D<`xrFF0dXw?bcBn8KQTN>3i2cqEkSF0)7zjj"
    b"j->giHfV}LJ?lRlop0bOF0A97$`2h*`!eS9Y1dzvL*Y$+G5?7+3rw<bSK?2cn%e^waF8^UjI|)Va8?{vYm0aA5M`6hKo)*rl%Zue"
    b"!5Fuh@8i(DR7nU*{DI>#SnA^NPSE4E_h~oS*iv$epzkd2G}Y@WFMq!^M_aFuWp~R)5&=C)26pe~6Q?Cvr8i2zk|Od43kk01%O_bD"
    b"(rGw<GoBiuZe{45xJJ2;FQ~f!aM~T?Si^b!QNqL|7*&>jaV>HPnT#xVmC-MdOa2#b;}}wLMS!!j22TSRq<DY&zYC2h=7Ws)=pnqw"
    b"1H3DUQUU+-!4T)Qdi0pp9NuE=DYsiI(+&8OP3Pq=z{*$w2BwaCUoMNmEa!Z$W5p%CX`_%y<X&h@jJX4NE8FL~NbqM}Tu9k_!0Sd)"
    b"%)TITXfEN$H$S8sr_Qt*$$}>Kd-!FE@JMD(9_I_)JCNl0<_ub>(#JamXW>QopO3@-j}92lvu9JI;z;oeR&&15JSd#M)IO;E`+VAY"
    b"yt?SftX27{jdxv|@Z>GrQ~?jG(#&qbj?HPriCzz?2^wUA9iIb$15thoT0vyEd8fZlYvCG)Z7nm?clAVRiJu{xryIttNTr#UD@QQB"
    b"xAuImjDUpVqty58lJ~0e2wvuZq~C*Tx^vnQNS?qCEww_p2x_aS@d7@S43@6u4({1DT%u(;N!JX>mGSD@k>bs**QXG|Rzt_kf0wsS"
    b"Wf04hxnHMn;P=S`Hi3VREn2x)BF*zfe)qp3O}p=Rrw&cXLelv68km!{R2W{LNRs+eG%Vs=YwjF|uu|oj7Gu?)&0a=sv37i@uRW(`"
    b"xF+~E2L5z)4hCkEQ(WCc=|Oz?^hEBF1fvB_n`-%D*xdeTZZ(%;^6&;P|2VRKKzy>vP>^ntBOM(-F}F*f-GyE<r22h<@ISlaTilM0"
    b"kfClRTyRZ1{q!V57je8-90OVxH}Sf&3zt)uVLVuzvoLG15$f8xLa_2kWW^<-1_LL}O98haQu+=i@=or%rbK0Quaz!S(oM>JcN9&A"
    b"(t~WGWx(&kGGS6cRS;upA_VxY5$3Z0z20>v0%Yi@K{d^;C87|`OWxC;1~6!&;EGWu<wR76ycCX05cCm&Ef_%R@k-v^u;ExLVNP`t"
    b"8GcOA&J7Y^6C_;Alz~X1Pkohy`JHGR9_9Mqrt~+83HI1|o^`#VOP-&J-_o0yDKWcdgG}AN61TWgMN@{OI<=urHq0zufEZ1EQS!n-"
    b"Qwf0jrB?FPsSuN@!s~ZToZioy;%#EkpIwg$7>Mq<7i<|=tVl!?-e|W3T#WRdHTy(Kf<hr~3X^2*2NZV}ZP1$tdFhJRuV^S?>5=(Y"
    b"8fWWa_xdok>9rkjvV(m9KVnMuQ?KunRxBO(FtGO>dMu>niYI%7_Zk?`>*7q%BsPUd9c}%}so0Xu77V5*=th@PiodxWffq*qH}jm;"
    b"&4J&5YO};|e<_;??WEmLxgJoQ&X&KgaNl+GBOYQ&f12p_m1&EWNm~$MYy#={jg4pkX%md^<kiNZKDS?(sGBsx_Aww^g3&FH^^8<P"
    b"Wsvv!ZIq+y4s~QFHJMz7!rd&Nu=Xb{CUBSWGw%$9P=HC-G?j@_LUsLmvxw+e0q5Eup!#?>s#$k`Bb(s`!~GQW%Vm{m=T-;AHgN&x"
    b"ne-t4W3rcJqY2L)K+LP2+a#Uj4PD(O(Z{l3fNyo`yPI2OcggnOJsnYdFj}6%<z`9!$9zdPm3;%SpBxQcFIc8dyI%{Ls>kCmyjWbg"
    b"vFMqYlp1#^QXF3;PPvBMOW296mO}#RL@edlt29+=TizuBWS|bB*#LzaLht?n`mn1BwtTwc!1_h!ydPwSHW+_Ccjf#Km(4KXc$Jc!"
    b"ZqXC=H6lY_DF+y1!2!6<rY6TM%0Y8r6)^GJrqNeST+7#zhYzLHZYg+$&t(5->^#*^o{FQl*<mlK1&i=Zzf7cRc@WKm-!@eN+qf}x"
    b"uh;_3bW9=)Y6M0QUOYj>rLF8tU2}<QHe}+geJU|)2q5}=(JIE6r~l0*R06XSdx6Q}@B-gQGp~X)(#9!~<?vL!QpAyuxbf|RSjYk6"
    b"`ihK03vzj(D{QLd={pAi#FEyjW9je%>AC7vq_*2)A{5?#Pr@@z&=nv(m#kUgff%*X%L`kw)a168a@nISbfDTY_>Z$hds62auIkGH"
    b"H^@8eb6(Gv6A{YNIWV72?@m-gl_??wsM30}qvLKLdPl}LPqu%QPv`=944%nMMt&GZmf`A_;4$iUHI!(6?3%64)!wTJs+wZe8rFG?"
    b"q3Bg<(GmUMK!5FusUYXrIy2+rHewg#MNt#><Y|`9W(s3BM%n%!L>uuVH@b(&y-hEeK_u~Vl|F0Pc7q9&aS|kkxcOo0GN9mYb7tnd"
    b"_VuL==UBzFFyB#8qo+Ns7@rzW+Wy9vAb9omMPhe^(%fAQgyToLypf>4m0J9khk7oMI|ZYRAoQ8iSA5wHV(0jDx5S>x*(ue5t}f}L"
    b"PUW*U@zEZ3C{lqTBO&rMC~6s(tY=nP{pi$cmRKcs-C15wFU6}lROE&oyisok0kG5E)Eu<#xF+tpuMKUM$b_-7p`*89mcYqg3L+CK"
    b"`%;?jP3{3IrT@ua<07U;oG4vHX+J|pNH;$a%j*2eQNScAKNbRmEyY)T2}B!;T!|b|Ae$f{Ws81HKKz2EH0EzlqvT=_>@F#lME~N}"
    b"w5B}oRui-dyZYuVqF9egQKu_0-)oiYE=t$tJbaHTsC@p|REpmZAXx@!`=gpcfYUjUWo3aev}J+2M2G_9A_=c5q->KJo(ocZ2HwJd"
    b"U;v9OS8~)}>AhKs0yH*9Gp3JMt<q3)9Xw4zW8UkiF<<+E-$`vSdilINHaf1HHBfnBnf&Fhq)41?ON7jTpxCeZXRBegi0$WBkm-<U"
    b"B-l&~mAouK)OtZoq0I|x9V;0_qm(o|4jQRR#mDu$civ`p#<dfG!sEYXV7l`o+-^?zl?ZaP`TKX#+zKVTJH(M7XR_swE5aMBAFE*V"
    b"m_RLLUl+yRC3OXP5E&Gd;nj+(=IlBH0hf%Zl8fn&)gCx3n*#ROf?&m%jo+xb`4eU>ByfC_`=m6@k*BGWc|1Hlpi89<tnM1COabD1"
    b"(-J&L-EB}V#j>`XVHazItKebKY#Sor(31(EH?2B-W*$cn*$wh~LaIMCEsEQD=KNnoU%O`mfV@yUS=hbh5Z7<o4ozgNUB71NAMr*`"
    b"A7Eve@76Ozlalh3vRqvDM(IFU5_U8mY&Zw!qczf`OUs;{8u)QI^=mF{210Xg3wmz5!yYUp&L8aT@a;&L2M!X#{itdn&y%sR=82W0"
    b"EqIB>g<TZ_c*i9=x#BpPPLV77SznDO_cFK6fp<`Y<j~9PA#XJrQSbzf>JNcPGjp$OBw&2z$tEsEe#NOs1cSroP1_mXftyg1%w=(#"
    b"ob(lg5wS@5he2X~jj9@4Va!d0*5|wpYmOoRfl4AzTAg&8&ZdTWc_d}f%tiX|9Fge_m`j5^Ba!_nD1tKx!#BKSy2N!gtHQ8?$21kL"
    b"4s%y=0nZ^uqxxrNylqzjqE$p@V>(D;UyrquL-8E45EnC(YQAANIcaN9Fj~9n{Zk_c36K7_({TGlO0SqrC=P`WyTmit4|l39kyQ-D"
    b"Q#|5dUNy!}>Pz1Oj9+#P9rWIr6aax|i|G6*`co&Xa$c}bk|DjmOU3K854#;b(YhWnAD56q{-&ZGqE`1&3Bk{@^`d6dLHt8glkz1I"
    b"NWb;|9(GD%9!a+ETAh2p-vEPWYUkc5oD36zi$X-maoRz0rhLztlnA%x-S+I|$q|+bv#f#s)=J$G>HCI!K^#2zfOTLp{0o<{6={xL"
    b"gqjQE*~%uIe-4LUL3%2iKI7RiQ1SQ#x&wKH?A!7qWsxX*t{<iwt@pv8i?eW{(qEX^%wE(bp*c23lKbHuXA^s(o<W3N61rlYH#2+%"
    b";dq-OhvPWh%FCwz$X&7cC<yoDq*OV9CBw=mDK?<c4K%7iU$)J#Kp?r}gyE_T3<}aB@QY`xok1e5#fA=yKe2psJBFE{)rCe%o#%i|"
    b"RJ;_`v=F`$v1_${JBhsU+{(Mq|GCNYr+nRxXIO0}RQ+?r9lqao3$!Rrp)hWiYf#irUSKk3FYat7OoT<&Jc+){CJBmh(jGZnw~@$*"
    b"GbjCE<`FNpVq4!y*Wf{8>W1$Es$>s)<VXAO*+D!A1JDs?8|6u$GZy?3_!#%Bba;3k7fL_BFucaVD2_cW)oYUogTZ7+w&MYK?Ji@v"
    b"nt&E=g!a=*L1$z)p-E?@OOMH+vmvDkWA7mJX-ev|b=W39bKNxH?YtCauF_hJ<e2-pMgo2}P&+C{r5Y@}p@>Axj&<5wLFwEhAQ+cm"
    b"6aI6UhaE}ZkM9#t)qA=PDe+Fbe7Dh)3UDK?hHSIFu0h?eKvAlbt<KEdU{S%><|m9^(uVIJ)ZN3~WalX45A@uOYsrvz+iN$K&lQQs"
    b"M5*_~e_QoRhm2#wz405{tt@prCoDcFBD=LBR)IdaeUI`0v241-eocM#K<A=H;upIUEo?9uh!}b>MGuy$49bD+X+1$dlD7NRhV0>X"
    b"XMD~=KX!&IR2o73$^PQf8CGFZ9U6Ds4v0n!<8WGdi-bI3<rY@vFu9C5M)V0V2OmGjdaqu_w$d}q)6Az1^qEZe%n4e|SB;DGB}z_0"
    b"83#H$ZdCTi<kt4>5XI7VTH8ay;-7UI{}_x!tkvDkF=aq!buj{;@=&{1+Ld~2qn8unVSHdTuBS&vk1To0M}MTx+mAUm^#&mbH&;C("
    b"_~mnRQ^rQW7_OWl_=%wDL=T1EV^e2UdBrayE07?XcIwwD_ac*bXsiLH!wK+M)gUg7)g;5x1oT6jcMBt<l<c(VioLzPvoO*k1U;Mt"
    b"CZSkYgQnwMP-i0q6GWnrVv;7{{l?ldU~N&n6r{w0e*FCVncj0)hz!hve(W;}l^GuS$;xK$@0TsafxXQzaZPj6t>lMk!P$nCWY17L"
    b"OSlF}eAy<|Zb;4p7U#e^uL+T|X7L4hFi%1BgvUIo6|7?_<)X*Fz|&|q#_Rdt^a9nXS`fL@A$3d(aa;{JSsNYjy;Ic}njemB_c;&l"
    b"gui`dE16q|2Utjl<<Fj+qiG11lOH}hQ_yBvw|wVtsoZAa*D=Ln>OFq&COOCiF)N8{IELZN@mS!Xr?kMiFE3zYlNs^8(HGB$jpu{q"
    b"jdPfccs;?~Sh^3Tut^f&h{@#!7Pa4HbFGG(CmueW<L^ZpPgRkmqgRp$Pll5o*7sEqC*xM-)|`(SrMKQF`q_3jpdPM6M^P=>c*4}8"
    b"wEnuGustaZ%mxPO<iCpP^?vIBcl71nnjkk*FiZoF)t!`?$@6?*-u7+WZ6(Sd^oJrT_D&_>Mtb^hQ`6=>nbB%UX}1ei>+$8Di&^au"
    b"FBE9$NwX$d1Fah(cU_OTcA|~&xwMD@nr?;w<!}}&QiJ1t@LVfYC7Lol8E(-;=Sn2c*DbcXjUiRrZWxgwpjRF+EcUp+QfKGSeCk=k"
    b"9h5{h?AlLf+3=X_P&IB{b=C&|1&pV-Xhh-ECjP_24&7JD7P7D>X@OD@!Aj!dKHA!8uqAh*36<Hbz!Y;1dfG$SstK$OvAx>j<@XyW"
    b"`7<!cm7`ij)O^%nT)%uclQ%Ew0Qe=ACmI=2p!zphHGmmVQBXu_@OHlibf>1&K)5Cc1-Z1ex01j~2P=~Nt+p27r_*Gw(sn}L;avn("
    b"zW)E0`e4Jv<wXz)3TG7A7`2p>q=xq%{07z{gSNiOlrn`ue>mVm+Fb8d60+p^=X4jTg5A)RTUg|{4E+lQUQ<`ZKMj6(g4lz%F#2dC"
    b"FteJjz|n0?w3b!xqxYM%qq}g+cy%^m#){Bn@DUbI{*Z^ht1K>9>(VLB4|q5#pOIzP3tqr4nVcwR4zpj&26rl0^sGI}mgsg3)7?IM"
    b"(08m4kcZLAu79-@wbFQ9o&zxm@PXm6x`Z91kMT30&SWfsYLEEG-SwpEcyr(BZ^$-P)>1BMT|EA?gA&pWFQaGQtnWfcL1zom*Q*+@"
    b"6kA+S1a8h4VvjiPUE`a2EQJIDaAisQq6o24V7+^&RLGnZCB`+&=gggcMO;rAjxKfGbLQW*Uu`a?^Wl^X+}t=l<n7fMy_q<c&Cr;z"
    b"AsS>lfxO@d)Tk2Z1g*K@yry&wNdi}JMJy5?_EWt_o>+V=TTtn>7lyRI^1RSDu~#|@FQ$llNBDo0$#h+jO90G&(tTAZDi&DG2p%jj"
    b"z!@GXK=<kbLwzV_1>JI@LJBZxkV=<DI?vp69yrrs5kPZE4CIKk5bgVj0+TQlN*UW&Ewei`4UuWQ_c;{AgfD&()=OQk_V6U`IOf&?"
    b"s1u@o*o3t&iI=!kkBeQ!!~aY(L}Iy03KU^_FNS07liRQPR$~~OshqGC8Ro-2N8YU(a+1Ng^ld7r_o*Y_H?U8i!DvXwE6NxSw6GXE"
    b"gjuE-{Z8YbO{+S!IRzFfBC6@&TlGz4<kfd0GC!MlVibeVf496fRFewBEe%idg>4^#sB5MfAc&{;B<GPDm@{A`K1r&J&OSgC?@Njl"
    b"Llop-y-pL0(*|NXX%xIq6pv*x<7oAZyaP-DPvOnu43~CYzBs=`<HNJ4#D^`z+_!Isnc^ytbY0J|!VxO@be8P_A>io+gE>ekVirHI"
    b"q{0Lu&ibp<zgjN}V2R1oKJjN*v<HP)cAi{y&f7HES!^%`b#4wjbGL6w6bosoM<<>29pc?3XRp(E*UPKR!bFb58gqZ*RkFWf*xLXH"
    b"rn)_*vaPhEbK<+EA5{dW1_?3^T6vF!)n20@)~bdBC>(G(EIzt6&m@FYHEY&T;^&E;TVQ9OnYOgRUfvcB?C0r6*5GY|Ru)V^gihn6"
    b"V4PR%ptK7g^YgkNn>ZU2Pjw_^poaTYybwS~lmXJMafRwY*Wc3%9^2~>)Ty@Q9=sdQ`k{3^jX?jRR8~CPnj+I{J5+l0!cf5hId+>y"
    b"0RF#wxK8KAX1^6l11Gzuzq~!9vyin1#MzVg<8naf^##ea*=>ZaNp;7_X}$Hb8|a750PgJ@v_-!e?TI17`|G@4JYwH~ZC5-_(0;Cw"
    b"ky?YV#&MIyD|sGZQo(q-1ju>aqCrmF%?R`rxVObqbwqziO6dpk_VorpY;>5JrG(0I;jL;pYI?Z8enj$=gTtv$H*HlNk*riZttuOe"
    b"62>f^l=C(3tWP0UF%RlSpYU79K_*wJ@7M0-<e%g<;+RC6BR|Q7@B4nybK8PH-n7}q%4MSLn2B~J(JqSzcYWor?aKxZ?(k@EHbg&F"
    b"LJ&h7pq6w%;P2bPQOLywl`$$Fs{<53m5v}oszEGM2V|3-Zm+cAR9$fx=Ruo$WYbZT7PHmF!vRuucdpKQxwJ<7TT6X-YwVeIDIy{Y"
    b"eO~{4sG~mkVdnT{nViGBP;WKd13d^;fGL36+?X_+9^Oln@F#P6e0oTan^dR~s%5}-@2t}ZJ!N$oOX9)c$ei_iH}nHWy#>I0(Ii9@"
    b"p^)U6?^AOl|JXf-G7`r<x$;SdQxwV$Ri_YARoDVq=!kuB^2E@c42ZyH2x^DZ#PGDtc=e1x^Ttu}X-%&6L#qL2-jGp`O={#2kL3Yf"
    b"@h69s=VJoM+Ku00*_CUBuv1{w4)ze?)}pCx5Lb|61hP6wGk11iK@v-QuT9=n%D)cN$KQJ)AEi8UK4XPGuE?=w=&SiWni{gDsgiOg"
    b"U21-zO6i_ehV@qSp6@L0MGq8Dr&}1e<lPK?7>^u2s%WS=m+PN*BKOFCrKV?sH8?d~>5{p#N|k>=jO!nJp(+e$k}tjnW=&<FA~j6j"
    b"@36WK&m)jl>ll2;%Pe(3wT2}4tG5(!K*=}pNPIzIh8HqsZk?)l;g9(c#YkwOT(o<`x8S;z*CNPLRyOTdQFkyck>g>mS>eGJyR1qJ"
    b"W13N!#>|TQOxd@ub2Ky8>aNB0IPc_0Y-z>UVY1@5x$zq2EJOY&d51Mbr(v@*?W<3}`Mhx?-$yjUKrkF8j&|v&t_s%BN4I^<0x5ub"
    b"HFyUH!v|0s{&O#_&E-oq37*FUGVCSJcPJ*EBOdO0>4K-<wA0dhlG>hnvYqQ!2>xaL&s8L~<6}m2<MZUz{9Tdq#CbL_Yo6pZnEeT9"
    b"Hnxor4zTj7feXTdqZpEDN}WUq>s!um6Q{!U&nQZgbYO9PA@NK(q@iwS>+gD4DvV;nDd@SYU6WU_UnU+TH#Rp1aERMm*X;+EN62~k"
    b"P}oIkZbX7sqCQe%MNx)22Rv+EXX7S%QvMk{f{@<R2<vx^Bs3}2FnDK0co6}@nYNQxS-$n0t2oFm-HrY*uw%(k(DULq4kV0AzDiZS"
    b"Ey)Jh^_|H{+L1s;xM+&`+O9lW%p5~b#bLFZ5LfZA!oKMx`D2-v7xio5IN>QjGK+mrmzU(HMiM&~Iz$t>(-933UjSj)LTGqfP#kVX"
    b"@4ckxk-)KTIV+Nv(%E}UrpjH&K`^jJyN8l^qMED=RLv;%JWgDeDyAPFePp2U_;}4;j@d2_RE(0@c%p}^!4mQQ3Gp#+_wwK^CfHyF"
    b"7Hcy!d$fn2E^VRDjHyU}qi%WIB#Xb1qA_X%;r?xwr1U0ij{w(PH_*8gqsycl4nQ-eI#7+j?J?v%vRDu-O5X?uJK4UN#t+9qClu5M"
    b"2-FjZwDJ~{74c1!3=tDdu$g!&$ED-vv(gM;bbhkg099G0!3k;`bN|<85tpEa2O?L=BbpR74t%35h*IEdWcm%whyyVs1d-8VGUCN^"
    b"-c5#PIvNVU`Zgr6<xQ(Q>3m=IyW^y&42QGqu~XWwY0W08da;+PctRUq<u$KP!Se|;sWHHt3Sk3sJ?cKZj?8FTzmoR>znEHlNt*@!"
    b"Dkt~9m$Kh;AEuVQvUsec7ol3u$s-0}DLD`Z@!VZM^g5;!njY>k-I2B)RZ!ialUzCyrs70ZVj0Fi3guQdD-dX(O#D)<3Nre=Z01oX"
    b"%Q^??*qrFyIBER{l!bJw2jww7Q60<PEV>jpSod)32~hVH`>i=yQQ+GaPt{kdfmBp88C9g(dh8dOZ0Q{`$@k=26p?KL2Wu%M3n#_y"
    b"89R|Gh<lp^45!#PRPL2tIT^zFRM!{j$`faOco?^%Xf1-1#(tUV(6u~$Q>X{?PG(B>b~tC-g7Er_?qWhqUV|$|VJl4Q^~l3W|4OW_"
    b"@OHY)XB{NuHFYXHf?le_%ZZ&se4lOj-l`j!A<JGtwS3Zas8`E#ThmqfZ;FFPj7CsKq-a>q2*8K63ZD;W@g&Ylt`Dwnm9kW@EGrvL"
    b"4E^ByjQz}U$1bu7zih5#Y;T9uP?%6_Sv<T9Z={%@BN{MMo(N>-6H}`AQKH;#lP?wknv<~_rRS5(XQ^|mB#+b>{1vHKlLRA^$Cw`+"
    b"c|$dUm`q!xz0XT$KwyqtAx4C*mAP8=L!?C}r&<NliycWOx1whN9;_+)P0II00>PcA$y}x100W=ZshfJwcZrbkF*E+q0D=md6w*%@"
    b"p!2`bhA9UuchGsSNinqOpOMc|6vL-?=fP$R_ww8Bv4@<);v|P5(}M0t^Mxl@m#(+BymwTdXo11>2VFEGe6o9~edClvCO$a_+FkI+"
    b">sv6Rzj|LHN6P4f9Y*@I6n`A0*@~6r1D~ljbY5s?I}6>XEl&;CZM?>??%FEqzq}dMDP^wR5383+U15?^@k*&v(u1*QKF5EDB3w#9"
    b"QA)|c8BUw{anVf+7dV?*^PnC<4BrY;SQ<NQSQi^Zyc9G<w=#;%^cHU{+cNJO80v<nXtJ260e&@^{fivY3!=TI{>J20WzEasE!)YS"
    b"iX8%?4oESmL*0ND5ko*}!El_!^E9Peyl>0ZjQ}xfcl65kbGRnz^)cYK7cHC`9+<=<bTH6CCI7ppuEyW6!E5W__rlB&FME15;Q+5e"
    b"&@DS2&DaLw>l3;F;4Cg$*RWnh)49S4{P?$=IM2pkuQn6TbaH4QgZ3vKhM0_<k!CY<*f5ol-E<_m91A^SF5k!F`%ZUfi5MbCcVPi$"
    b"HRPA4o8eEAMl>=&{$%N@INsM!?&FM!8&O#L%E78m46vG%3>()d|3lW((e0OMdjox=GwG9^Cf>x&6Z30hurO|3%GAp~$lZisrdhFl"
    b"8D*elbSN2GwN{ejUvWE`V4FvKFY9R(-_60lXiCZ{jz<)qCtH<nwRge(+$7glYaR_yHxo3aEPnZW-`n7c%;1W0M-RDa>WM}%4*5cX"
    b"gIV-OAK-R2(3*JawH(^`Be2zRKWrMr2t<!vlRjX{AAN~!eYu5<L=b&-59MWBru*Nh#<;wM4zBY?xRAmv>ibs5&7b){SU5T|^9xL-"
    b"4E$mYfHxjxg@6@IQV!^Ognf=xplhl_k7zN~3TvxByH;f>0XW*Z)^Z!4SvF9X^Od+I8P>5BJ7yesd(!}vJ>1H_M2b$!`5PJymDue2"
    b"Hf96=CKyMlZ4ni|&iH5E957Q+Z=6ChC8>ojz^|Riw1pwx2DtmjquJ9%Igu+th5BNO&y6}0A1p{l6o}nds(~;1HdalfY6EVW;zJ<j"
    b"?yS@gq($u4rLGEoIu_CqTN1H%i{2k|R)Wp@v0JsRL*YI6nkJETV-_`frb9`{^aoEXGSOkCBzEX1z#|!?K${Wdf<D77`uI~W^><08"
    b"2n&xA`t?LwRYC?1>1~h4vDEdEAPyK)R-NW<WHg_I{5`NrXs|CpuC2KU*P_O^nkDLfMe>g9Z6Q3ChugDTO~V090_Hh7FNH=H(j7l5"
    b"D4Z#n1OGxEt`j7J+L`p?EByUsoST~nWSy@;Fy|ISk563&*5S|bO$o=)AZs~_joHi-`Sgn(tAi#_xH<Ura8-A|fUuo`186QK7>G6x"
    b"FyMuIL<H-ru+vP5k7qnWGme5R;jKLu7x9r1TY3JJz!IU(ZdO6PIgV<O68H%gTKH$wMgEwcx^LTs@=)*-*nU223PNPoso+xR;R%hC"
    b"htdw*uOrPt^XG@Azmq-AR&r#Bkjv6J6NzkFge-!^&Ui8tqP6c-BWB6>qj#L^p4M)&(y(}1Tcb&G6gAbwwuJzA0}`E8B)2CUla$ss"
    b"XI)FHF|q;pIsn|M^t5V}TR@kg@<&n9xe=z5ITY!Ab%|lIHz)M-YE!#D`P(@N%I*St<)tY8`vHM&Yh~-75SjCXpfD0>`u*D$3#F<R"
    b"_l`<Mv*P?HN9v08KmF!v%=5h`b-$tSD<3yu^Eo!yb6HrFs_8PtF-*$u^5@8AuERf9Ve(!P^U8GQo--RK0c1)WLi?j7$94rzX^&Z}"
    b"E~3_UxVdH|hz#@m=rO1yi<#T=QgrNAm0iOqgzz0gbbA!HlZ{;SX{dyPAMv#qYG0k`0Bv)z{~<bx5S+4rHAW!9km!##iH&EvEARB5"
    b"Y7|Ax5~mw?6j6yNYx7);Qz;E#LBC~Rl`f2Yd7{B>@4oWZ;DLXu9HvwdSg-@iqef7?Y}_j7{6Z&+kkE#8%`}O1CLm)g8-fR6{q*BR"
    b"?;z=bro#W2+Peel!-(gFFQyH^54~4wwWVyf<j_&#TG(lH)Tx!YHDfz<DYXU|ac`l07RWEP0H>})!eK>~y40TcoVZ>h+cVmz9BfcR"
    b"BqD->FG+STnNrM$^m>X4mi$uw&@333Xtj=i?^nQ$Ui~WiR;Atbof-}W+P?-S#+LNM8lnTL7Y53hJzt93co}1bb13X9caSCDr6{hF"
    b"T!b<g$~2)59LcTW^tZbKE%y<SBsOu==rChwcLiblv)@FateH5F7aBkEZGo>3{KU>F4~=DpMn{TmkD(=^lzNg|De7LytAF=0uaSve"
    b"$B{^`Qd^iNCYhns>%h5QeP*TIZm9cAo`n*Klr{xPn#PDFi$AIf#CGgK?raeKyjeygivwO+vbjD1$2HVazBC7(CBeJE?QmlVowUoj"
    b"s$I+gl)*aX$TybjQTrFXs6_j?YyXzQ5xhI26xV+QFPHR;M=YAbO;`$57&#-p$Sr`r$ydd8ZCfr{0(+c!WoAsNURD6q19~KTu=uzU"
    b"c*Zhkj*ZC}!B@VcNhS#Pwq!m#9S&#Ru2YSJds<L6rv5AL7&4h%>ciY?$S?o>30&&;w^sWOm1kIuwT-Kzq?S*_Ul0M{X4^*kUWlmM"
    b"P!MP-5bC3_J+d8fjy{!*L<i3J^$vIkA-n-D`syNP7!J-{PPTwwRa$Dca^gbB$$eY`VUZGSa}x4lR9`SIFp|ZEJzOB`BBSQ@9LsL~"
    b"o(BaO=@f}{S_$u1Yf^;?<@QyXWa4(&dP<A3d#k0n7l>tIn#6-UUrxtVz1sG!lcz#0x8bPQPA}LlKp^O%d~)twej8bI8m3u-5wL%X"
    b"wU_GNafjaGDVfTFDekvx2E0s<=O5SQU`WMV|4HJ*-p0aWwrk1u(f)7uJV*;cmN07`J&e3w?gV;dLbO~{9u`ENW_pCBvFXL#1Zj8-"
    b"KE@BW&e%9Sy^;Fnyk+hRQ8(!bUBd=j(>c2Q%bgeRwil+Fzc<J!gC-{~sMFrCrrzYf$DgTU_%s6HTa!FI5JML^h7sed!z405oJzQO"
    b"lR9U)14m5k0=w{VC7=H*Y~0QvG@w9=Q`2$NV`t!^>H&^zfz3y>*tC()lFrlaaJ<dWcXd|=p6<cCcTW%<>0+;Zc`)=+q+X;ksOxOv"
    b"=7Su#7B|5{`tih`<N8;)8OICO{Vlj47?GjE>!BhRPc6G%L<VOlby2gkrn;?kGv?+iP*%R4JABcTO725vDd!=BPl1qJNIWmQVQoAM"
    b"7b`^-3|{1d%>7yWhcsk3yKU4UpA!6E0GI<6zqI4fNR%Wi<jb0kY_z6#Me<>^9kNC4Bdvi=-rI8_8Jh?Wq?eRt(*ai|LhZM>z|-ED"
    b"O6RJ|0Kw*>aDNZ9ZYU37Zu4i&INmBr<*RbsKAiw&f{BcCnyyLk$HvvMEu|ib(Lw?SRTEZE8$&Rz9qzd(4puz0_t5wQ2in^`M|~zx"
    b"0zA$9+8lZT(=1&*l4u+-fnD7JQ_J;-X*5BrTUg&ry$6^ZNTGyTDER`o&3gN@8v#;fyAc|o{cyR=9=ChN&Pn8xWxqe_A(*0xQ^}A}"
    b"K}g}w+@f<^=b0!%at4xxH3fDOf8!yd^ZL{hN&!BH|DR=>na2GdLp8CptCsGiJM)lX*&h(aV9f+(nEg1-#HrhD;6DG!F5hovH{O*O"
    b"i;v@gX`R@JhgwrsYc5$<1VubWH{gtBc=O_%=d>YGd5o-y6<IF*E}!b&^9JhR8(~5KvVce%DxVQyPM;^!wv7E1gok3_^wtB;Y*suL"
    b"x$Cz37JHYB5GiCkmG-|=rU=)k5lobo&e0`z@i)OHc75GJUF!dZQ8>^hHnO(bkXg1OwSno$v@)**wfHDQu`e1fCylI?SAnZACIPx0"
    b"FMvR^{Bd0-44ET_C8YqQc`aK9*59$_8)A3n`(8xO%ykk(l=4#R>&nAa7Qf+@0v$gCtXq1vY!Z*9S+sQN8#)V9P?NCUi;XaTlH@15"
    b"OA_aCnrhAA03w7lGxK(@#ZH^_qiQYLjW}{~tz_>sN$Bcor{lG`TL&3t5IPH@^ZIzSyBmpHm2+t%^*dG~Z-|o|tGtj1#u)IFkN$S6"
    b"o7FZ1Vbwk_vf6^%;?4kO?fz{*y1#Y>e()gnbdYK1;!gE6ECd&8;w5>rY-dt5uKdueF@_?+;r`n%KgyH)?)P!j4R`cFni5g3>gwhD"
    b"cW(30kxXA%AJm(2B8(NhL0(NOHt-=59OMFVz~LQED4wWslQAv4s6S%ZyrbSp(VUo=Yv9JT&tbTqx6q8d=8xkF5^G>-3NPEH2^TvB"
    b"N473k6M65_i>A6EBXR9V6r?LHi6cWa?NRpnWSvz5f~F_*YaO=P^uhrDQ@wSppL&f5nh>C)qo_~=apnWnCP2Izj0beFCcI^P+wP*K"
    b"Hp+*Z=ZgmCo@;7xkFk+$ue=sQ&!pu2C|10&{&bl*ceAL`=1(rQHCn0Hfxmi-qw{k;mj4O<N#?qcwT$F+N&5twX<NmSX6&wPJ%J)6"
    b"27|9%2>Ck|RV2ijjYiXT;2oK~zd1~|<=Dbb2D&v>Hn#=V_9glY_CA62C-P%%ixB60_3no}OK|<_=)xxd*UBHYy3DdZrp~ev6|)&}"
    b"+U5KdW&GL{;{m14Quqpcd#$F8CvTeKC9yUR%ya)rr%$dg<_RPM`P33>!VvF(iJ>W%?;8`6wtD33QIR<brIadYpyW<HzQY6YaWU>}"
    b"<0L@tdR-7m)-S>T<`qXzntyt%{Y*K2PZd&>>BXaEPpX)ChNMLjm7z5?=Yz_2TpN>I#0U5*Tb$9}|3z#4BtHD%7cY&2AEOOcD}3d{"
    b"k0HzeQ6Fpj-1+Q+amB$6P$Q^qb-_xVr{GmUd-<eS<2Uk<Sl?=mv&)pcQ0_)tj*2{^-ac0fCej4~^qd(We?_#uA?sO%jUcY*>tP7F"
    b"pN7%f`2Spl){-pX_xcW{Zn&@G0K+;>$HOrMTF$~Bf4a|>HS=3>+&E2AaK1$00Qy>pX!Slk_oCczE|so6iI;VYPR3k?w=i835ss!;"
    b"I#SJ?NxgjhR1+ya_%BaJOTk9|_H)3`*S{E<FD-n+C`a6#Q1ER;6ho|1;0+bTtNn(L*_8+gRM*8)6X^bFD&a7<H%wN@AD;u_byk?k"
    b"I#=F_<#jiX0Aw4Q+m*!I^}3NVPv18#;*LG`)RwL}UoN>gfK(!g4!``)13ElFWxq{8=K%!aro0^5UWLoorSRkg4tO)mnAr<csQ3!{"
    b"fmXpmSwMgb`5d~qH+Npy#MUtMxtoF8h7hma^{o(pe4!Qvt9W<CEdBYJl0~ol<`DGYUz{1q<`Bk85Wgn<{0XO;oqO_N?JrJZ=pgQ<"
    b"sKdZrAEx%qCp=pJS6*br+~w9jaY~xBz?J7yF=dt}4%H-Cb4NVHdZ`TR`Aw-E>WOCecv31L2!yr|6Dh>kJqC{gl6kN`>BDWbMJ$^z"
    b"9TZ7}Q*oL6b+jCzZd%;Ggfi_L6mz{$MQGRfD;}Huu%`q&7Pt;9oqKr$z6pcy?-4eVhYL*2Lc&bfJ!p884z2oDkY*ha52rwt7|;m9"
    b"cmRt=h8%5Xli%8wvKj|ibPoFbdkGm?A;>Eay8dMHM}EQPYTd|uv^D{=VO(Q8=q_P7oTc%V%2))W2{^Q}4nv~2I|rbbrZs~Z)pcU6"
    b"=|g2MBV24}a3`;UF!)0r5AIo;{%HGfo=OxXUWz4WbvU@nnWvL2TZHpc18c21Vbk~s>{QEt=CTnLg&@v~QeoBBGFOwopAkj5-dk}7"
    b"PeFMW6vWZf<(@sE+v?gI%Bw<S7I8T*YwP9@1A$Y5_}nb*JS1xr6BY+%TV*xT>j}*a+KQy_k8jVcqivFp!4{NJ+3w$c#5ufmnMLaV"
    b"J<kJV_StnbcQzmd#!RTi_7rx0yGXc*<{t*pCai{(W$+pkk%3ML-?^K`-2CE8vdVjhvwDqN68GTp=(mZEAGQgT`K=u;fGc|-IdbK|"
    b"zo)DBz->t#^=Cf|SQuF$UDLvc68-qBe%xx+L^xJ7l<4J+jDaW!+==4Hy>jKc%4<bmv<l()l3_EeH-*35f8|JLxU|G9jOkpQa6f$I"
    b"5pM^nj*vw{0Jye&Hq=K0d|b%CG5&ZFrk<x?AD--qhdDM;(h5}1YwK!dgPc8Xd*iU@J~m|t@qWurGJ0&_-yAr-o_2BvbIZoUCq%XH"
    b"zm8j4-jd?Zs<{Do8fmbBRT423Q$UF?ic$@=bw?-BjlwvFRTa$Ki%#^b@|XIPVV6BRJgfoPALyg!dL!RZU4>;d4gZ;zhv37Vw|E`Y"
    b"7gg(mBIMV~xrBdZ*Vo{W_(FnKNvd4N{gB&cR@j!0=~_X5un7w%jLjXw{v)i@hqfQbs%a%*d*CC?4JOcw@$W2;Z&mocgiBgIk9*%&"
    b"RSxusO<k$)dGCf$kAQ*n@H$PUZ}*0uGEVRsXTFP5@Lk%1QQXLbf7dTu*dnRNY%X1=K9VftHruB2)*DBrV%5c{VvgOLM*yEx1X6<i"
    b"qvC29fZ&cSWW=ueg^uxo%&-v~$Y&*%Y;mDpq}0(Oz=cj^Su~nyP~%#DpLvotX`d!Rp^_z-&Iq{cJcfx67cav?vgnj8Ee%ofRVqqP"
    b"UdJi)=0)AO`mo{%TQcN}y6?tf3lBP)&Ox?7JnLqQ8FVc>?Ehka)!0VGXo4Us5B|%4m;^#eoM(FNo4unQiMs?HpRowo;#i~h4%vmz"
    b"z2A4bqQ!igDq<9jtK}cyaviO||0zjXjL3KPf?sw&%&fa)e->=an%p9K!O1~!R((`c|829TBuXTDv-4kEo}!wTqC{*`U+&F%t#Rz7"
    b"94kLz@D<of!ivuTVl@qL7?9|HYk0sE$9x{T?Ke_{h<fck-s9m{S*LcQ2v_;3GXr)kI?{xDs85_K<!Z;puNR5WyJ}TTc@n8T*qdmJ"
    b"WTTCMWIu?D>S{ClJb<nW&T3Km)|_-y&QsUor7QiV0hUrg(esl6%5Qw}XjI;KgYln4-c?+f-mM}unG-J{{E}Th2kV4!Mgr~n+R5Vu"
    b"em2*x!==Gr)cDqgrCE-h$#)w9InxCC{CrW;Z@U8w@JYHoh=jPi^R-STS*lL5!i698&?I)rS)#N(KoTbAvVWh6HE|6|SWUT&-2UlY"
    b"ytTFrqC{4$Qs_=SYf6^p)Od?j3Z0B@9Fj<88>Wq!%<xylaZa>isZVE5Yn|Hzvwy23@~<aSXtp7nBfj=Hj$8p*ebDZ%M^=+!L?r@h"
    b"QdwmY%=iECpZyi?qxGCE`w-B}Oxk!dhj$cm^4MzfL;chdVe(*p?po*z$3&FZE!X|(qI$72jT^J>=nbPj?P};i`6_fyT8i@nz|rS!"
    b"JJeAw88D?WXY%DxBp7+?X=}GxGr**;im})vDWRAuog_`yd<9}Mga=Ga;eR29Snph^fIDD_m_K=B<jUDD8oR}x7D{|&aPhL%tLpzr"
    b"k#OcoJ%h0YzgyRR!lmVn)Q&7j0JysoZ&`?f<S3P@-l9LR){)c<Qr8m&WrI~g6tX|lM=blJ?l|#zQidY?0qoxsDa8GASSV5@Kf|Gq"
    b"EW3w@Zo8*XQ5O5OhG|#d7^fVc!$0QiDhvldy(&CEJ3b<)fZ=`V01^I&Ka2&ZW*RKF&YRg~=QLR$)XmK8wlGVpJbF3rKx%rqetNF0"
    b"-nu}S#Z)sv1bQTw2;$bkL_ZxMD{<r&l*7<Z5wp1!{!%ToJnM7D-_Vr{wpjoPF+OY4Vq36Qfb*4=0u7Z`Y@$bd78$I3X%eHO!0c@{"
    b"x2J!pw-p%Pa|VWr;2#X4;WN&K=6U5h%<>t=s(T+Dc*xe=?w+mu++?lFe*+`bfZS6$B|2D>>HHeo_`7ZS>1EEJ7+9ljFp!FIjGO@;"
    b"(CNRN(~Vk_mmlbuE!m4+0=dDNw-`l)y^`~%yvB83bKJ}@VY^W^*a`wDJUl^pODS-HE=DpSMP%?>PD<*C=gBhh-WatjtL)_Q#&_Q%"
    b"EsJC-IS6-SHe{?w)b4gnFl$W>p|<`bh-(2h`@<7gw(haN#f<XSuL38a)%~uOpVL;Xk223(B}|h8Evn)cU?<{&J{%*$n+2}JNYjdQ"
    b"F`OHCw7~m>LWXIXoN{+v3`+!X{(avkiE}{DE(kWVhO)`*gH*E$I|qY-khX-lm(^toxC8zl)D2!8?6)`k7e*zfM7F!KHxA^6DPTgY"
    b"bG?&V%XgYDDu1A4;<Z<wz7_hOvir!<cPuug@}Xdy>Ra0SV~FRP%9Q>#?sS8=GB_(s9gaxzTBfNMlig3T7Gbo_!#3taW*<23AuV0Z"
    b"RJ43tblY;IV%%-##;OCTLMhmCQIijFBBs`OhACs4a|*zY-Oh{4C%;dYLL*HCIn>-mGRn*A+1*y)<cWe&UtiBIyBUHSNzfUN@*}t^"
    b"pX`*%YCdKNhvf^oauzCZEHec^)~eVvojK-CO{3twXC6}r4!#Q@I9A_S0kku(>8I4(pr4sY)_J>c?ixy3?oI%p)X0`oX}ZwInh6NM"
    b"cTp}e_YRJ6{NLS_Ul$@T*)4!y(V9*t=?!qk6jn+S`Dw8VgQ^-6QVD#6F7`kAJzza+(&4pONioH&xl%L9!#oxI|0Ky3A5((P9#fkp"
    b"*%@Z745ffn)cg8XuVPE80YfAL)scM%mb5T&(R~FK98vh4jxt8T?1ZF|qJqqx8d>ydnd+`onHr03!t>Kj6my5}7Kz_cFk~0oL+IaW"
    b"iy|ez=;$q$O?xYrvwjm0oFDzrbM@ZKgFa1r!)=fL`~_Ujg**Q=@VA)$koX;xIsRGkOr~{a^E@OTN7WYJUsf{!s=}+JldIDN&Ei-Y"
    b"Si{WIvdWL(Q~)-$*S2{+38HHjCn(p1%YJb3?#etqTAET}woe_5c(^?aCR-G)+JuQJ9#dHmXEWYbR2i+2;XQ8kG}-UN!X9r^NFYUl"
    b"k2Yt;4IOGtE$AWXI;nf+XW4H1Kxa%CKO=9@i8|V3re>lrfgnw?pw7GrY*y9uzHFbafxCqVrpGID5=A6eo&2?Ht$o>mKFWSBc>a#d"
    b"(iCvg9bmz=-|<N|_^V_v6NTkpFh@>+dAj!%QXKXDL<S+||GG;QJJgEIFn0OE^xHwk1R{|T-xwe+rz%=(R5j|e4EoFXl#Y1|El%o)"
    b"wlxmjc3Pr-8o);H{3Fa_S3hBa*R+Tu?xkTPz)%3fJHmR6#GszQ*~m*iR(HoZI1L(hwDJ0bH03WWN0{aZzdHgJAn6e3fX7y^Z3E>-"
    b"juw3$LnN;rg}8sEy3~PgvR)}x3!ZV%TQ48C9=66@!;qk{ZHvM5UmQ)i=oP4Q=gl~RpLD(%M{+tPAFF&UHvcdCkeFvq?0ED(=mq1Z"
    b"2HLQG43Tt$1~Y)a&;ZwVrUR5HxAEt5&US#54S)i%^GfMG#06cj!Te+m15BV^A1Bh0nIp<~gBnb%ks?M_tm;MGCd%vgz&808abCE3"
    b"yQD<unJ3ScjugX6<;jqvHGq%8nh@#aTbif9?uaX`v+@8noT{U~a6O4C$n0p?i-INNZo<d4>Etl?3K3wd-2>&GX9Mz5DNOm$4!1%X"
    b"Ok$0v3L|~~kMxn6Vj3_Js|oG0g6aLnaX4EFV<T-kR3q!28I@-qZwuL&58`+P+%!6cR4=&x5&iud$(sWwJ==t;M9>np&5c#|JGV|S"
    b"3`4b~SEQ}DeR0CsMabZvf~VQHdDV1xV>uNX$2!~=Cz=1RVix+&<(8`WV5OFG#W}^c<-o>~%#=qDK;qq4*u>v-vA2m8?x_IRHt#o0"
    b"xB=Y0t0UPNa9+=~-+}wy*7_8cbwgEsgBjC+@;4J`?fYhHu?@(_lnVEQCbWFh(^W?N6<CLd&VXeJ*~Er;Nlo4$=^o&7z1BM21oC)G"
    b"!vFD0X!N!8LefjWz)Tui{rNQ=CB;)NFqBlj6NB&^ik|AsmsIm>t0i8aZ8GI7J8MGlUd?m0Q;gQueXTylNPl-Xf-O)L=fk>x&ynN&"
    b"YEG-UV%}9^upi-;*W@#@2s(>}^HdKg?*zlF=hnUG?W5%3;5!cU&q_KHPhZB75{){bRjz1Y&vPt2k`wkg1xLbP^AMv?*Uv7*$v<DP"
    b")W1e|N(I(#l&@*el%NR!aYU*Z^*N##EQrKy5$hf^LN(MSSPT?^lZeztlX{dL*GPD2bUFvMjkn^(pmoS{LB3p9(|(-}c{QqQ$DJ?~"
    b"yW(@z8zsCuYj{Nc4xw4eG?U6eEQ1j>#6qm7i*K1r5_^Oq@PiT1XS582y9#oZ)#TV-q_ySpd4)P7@6gL2!BO^pLcG+1Ds<(~h~M1$"
    b"7Uv<4V{h^^3Cu15i-0Jabnp9q6c4qPAw~|Bc1fa}Bueu?8*-a|w_<~`#-#w!jO!2g-~s-zRIWtVV<xS~bcl|0GbPCXo)>V#<n-0Z"
    b"s=Nz!^|+~(fy9zYHtjd599AbLr@smU5HiO$^Mq-6z$H5#N2904{HaK`BPy}VRrKxttX@%ZNaJw}T#Dviw@iF`*?YuAx?L#`J1^=i"
    b"2fKzCgtKbQMt{LR2+wlf`Jg_Rk9HLe52D;c>^yt_i;MA%$pbi<+TlzFJ+WYOvjwZ0l5BhbiLYqYCFwVfs6TILdNX$S<q{*LCIf@Q"
    b"T?%&|?DgWP#SfwDh_pC>3g1;DA5d0ZU`53^KJQf-aR-(OIhF(P%^_(k<q^mC_BQxxK651JpWnWGe_X6#KaMIT2vrr`7A0?@f`jF+"
    b")5Hcv=gtEmx+&Dki*mg@#Dfe(aqSAAIw=pjje^@{T(rUX+E)RR>!Mdo;Ply?@~)Wt;u*G6y~PydQa4DR`qv2#{b!5mW*e8Bbkj;E"
    b"=}LIu${CQ*Ma`k8r-Qw7(ffJlzNcryY!-ID-4+S7)g*we+H%84T|`e(Qy(^&S!R}h_Xq3Y?MBo!0vsgqQ}(=sXQtfL#Zg%2Zt>Fu"
    b"0tCxib+5cA*Rn!_l%X!tc7YtIHV%@y5lrcwO%rKXW_r5_PIpb)%G2F_{qv>i)N0I@G=U^|Y^XMnz%d$leRQEy#?@mH-3ZcbZt12<"
    b"?<m^)GKR5kAjDlCP5F6Z`^FRYrR~fiA#X-`RA_qlV(t~Lh7YPo;DanoipOp6i5MYd3>D{2yly7Bq!z^jp+e)q4e^D9PUx*0K9#Xj"
    b"ZV`TqT;Gij;Onc-G>>;k|Hwj&hy4H(-sYS6MYv%9(^n(J>6xdts5A3-42TW%Cyc0$87TnmJzB4CXFv(2SV{j?q%=X2Dw1ZU=wJoh"
    b"ki%`OUr3@w=VTp}r5f<IV7&0*`Zmn8>2{a9ucGdgvGu{<tLD<{kEp?1Xjx|fZh`K?t(#5s&XP*FkFX+4bv*~Ri*?fEAB1_KsX89H"
    b"t2-}S5vdWoGuYWKc%r8f`^e);jaDI^KL-8+&Hx9ADY|WJMyf3PE#@>w8b+vXhP0nGV1gf*GO%Qj!49L;pHc)HE0%Sm0lE=G_pUN{"
    b"sLS+<s(7#4>()vIzJo-~$`hrM8~EO+dRNC(iCt~3_!c0A@I>U`V@6R|>tuvWznaIbF87)CiV(XRRdYa(h6wW<`?uA~(eU}HCJHVC"
    b"*iu^xH+R|L<L*Uf?23v!lNiU#CKMoSDzl0pFi|r4c>u^Rj{5h>E)<ijht5~>mZd?QsdhZ<gq7p)Lt|Dj;39vZdT`;%g1~KLoj1wR"
    b"K+!~PSnwn(p96I)RJ+hir_}V*%LsB4a=*?!8bH?42tRWoQ1Commo`YqrW3%&BT9&N&%m@a2PAAggw?sWPDA#RSA5otS{kP=GttNF"
    b"fLBMnHM>a0O8M|&Z-R@CbyNJ(f<wv2s=)y!1R57qGtv9QIezfm;yc$VX_67g18U#mJX&SQYzzP+-<MvDZT8>dfOpgGt~pJLJunFa"
    b"MaTZCu9kclB@8X@g)|FTj}55Ghadqk-;-1O!!IsFGFn3E5(qfeD9Oc<3JX}Cfg7)pe#8l#0dBdjox!(%x@?5@;JBPsXh|bn{q^_J"
    b"yh0!o9zIBvC60VK6f*{-nWCqrA-~JZNC|2146dN`#mAx%Oet;;z_!qzavGG|VA?P5Z?QjI(1?n2XVIYJ6mz_^1H)EScng{Ym_>S@"
    b"C>F){FzxVd2Z-qaUls3RkR(hqiO?F+fHfrpR7;SI8I3UoR-!AvjQ$NYGhgu8KC~)dj|p&aGt*?96|hJ&c8}uFnnNd@M>lIHNF`65"
    b"y^!?TXVGi2RLuNRyN8G(($2R3OT;9~mcDS|5TI3ecyUE$q~VAY2rz24Gx-mk!xD-q`v)x+*3nC_@aiNbw(Z$+Bm9B?d}{99zZ?UX"
    b"8sl2@eUiz|ZLT>gBD!0&+*#vE3>&$3tUP-HsQf!R5u>N=%g3g$%Jr>X&U?j7D=qh3ts00SC*g?#UwQ3IAi}rUTrTW)C{C#|&v<v1"
    b"%41hxgo!y1J9L(NmdRgK&jP<?CF0?#=p?wp3q%+84`3PWHKi$2Zysy8OCM}JgN=x*itsG0J@9jp#2&2)59p8=HlL8PYK*liO#Q0S"
    b"T?>GFR5==~&K~#6PA)5>LaHt(1NOfx-bCb_tFfu%4-jQBow&D|^RSK*E&JUcgukAy5R5`{zFWA$d4dPyxIZLt*@^ex<&@fvbvQ~u"
    b"pCz8s(HY#v#+*%KcVjf%C2=vh38d-^oZyTMb`cNHshg3YA87qW)tcjn7uiX5QW*{?$a8ZxV7!fO_s&;=rVQefM~3cy*Nw@{8q$he"
    b"+Lamx4qlGX9~*`UK6e}PzxVF_jhng^r{>#>!xiTJw;ai=RR&XxX8A)?9+bdQ-MXzHIcJhX(wVN?mFg+{Wp+|rZXYx}DTk5%(#3<g"
    b"c;ERXB{yN&L0Rzr#ms2H3caP(kvCNQq?9+P$mC36e1U)!2b;-U^`f*m+Kl^>XnLt}mOY=etbzXL9u7E&7@9tvo&hY)CeWrQ$x%NC"
    b"{6wa-w%3~7FCox0@i%mHV3b%WHz9l8`n0b&S~NQ$iT~+&{bg`rCf9>z1>@jA!@w!yeU3ety}%gMlY$4Bnd#K6k;Uh#2x;q;*FQQ>"
    b"Y9S92LqTKA<^Wi%Oh6ZHe?S_Ll2OHFjc5~b9nVj0yGPveAn5jiPRLhh(7iq&?CS^iKY#H>`_6Cx9hp6iR2Cl|dQQv>MD<hrZKLh`"
    b"yRu-vme*r&0WNBw1h0WnOrmJpa{D!7B<Mf%c7W<gSps{~?LoqI?Abla2hD*aeqSRJw7!3WBX!-ReA1kzbS^Aq`v>I@RFf;5vpE7J"
    b"rRL2MD1gk$%F7d?Ppo#mviq-?`0s_85hb~3RA~)NE?`!(oxm?Tf)XlpJ~<t0{Gx^WqS^s-+)Sm-wQ}^*c?k+xj3zod7U&g}LXB83"
    b"uhloM0Z7+9i6jS%dY%013|dIp#-`>kOwio(ALS2<LBP<3^Yxn&b_Qj`SNPx7yvwVdA@dY%1ctj7acxi8<aX2A%_)Pb!Kg)R#AG7M"
    b"l1iMb@E(g5<ICA_$XWA!9<Q!;;up4||6sX#v%2(9%`u{-sovI+GF;iDp{Uc|q2LAX_mLNQH9&t%{P;R@(SeQ6Bu3@{J9;eU711`("
    b"xDR|2>#*6`XZ(SV9(QizeLT_j;~B&y*7t%GF}&~j6TrOKf+>NuFv!m>dldQ|UXw9IrJ^m_r;>F}n#`vUv)+G9CzVq&o2YP)fM(pk"
    b"t#UsozIko!)ccw$WL$Zw)HFCAW4i8P;g{55N<URPb0d#zir~-!SFG=Mg_6|E;TQE@)B`g!jefUqsh8`zjg%a44_JZmX1dcGt!mve"
    b"W4BT8v#I6PQqR+;&HEH=4JWhLWMPzL%;a>BdSBm8TwpPck)aHk=Fet;^9XR|iM-WkLNB(qQR|?QNgR@0#sx8Ms33x(Qo$&?3t9cp"
    b"&zewW^ixV&ov#x_Hq`n0pB<vOf*6yFK@6Jn&~mKg?}$B5e5GY~xwM#?F&M>GF6)|Lifq4?-vo-H8F0S6+RD-1twDmCJ4zB4lcA41"
    b"Y{(x1V1eFEkyqFtGIaju{T`Ta8PYx$_0IzX*Wx5yANxOXdRF#n?#mD<axg?{dQbFRt+YE<MCar2^-^ljNdKY44~Qf{tS?d${xrno"
    b";r*w<(gS;c%2<4;8|H*$js35)u+Cfd(t>p?3Sz?mq|hSxb6QIyoeMj`Vi4X!E7XcRI|u4=qGk?2d*go__$<4am7uAqL6k~j4h>(4"
    b"Ds*}(>BMvS`MVub?cs-Zpk!VJy6k_{@^Mc+#)mP(YZ3e#tFTJ3a-YA#)Tb3`Dqz;i9(Yg3*&LbB)m^ntxFi)^>@&|Sq<BUk6Rxmw"
    b"3MK*SoSuz0?HeuS0XozU=~Vmh%M@S5<ICSHcg!D)b8j)%;;IwuxX}-$Pi(a(8Zoa;;2mcG>pDFA@0Xs`(b`JV0&WNGPUWxnYMT`L"
    b"LhZoiMM#)Ww<8=L&f9tBGdBK(sCcpu0!rp0rbYbhjMY2)9}wF4%y`a~mjEg)AUr7y`9JQw#P)F_Prn}@=7Z^jaQD!>dF`BC&#1yz"
    b"Q%bO7b$no#fj+#LUS+K=I9g8Yi_~#Mig%}za_A@U<4U-%kw@72fF92a%>ys^_1~1j|DNB)h5N8Mw}p{aC>(V}4y1g90Nq+5dFGs|"
    b"$MldqFzBC(ha7J!#dorlL=QH8Zmh8FmdL@>#A1a@6!?M(^wy4Pw{>(rT7ieSF86e#$v9Kd*D9x<uLvqS59V^_bGZifc+SrN10ncr"
    b"X9u0VgNvrYUd`w56G1Vh5e-ghF~UdA-uWeecRNee`2^1C!msQsfEl9wddts)JOAeKK$*-qIT;3Z*K|Y&)O5NdJ#b>T)YD>EHYVa("
    b"6bN2SiFS}e1V15X8W{+)76_&Vvk9jxD8Md=<w8^oo5Tw6mS2K>#x`2Y7ypk59J1SbVam@O3r?3dp~HB5dmKDqc;7v_KHPHA2^)%g"
    b"v*jrSGmWK@#n{@o_LbuEH3ToGgT~goYKxb*(dg`Xl<`gq#B-+q`LQ7TQa!E+&9L-~&Y%A~)>WnRagN?06MVa>X?~9|6s>^{JU&26"
    b"=`lP;lcxiQF_~3<9gh{{6rn*44M%De=(qOxCL6ECxA=E~&Znq?{Fo|7@`aVEPH4b;&=?PjgohkaD6e@CUu!^Fhi`JDJ2@`c#u_F9"
    b"C(P4#dc{=S%ImR#9Eot`7(xGkb8B4fJUnWc0B#g-$uf#|2e|iRn*x)|3Nx#lR04g;7m~=s$4AP$3tSo5A!HQ(&VL-wWhR|l!Z#Cy"
    b"Yn14qehI7gEl2D=z}niKdRFB|$e4nr=AkaCG@=_=EMd9t9$Uz;Ihd6aSXowRr&q(xG|g>V?SOo*zVEBT-BeK5x?ZdRQ2$$N;m%6e"
    b"vKQr(O`$UUA!ZQ;SmzAGT2V!1^W`)XG{cn4jS>X#(;uqW2ZZCIr0EHsmMN^|r-c_%#Hi0PMN{bzjHJ_Y{jdMZ1*AsBvnKU(AD<a1"
    b"O7+%c`3oQ&End)OMP4%hL%n_0Vk$~tQSdf-@7jqbu`4GN$Bh@2_C0?h#rUvBQaP<qpXQXmLbg4FV;Lws(%*?EF=T6{DK(3Me$y>A"
    b"Yi4Enh?tBvqsWA~cHib^G4q^l=g?37uG^Cwzh!txIxbbc-+zX|nsi|e4FN<x&66HCN!YQzdm|uGDS&8)Ti)9EC*vuV6gf68#H;d7"
    b"(1f+6c~nrUK4WywS+*Eq?N86T12%)b8>m4>_U=DepX8V`)NU7`;n&N&!-z?{Je|O!iLgGLHmmNDcjm)A$8!B%Rp_+fT)kb+I4t?i"
    b"=9FmIbjo|t`6ks<AXAW@c+whUIH+N!(>~zW9ZmcVs1hwu)tPhoy!<SzhQJLLt!C;w`mw|Dpv1Jy@QjlWBi)<u$sI(Ms&IXw1b1d5"
    b"CVV)eX)?nM*m%H9W-J`;1YMj-m=fz$E<>UCv$3Ueq-Z~*znK}5^j*}?3MynOD1Gs7Rq7zT>+tLu+NoM#$BsB&DV1-1TNEoN1HZqv"
    b"q^crqwc>W~SNyCnl8FS%tdR^qoOVLJQi&m_&rI@oSZBu6%_6Ks_M3Y?yE+%ZeHeBeCB$9V9P_ayZHvk+WgmlLZic;~A62CEEYA`9"
    b"i`{hS)im0d)cs;8Qpc^~8FJ6yB}!Isvn!$J_r7ozGuh*HPzigq74R~ifRLcx>D1;R{DactJbg|0i(Z3Dx*82XUu$5bvpX#^xy6of"
    b"F!ucF$9HfwfUTUD#McE5JD3@P&&vfkSZW5En!u){R<SGr@sv76Z;|p&EsoY^!kfvl7XuR>Yfz!Twjg1@rh2g<qu3avc>z@sltf+)"
    b"I0|g7p}!=-p;R1zo7O32iRP%JAp8I8T*&lRqVCW?=#pl7)q}%n1)pPS&yx<`t^N73*nb;>&zQjx3VYY?tPtc_<4<w$ojt5k{=z(#"
    b"KAzKs5HmNoY~78r9!je>P@FYd2Wi?HtiEpaVkJIo_o};d^CsRbu3km?SgnR?9@vh1Q{4$Wx+bE*&K|N?xBij&^puG%hXk>G-EpCj"
    b"Yr;BN1eS?jK{j`#h*%ssCb%NK>|+urxTNRLuFq0Iyd~xhdKrreNlnEzvnDORZ;Ge!kER|KS=R@z$QGD=h~l_D;M*zVh*mFFyG&QI"
    b"+J?14LZ-P_K@54p>C;K900(*y4j$#?pb5f%4rpGb<WgVWYbk*{jbf2urDARfcLf6hDl!$B2=Zk_KhZKdqGf$$rTh}J%TOV@SQo27"
    b"3v|}j!SUMZPss98Mf70XZ-5xTix_sBWI^{+sL6b3!|CRDF0Bqw6ZzRiPD8F=8*kDI9EALnox&7{QJ#T2f%a#Zxqs=}Kv|-57pAXA"
    b";7Qp1tya#;1b?r~_bMxokCcWbLXeUB$nq*sbYkys`u~O4HXnR63`mnLLT{*O3-!iSy0f+M!Z9~H{}rEyrW0EiTG@!2D>y3ULmRz0"
    b"?y!Gd9rltidHOk-A2WV#P(z9}c}4QfW}(*O8eWbk)9Z^hZzsi$s~afdWHFkDZRZqra*Bb7pDpZn$p9#Y{D3B~c3abQeXZfG?5I{*"
    b"4=1Lfkl$#YxX|4~4dkGVn>8yHQIzy{-ulXnG=ds1cbg?~^hwHmx{C~Po%RG`41`0<ziL(WH3^QB>_6csT_u}p5cJK(@+pxiqY6~@"
    b"o_CIpjK>f?Cjpol^|qvrGPBk8rKm*Mv#I;s>=x^=o>ImoB1$v`7n?0P8WA8FrK~@AGs9-Ty@#k8H4gzJ`gW+Yq0u|K!(mj4v~l!0"
    b"Sfi5qOS!wOY%J*#7APSRpDC7}sP^H9Tc2e(K7+&>fVVdk;Ub;`4}7kp;RMc$6Wcy&l?><4D`bICAY7ll#e`vf3U0XlX6Fp;yVjb<"
    b"T_LrA7V_RUN=Dy=a)#-5#L{QRlr5MZrF_4rqk0s;qAG<Nfz0rlHIA*Vp1SY0!$sM?abtwk$b>$Z$4b_J>zY<fV_+fJ5ssornP|?f"
    b"hiJJLO8OQ2=DH5EjBNcJeT7RfVFc)s1P(HxiS;fOx?~!M^^fwl$<lhIqx~FCck=*JO?=5(U~;l3kT$k-cdsj$==+@Cu6VNyVqmm8"
    b"ZuP*~Zvus`7t!cqkl7K}4htJ^97M2&&fq&2sgPC-`(2&bdxJ@_USw+=n0)aX${NYik2vemnTEP1PC5t*$|VdO88!TrOAb%PV1TVu"
    b"-9JK}A6WS5?XHtBt{Bj&scAzIf!5%=2C&G`oTliyy^RtY#^dJ<*eAPj@G%(e6>Ot%^vnI{c26Ft>cZi}Ip?Vb1fd>58?W*`)ia*l"
    b"x!xgUPp{m|XQPW8<jkx3x<vvUEV!?3%9KC<+Oij6E^`_7%H1vk2C<<mynLX3k85qW42b|f9Prw>`p^E~mz(<yJBozsU^XR`VmgLG"
    b"N&Zi5bh1O<N&)jLnRvrJN+_^I?Vi^D$3}9j@7agvY9qPese+BHm}*}{e$S)mkfa`wiKom&2$RV^>2NJc4V@$m3D-Q>MB$R=>w4px"
    b"!BIgi!wckDdnc5`s6B(WTD%-ibgz8&Rdz6)O~afr09xrT)+{?BiP{>1K&jK!tp8FBhV%{!UKkaJ?%&~r>2TfNeIkZ3K+q#rBNSqU"
    b"s|&f?r?92%%zk2sxDsZ->L#VBMysJuiz%Jy3k@63NvzpI(8`VMk))sVx;71*o)mQ+9r0$fl7y0F3ae=q`OPw2lLQqmxPz=`yJA4<"
    b"2e)EAKbmiuj64h2UIbo_89G3==dIWFlvC}kbZ}=&N9+*_f%MZVcN+so+fUcKV8Iiq6A#^vj>5M3T(X>Zi;+iaTs<i6KWxFoRHO3Q"
    b"WR38AHv9YcONbDqC>P@%e#2;a)Hk`_hfjCf7>txNOix--*GHJzPma%ts!LVsUWB@lRdTU(4++T`yR-zM{4ko8p<}vG>V59>In#p2"
    b"PKWy6fXPry+fjum!QFW3_xN_gXp;^y-5A)leT~HA%MFFBk-an)U}t4J-EfD+9`1EDb2je;|7OWl#<^5+J<|wJvPcOGn7-LKhbE?d"
    b"g=N8O6Dq_<>0+pUM-mEhH##~$Jf3>ygty?Ifz7mTf=W(}#valNzevi^SKQmyC@Nang|%qfGTAQQG09q@pf;VGqDmGA=2M_#x27&$"
    b"p{xLMk4>7kZN{|huJnd;WG#S9bTxKp*=4T@^^aSg^=YOBKAwxmZ4bs?k-3t>nEr!lRF~=qG%BkM0V;TQ90Yq+QpAM56zs)k8cB7K"
    b"w^kY0HJ-b4uIW{OFO#T(nwCM!2wpIBt}zt4*pdLx-jgLg+_6J@ebn$l0*NjBfBJjmewW^E)ML*S1~B3u!~i-n-$Z3zZm&FiXmfLQ"
    b"dK>&0$xAF`5+!y7s8=ou#;JBuZoB@u1i*E#!WnvF!c<uVfkyy3IWp;>4h7L|;2LVxPhF+du_+sYA-FLx#7C(-W_cHOi+=<b79b*5"
    b"Xf{r^H4TbGfDkYM)%@09|1Ii9+~MG~brOcK`c&GL8swl)UcUB}gve(}A-#lDYOjMRHX`n3H^6RCpmA{q&rcgJkw7-@vlME;%@k~B"
    b"p=-n>bt5u`J-Pl$?0%2hSdl&XZX@SYAf*o?)Xa=te>88ELW~N4LZ(<-zK;h-j}5G@RqO|w6#f0>$UMYCQj<L;XL-80E6p=pc$y?("
    b"u<4EG{;{<5F{>%BoailC3YG;F4rYe#@#G*T0YHsM(X_EPlE{CNB11a5xlM%8N&^FQhyxb7ldn9kDsx&=C?&{x6Dqo^-JOywayoqG"
    b"7u4vY;J1+Zwv0`V=PAmUxfL4W$XiLPJ+ZRMHdLf@LFyPgwW+=G1OKB~q-f@k*$@>3MY;e&^S#x_TF}<ONVeg~aBX#FH!x6#d&xVS"
    b"iX}k>U5^>{nvi*sEtY|Iy`1Q=h2DX+zTEYaB7ypS7NY}@$md+HJ$`ap%9&_n`IA)39be8zR%g_=nQ@mWft$S1j=>@cs!QDFVlQXB"
    b"?wfID3boPsSXLrZLz88Ejd%t)D2R`5m}5|7PF|qyl{iS#sNYze5p)}EvHLqkR3Uy;uo~Z|WR}(?v$h@CWJz!wSVR*@3?s-Ed$L|d"
    b"-H2(VkW5twknz~cag#u(d{0)DBa2e1@{a>JCj`yKPi&RvlEP0BKF!Gh1@OLyvxit{6qZJ_5OW&Y;O}eb%en23yD3~ICmN+YUi1iu"
    b">dDzL)I2bSdgOLg-wScg*LrgO!M5*vUFw?nAEcI2-UwqMg0vE>1i`Q|)AqyhjU(k>*3dhK5av0}rVo)6c*+eDdp94MK;VHn)(SB^"
    b"S;0uOgCxk#1<W&^ffUJh>?R9H3GK}eMjI4vhnn0NHz~|Lh+5<8F(9&r#TW8=TG{RQeZ1IuD8oIzzVRKEj6i4Cc=#saYvgWc2Qf3n"
    b"29$IhOY!UWDfn@15P7O*I7ClIRDnXNQu#puva88-(k^NrNbM~Jje6>8a4)r5&)ZNr73-G=NL7hTSD#|caB;u?XshS`CpS$D5uhfb"
    b"eNjlfJepI850y%*R)5W9;18X}+D;j1zn{Euz<D*;TJRTZHHGyFp>p~q#;2uovAM9RZF0PCt(qc!d|ZvFY;1=A<Z<W-7oR1_^#_8r"
    b"nQhTsE~b5{eRd`vqQW!U+V&NSYg&gTI)gHa!qVKR$jLBT;6`K0sU48X(E(!7K%Q#!!wJYV`_spT+SVYe>638#5t)1Ug7>mTD~?l<"
    b"#XSS0vD2#mOE&#}v?N3O8~<H#+NBr{l8ISu0+d$vF*1;3rYEX!`_JPv_$?}<ER3aB=+UOcwF1m42aPM4+6P(soo2xs0hWS1zQ!is"
    b";$-p*fQW>^m3~1k(G5P8C5sgV=8>WH^dt3EVap0~yy!(I^_)osbY^^xcXFex3>uTEZNwi9n@Hcsx{^Am50?d7`Qpie$iz?Sv$i+y"
    b"viTYz=K}KJq(BWUhUyq_^7i_$mOet-dquDvA%-+zzxYhUn@%JKiHy_K0TY?$IDG3L#!=qC(M2|pOHR7*Y<b)cu(hoWC|5+pI)}n)"
    b"rh-;AtDl;xi>ZtZF-09j8TtXu2XbSY^Sl`LH92kd)dPw9^sp)GH|2Wv?&<Qmn=b#q+qo&25INZjo-c-?QJZ`d1fFm}XN!nswgLC|"
    b"eKLW6H0>49Wq}E8MRp$s&HY}Dm;J^H`;c;dI!0Y0Y-fk7#!O-J6?vueo-Np<ZocoD4Be?zLnzq2?;*%WSANs3(+BX6Cs@05rrXB9"
    b"CDLl0T3xHy&sihrrld_)bExTjq?A;IwnxW{#rDp@IE$-bH2h0ODo5;3f-x`+U-ujZl~?NxJN#E9Wy+{yA=MDSeyh{B3F-T%fC7BP"
    b"d(lIBjg4X%y~&6)q&?of0R&{x)^VrcA*{m$vhc!}jf<6WEW5WS&LcjHIX`fadr3Sk2V_f5p6FE?z$=1Wz{m*fElzVYx#rpJ=*7V2"
    b"W!1@LUB?x1D2@A9V+z=2V1wQ*@iz0U!>4NVK_#PT6rWgppLscI?=&#1)tXCoPPL9SnwwYd!xhWDS#|YFk9SItyWe98k`oo3j&(aj"
    b"RUq=}TIn;H7f2#JI~V%pvj1L^KGi1A&_m>!|0OTEF`fOSGIL~GTP{7_D!E|UISrkack*$<sV(JhY6@%3cp&dAbpOYDn5>Nt2PEn<"
    b"!tfmoT6Wz+OBxXP$k4Qwmk@tGmFeRUWS)T&)T2Wha^D;nwjHkjEz1B{5aJZvHtbs5sKT!JVIDxI(rGh@Yl)dztRK$<UC?oRktOa="
    b"P^G?YsHf_o5wdTJNq-(1JsKMz{CC|99#vBGPDy@!F>|^+Vp-$jImNw7I@OLG`28%j4`b<YB4Fk~*$1pOqcyQxae|*{xPTJ2rwYJ|"
    b"fNJuRr+pG=b?hO#&y*Dv?KM9q1j#?{@&EPkrr0s3j=|2nvOXjFGoUI6xb2yMtnh~Zz$07~t-+{~bWqV_Ar|W8{>z9YSEnbpr`qsp"
    b"_CUrda{6R+d9FF=X81wl3KXSkZSJ7^Tr>StcUKH#y$E`~#QcEq&9u)%>}g?YId}VLvNRp!F;$IOWIz3s&t^Rt=f?1?kypw<WUTLW"
    b"wIR4O4uL<6Z$-X<K1|d5fvBmnf|a`u$;CEGqc#2ilIjZ5hiy=1W(W~|UWtA}WEZG02s?CVcG&^VJgv8c6&gzlOVvsDj1@LVag&c8"
    b"kQ3%*d$fBr$2k_`kpvpJ#w>?#HS_&&KdRJ0o~3W8!}PNg3Rv^vG!~n*I&F`j0VWmqwJe!WmtIeEw+{am-bhZQ+?sYJWNj(HH_3sE"
    b"5)vs1K%V0+sZ+>@2b01@^%h`A09Yslk6oghk-lK)+y5F6Y)Ci5*`hPYDp+%W4!Nn4Fotil(Ve`~f^w#e5pj{-<N$9v8FxO4Uv4=O"
    b"FoluWHcbiVgjMK;|3J^~?twvl>O^1axor2O5jCs7tUpo#Pa*1AqJs%g?3Y2k*YdNfeP}dhU?#~DVd^GjZGPpydWXB{Eq`)TWQ*PP"
    b"!D5Gx-&syBC1>RLAo-F?JEDO?NfE$CF?j)+fw0{^KYcD0w3iZd0a9MM&x<#4Wj;<>tj1Dc0n<;)q?%~mT1QC6ls(yQ_Iw@^rnfKH"
    b"u!!jU2BRd-7eQHm&#Q3a%tW{j2smHm(Bvdgh0dCA$3^(_hz0V3KsQ*N{rsMXAHztPii!$U8$4jbEQ%2ozz|H~g?$_I{IR+0Qk+S3"
    b"0+H5yUKT<UZSxuA#B$?27Q9YKqE$-NW+P{IV*iwbq0=vDeE=wHDGod6A)WEcrt=ffxPv|jY!@x=_NQC98b`54G;x*0(Ui@C+|04X"
    b"JTRCnI8tz>pql;_9H*S%v+E68Ov)l|qop8rN2Mo~c}AyAMGNr)<g1j>x9}*EGma-rI?r`<sp$=-JS<NtzDle2;FEDUc|luZ<ZWM8"
    b"<|Oy{%S3|Xj)1(o{_a>uKbDhS$|UXlm@I97rzzA2qzR{f7nsOVyQTj}QA}TJ7ZYjv55aA&#F9@jy{69TtY2-wF^^Q|NY(}TeY>Yw"
    b"G}Ro!a#Q?|Fb`~SX6>;wDL&j+JQHfMx$^X|PYOSPYuK`PuGk(XlEba`hzwT1uQ;c#!T{$C1&e2wP5|sS&NFI1Qp%V>;#|~TOW<K?"
    b"3x|w<Re8%v^QS>|cI8MQV;`bm4{i#=V(TV#LHv@!&C@X$2iyL|L5s&1Qq^wRgDo3b&Y30VIZ$>o45^~Hdak{mbMg>NAL7obG||0F"
    b"s9ApMn9{@O!F3A!5bkNzb8&AS*IA_6AQ)0~W@5A~${KdM2{>u1mE6>1SGac-)`Av`EPpk+LWq+Hjvw!o5!1GDXE2}1ih~!Mfyzuw"
    b"{6H_@%XG?Hw~TkEcm)J;-OmYu!dz(&+I8MIib69_O8^`jMJ@c+g?)aKzDK5fXnN{_tHKv9bbBEm_Rtc73_Uyg(HR4E1^~Lxa-LnF"
    b"Jsit=ywM7d@{i`+b43`n9>0OgAUZBN@ek`JKhEBLE|R^Bk?H^25tF4Wvwg#{ph6V&MnA(4BLSJy)@%#@8%RWzOw8to>!Qsdg(uZk"
    b"`?Gx5v>o^Hq{!f^&k1;pe8lex0R`_`N+J~bgP{`2!+YOHI>l@VZ$rMU1}IL|k?r)188>Bl@zh`!^S-WUL0z%v7C~t`7$6(>a=3@y"
    b"S&88{5mQbDt|R2h1@dNMtgj4+jWTLw%|~W1Kkb;={<IRjTukhva=1v0H1mz(T0ShDMbd#I1g=YA<jMDEIh0<Vvv9G-$tV88!%?H<"
    b"Ypeb_*3IW~LP<}FP0CP~NjB#4Cn#`11gl%Ge2&I{c!cwdwQ;GENYlIpaCNXvd1E9YP{$?V5ph|`w{I^riN$*vG;~;YEg33>_`ar#"
    b"6gYFWb~P-U9#LPSbpNemYSKnLA#J58OPLMvD}gQr>W-j$MrFVz6|SKg6?aYQxY^?m$MJqiNGd^b{>RHGC2I+k5nk09L96uO?SNwC"
    b"BO)fhZ;~aLgvoo!t1OWp@{X5k;=8Gov6)LUmt-Jv;6^fTE2aVwy*S1(w&%jr1sp){1?wkJBfklbT~8RhUp@9FJS<GOu6RN|CGloV"
    b"Ce*gG4USAPx<flm-FxX2RnZBx``F+2hzjVZwu@T}P5SaWH8@?_8_4t3{D>Bsis?{%FkHm>vE)=+$_{E#xdVT5*t(b2sz7t~P>_DF"
    b"5f`<=LfsD6PXqlc*C6dk3rt+}uVL4%1T)!H<r`##SQr=M_%`vMNNBYVkx7JV)U)L+#!5QB+H@35Jo$q<i7*!}>7h3A=W5z{=r(qw"
    b"(?K)mes>y)zTG-cZ+S0TL`D|H0<{~HQmbjjQ|@MjOW3{74FLx5fkBX1Pr|ha2nBb?$VRQ+=kM|BPhQzpgG=`t%cyZ*+rp~7&b^&T"
    b"pdAyPigARrZAUPGL`aP+DJdulBX3=mu8E5Jy0q?TF7Ku+pVJ_Ct`e_@m3EatK^PVWk2yE^-?vD_A=Ktxaw(jyxIjmquf_Xh{LYV1"
    b"0c|CJ8WLRUY6b3rS!1#CD0%Hqzw}rY;g0V$!_TQaPKC+JCSMlCH@z%py~TD}#7>Zco9Kk>x-!0K9t&oxTHTS9wfn$3ddtBJhJCDN"
    b"lH=nkf<6A(@yOx?Q`Np3sGhI)^GluIT?PM%J$4@%cma^k<&>B#*i#|Yc&s}ATH=kjmO$6e->c%AmfVG!RRmJz@J<>tXdStA6Q!a?"
    b"5hnR{w`lNZbgBWwj`DusQ{A^!kmm|I;`8c%=kXIhyM2!>`>n3knpG{B)es3Vx>}*E^<!}E<A!1LO&1D5%V7)u9XhS8V%~$k>x1H6"
    b"m9>KRHM^;6X7wDi0sp0(FK1=s$>DP6b${a_NB6V39p)<MaO-rygG>4qqVP@GN2;cqKbaxOcl(}9XIH!g>fl#}naSSi_hvAK&Q}rK"
    b"E_4fao=KMUL`p&r1qi(0q9EaXR~G!H4L%mkF599_$0n5blYnG1=y>>-=bk5!+1n<Ble)^oB{-qkRXE0CCeahxjyC2I?ii{0_1o5R"
    b"q3W*LM?<0Q{yxUrbqMWXIWUx~eHw%JooV_%JG$SFBeo+DqyJsacVXHkH=LijElh}F=R_E&!Gyp2MnVic%?x=7VVE3TE9LPV$G}9V"
    b"gE2f3(fxR&r4YG|^48pEjXultp)}+qOd-J<!4D;z^KlL>JE@S>+RW~cvTd8DY#kewv_4?9{AZyxnmrcgwg0$jZkUK=h0_bJbgl81"
    b"4%O*x;eLnkEXGlEF?cxhKw=4*bR*3x8ccp)iES(9P-7nPeEef-$7oCN2tkvJ)nC-e2e;x|7`axv90Bk_R(E+ghK4MTLJ^q>GZiyG"
    b"nT0D)M=_V!rcl@qNmbD&qnHbm(T%ZQFC%8@L1;_QnaQVOQwb8L1jZP($!3HyRS!YMMnbQ>h_?9{&_ng`RQG@T(_rOyOcET$G}eF^"
    b"xj8veUMSaY{}->U8MQAW)FnV$)t+Fk0umM8=$|D#P|dY`*$%Hhnz?KX-AA57xFg<8!-!%RvV??a2M&fVjWTG3NNEbrDtESMyFq_C"
    b"hOU+x&k9CJ0nTCusLuV+h>W6wf~(YJHRs1#FNyD4m1UT{%#p@b6F+svRVR$g9PS@C<-BqrCb=_hG8^Z!y0>oRpv!z0cNPKsbb1wB"
    b"Kg$Hrd<YHEz6{MQ<<ZV*R>)4Kba?JG^hOAV)G+n=3%f1nhU5E|inoSQQ_{1hq6A)IDl0KS@Sum&-M?t)rQq8$mwoMj;b4gT3rKe>"
    b"u<V8p&fS%sOM%M@x2R(=^kR~cu<pMr50P>h@~j1~((*!W98fw|!DZNq4lN%6b$N@l7WX}P7O*X}-s@Q2mjLA`APd8VG_G*`IEjVV"
    b"(MfHg!oA51DyvM|<#9u1Nl=%5R9*&_`Zr=ffB_oS@F2f@1<gIMDl`+H)%{NqNe+#Rr#*=CUj<(NCtF0|lDjZ=Cp=pXjEh?ogEABr"
    b"JdUNuN2V`DtoGWj#J;`%Eaa>nk&6ymHQ6PBZu+gtk)|$XXCK_VGgsrVIs}kbb&g{(-&?W%V+r`tAe~YX2fHmPU@D9tRYS<`P;&2X"
    b"K*=))X~Gx)be~XXSoO%WC}2M*F>30=X{_4X(-GG>6^tV2P4NQQZHK;AJ9=I8UkXQOSCub$k{TIT@JO2iw8YO(w)3J7+Nvj8r*h8m"
    b"Jwt*Ko<9B19*LAAUJoPtqTeTr?61bxIHQOGIj=W8i0{k>SUqC6YZA%OQ$(>p?HzHvgJ(xloWx|OpnBf>v4T5|#7ONZB~E|w`pp@R"
    b"?!E{K{_SZ&F)*ifK^vg4a`|rXLN3?9K1&4Z?U#h<@eW}5A+Cd@MZsATe~GjM7$QVCIkUVI<B>m3REr<-+bvOJ-pF`xP%Y0~>}aRy"
    b"yEF@lvQAD7BvH|VLtUSy$;+1IL$_MLJ6!QpIB^W3tXWP7(Mstg4&Aw!71sn%@hs<8*$I6J&WZ`_+8l8m+q+i2;M@N<uVQDbpH86f"
    b"rPmZ}+`)3)v-lX9ZjSKz(Rl;f9R$@T1Ns31t$QIkZtjgkc{oHhd)~w>gQIxSxpB^LX-+C_toegzaZU_h3bz)lu|l3q)Rd_ndrYo="
    b"{lAXHeX_>?sz5eDsSA(65p9{2J{z8+nNXjYQ2WWvRFy9Gm;-?ZNQyUMLKQSJ8nJ`m&RD4G`^%j$5d?Pz+n8@EO$kVr#27u)TvN)D"
    b"Gd7m$V!R6R)f07_bk|u|+6mTE#sQ@!8`X(I3eJW@e}j^xBu|-nS|)I5PW#jK=<TUi_%8<IEZpSNrO1z2J$L~Xvr!&%xrc-BIXHNB"
    b"4zvbj^PO%{C#z~K`IGKW#B13Wp2wF%7I4Dxv7^{IPg>peyR%;rBM0Vd*dnVnjYHU4FhS+U<%)xBw?ztAlGSn}@!0aF6~!)E4mi=1"
    b"G#6OxVA-GnJ(=-!*Bx06DSM9}b6V1mWQnSygG&`YRR1DT`_ir;(U-zZGp(;D>%BMIXEJiHO9FVBn&2r6WvwHSP;5mW(VR6tfgWMJ"
    b"Ce6PfqSiyY-1j;qu)wmOw8t!2rfA~zbQ0b=XHW*{BDqEV{=DTENh2TL<b#4KEpPwnEoQQ}*_nLwZ$?P3X+}dY2<2;eu7swqwtj>4"
    b"W@42}<8F@s;Dhk0zhGeZ9mE~}A2LG+%@x1-cSo|$1Gj=*Tsf1TNSTE7<=VUSI=HwrWz{s#Tbn>IawZ5H@iXOiQopkkD<O2KI3GrY"
    b"K&WyLqK%2^AcJ=T>v@d>fW0=ucInQxE@6}+R;-Hwh;qLY8c-ZihQg<i+ndZ2vd^`kZbgq6{9ss4p<%kGu*_trXdoUCEc$#AKX!Q|"
    b"`r5^3B9AdMfQ*Q1s@sK0hRzv|8I4IR$2*9%<r<{R0KVscN|HTJ(Rik-U~<9Yn|ppCLA>OIe$S}pTlK(+3q%~i#f{r#40C0AE$rmt"
    b"@Ml6K2o#wB+?sbXa6@4>l9FS$&rCK|w3(OXI}^w<--%sZ4(?m#Sk`*l^o=MvZWnKb3zL$U`63I8#MmR+$%AS(_DQ+2C5a3eD@rqi"
    b"+Ao7SdK%yBM_LCu)U$RFPWpei>Uvnp!74n0Dc2Xyqd1UAqcxjozLv>{W{rfpF7y<I&LPB21Ock8z|WnB$Sw5jbsCm0bCNg}vr~y*"
    b"l~8YP-`T}>P;lyec1T$I*773t$B6*)56WvQmJ5{F@77;TQ4eAO0($ZldFpZ=;mgkg*~0!4n$9P?37iJD@^#FuppwvrZi2ii?Gnpk"
    b"^g>!K!hAB)tVDE|he^J{u{5OUUFO@|C!wYRY@uKsXCi$^TkL8$OQIzc3D7V=QT4N5R;z=F(R~ARx^j-~6kM5{u7qe|>g#GGulOk?"
    b"!-u84^_LC;mk!-*w&pw{Rmj&w9T?eaJHqc%wMP?Kk`0FNJ&wpUC^9*7M5E>(F|%1mz3u1@dS4p(_BY&0_H6qX3Pdklcw-<uknrSS"
    b"!-bI3uGCFU{ks?L2J^b54Rc}S&H9dc1<ReGdw#`r+%(FS9XWqh(=-&R!{vVKR|ACs-jc`e5{C7gU--EiKm+84dLqD9J<<}+X+4Mf"
    b"CPj&yd*uhF!h3_JL~<TKmqKt3&8ua4xUU=N%l@{!8@f~y5Jr~yb~s!-6e|vxD%FHz7^h)|AQ`S3*>cpPA%@oLA9kCF6XC0!*Xe#w"
    b"m(`1MFQzJVLN4vU82p&i?=rY!wrUz}Fy$3R-m^sun79cGE|D&V#<IeTbEO&PI%xm>4s*I|uk<=dJizlvT{MKsE<k3261c6E%?uut"
    b"mxbZB<ocea6*x>~B5F^W)p6+7Uj-5QJc6~iIW(<Pn()Gav&uuGM&Uj%_<MTRb#y06ZJ$50A>e?bmC1kl{@Qc26s!jH$VVo%U|V8;"
    b"ncX9<ixH>4bjBCbkSbz+IGa@vh6_q><{Gf4?`R94dCA~GidfykMChFfuk3dKNecC$G0Dwsx8UvMd{zJ=gvvMtN&!`kOoRV;BLAw("
    b"g*@;=Z@8w0=_<Zv5J|RSpSA7$KWhFHQaN*PRO)gtlTC2=#k_b1!4K<79SF+TqW2a@1l|(I^-L-}t0icMTsDD%>DVhQJtwVg5%u<P"
    b"^)UFh*(=iBUhz#I(I3PizDSMax)G{x@C*>!jvlb_iXP!9f5Fe<aiY*FEF8|Lyl45=O)+mak>_6q5VQi3okw{qc497h6Sk_*8AvVM"
    b"{u8vbhK6s<zM{pd`TwgmRZ!>Es*meiLg8nqaX5x&zX@r1-m1;@%WI<1Udi;Ux`BL=FPnezOdhKowkm`|k~McB(x5<{flQX-FkaP}"
    b"5hrfrv`(!Bkr~e&PrY8s)SAa9h7Kkg2ll3YcZN!}O-n~w>@C>d$$X_oW7_z><ftHolWhf7jN)_Z&96F}U}p^M9D<T87w{bMtrbPz"
    b"*b7on?B4P;6ay{bN9%Q3`NNDWtcN(2{5{o#zs9V!E&jBL$XWKyIDOD;F8!}TVeB~naeaCfWP5mxVqvD*h^;AfbvQw-trRSL6gAPA"
    b"B0J{&iETqK7iqf>ZK(WLEc29kROA}bqm-4R0_E1h+uA=(c&OFZbo~dkBJQ?3jKg!zFcqt7_)E2f=b`2|Rv$<lqH4(^%=K7cak`$G"
    b"S1pRinBbMl1ze^1A)`6Lxo|;pt*lTik}O}R=LE_*TFyFI)NCtenv(Ev-);fYI15I5RD;-8i<E4F_$R81JaAb6Vb{f`hLNX0{;rB2"
    b"C7aX1EZ{dRdn1l!E5!udRITz0_<O)E6@^%mpK#+WIA-DiZeBSrj;jev-%Jx61~$Ko?7*k_qe3OE7y8#7Y(-5fwf$fVBeF0$^yIfL"
    b"wS-cc)~}s|a&btg+HXkN(4GQo7VEv#A_ef#YY>@yPztxC+Z23@bw~~}m3{P9r)nhfg<-giuOsdHJ)=ofB?1ia10Br-D#6VrxwXYG"
    b"Aocy?BfPYB<KwxJled@=a$z7r#5<`#3*zO*$Lt-2t1F>k=X8^*nt*$K-+*oS$zW?bV<-3d#MW}mhUi9<0af2)W&+H0nEH$6IJbsG"
    b"F(hF+yPvU`CoM%8_c_<*Af_I(b8hFZHz@9-ZcBjY_@hk=i@=@y%AqT*F2!(9=&Pntd<054JJD`!-br$&@m0>6`ELDdmVo2N2gfBg"
    b"X_f91#bWV>wpN1D$}I{s>9B$+M-N{v<Ls*<%h{SwAGif@e)5p+YFlbWR<<<&p7s{rG&&%@$$Nqf&U?%|utIo`yaRe<*8t`U)+LI|"
    b"87a5CqJXn^`E&^1<aI9r7$;Ingdp9vE#6CFm&mTI9k?RJ*g@$2j0b8W@FJQ-Dwo*G)g1(Qnvo?EFBF*{Wfo$vmQ#fF@N4>26oX|@"
    b"Yxg`x(sj;=X`uUjL3vUvf5jC|aeIB<`6%V_Ga){w86!K4nU63J521c9-ik)Gh;!uvne+-B%91GFI-sN?w?O~;)^fj;0X@3D^<!08"
    b"P%;5QHw*O^bN5guKqAJf`kf7~`Bv_|fQZ}(#@$Tn++jg#86u=P-)bARW;03;Q$4EX-<~s~8G`!}-W-)zg30tPU$@KYTwshdAqyz+"
    b"Ze~WpnYiS$)Ulo$AvdV{km8v^6EBlhlTuK54q8R}P8>SGmD;InBF~nP8KN<h$93sNQ6C`}#3Gj(`z5i=b}rcLzw`s^i?H!)b4{PY"
    b"-A4&!(Jb2@9SSZ4z%ohbhYYNb*ILZEdkK|pzl7)xxye+;kygEhoM)KSXaw0ZU>AxfoWjWm`WbMFrRJ1$6;Y(LXzOa{=$bnKIuR5M"
    b"vV<G;8Z-{22qd%$J@P2|1H2l!Xq;0piZNy(HbK%4(J171bpCX|`L!8J3`MS!#n<*3!gNqAr!$m#TCsG~(F_9q#d^ZBP8ns<z-(Ht"
    b"(PK#5a+Rkm7OrUBM{dMI#Cs1z_-Acw6+5t&D(M}G*>NIqe$IjI*GID0m`w<!I1%fao;rK51ELQy<*U*i(Utv31+iP0j6<0#x<VtM"
    b"9~B+pYnk0jZp7o0#D58F$8VzJ41g8rfQ*$QB=1pjyo1YxH)IxeD9o_bYMJoJ8Q(54%~^=8Mqc!V2Gtfk0}XF<$HpsWh2d~)*hspI"
    b"{wCzP=e~#@zer19)Z~zvwtt=|x>WB`iXDUa0=zWY%PUr$$xY{u!7E9gL4f!Bv@dgfo3uFVDCzjjk27R-7vL80XJ}mZVWaK8gXKS+"
    b"xe-e7^_0fCK=w<OK~U>&a;jPQG2UYRQtp0Wm+Vp<jGIlzJJnj@CvYyfwcW*#kf%I}-kv~=mdEEqN^z2!r<UdIxX@BDd_1Ec6aII!"
    b"j<_-~&$<}vqtUvYE((SmLaVX}HESBR>%=LtOTLstVUiI<e%1dyWGl~Dnr--1RO-60x%!!9t*RBg>mB<thY3dSNZ=IXcEHcZ-WQym"
    b"0%nqu{jn3m4BWGl?D?9>S?c>3+s_)c1IyK$Ey;3EzUj_eslw<6uS?@DAaw1T9!!B+UMU*FRsNxl(JeWAZt+FTL<at@bA$nxzw5g>"
    b"1moSg&HMZ3tJ86;g9Ui#C(X9vZ^SpBqP^}SH@}K0Dtv<jnpp)iQRjY<y$7V%oayIr5amSmhePsJ{Fc0)b`|vlj2DJMTX&Zcnz`tf"
    b"n$mxaP7ZYGSh@=Wxr2k(e_R7(o(yguWE-v1@=w=&EL3s|xSo+`7t+;lU@oHzZ?aKr3&p=3h|<FthIt3oW&0zhF%zE~Q2CFswQ~Ry"
    b"Wd7S_Ud&3<2jCuVNVf&#|57}p9xBv5Q%pJh%&Q<N$BC@!Mf^+NT(pyR6)JE@{sG&jB1a4PA`T{Y5`=&Ur@*ltz#@%cNAYb=ACn!2"
    b"V<(bs1y#|g;^D3MNa9e*I~ouerWZkWmTF`@!mzASIW^+y(~;tQNmJaY1T8-2gW~85alv)*j{kJytHuEcH6thV(+6sQ6#(`TVr*Np"
    b"1$%{~O71!{H1&hwIsKEgN>|T+zJ=<Jm+ZbrK%koZ`t!+}j+}l;5FT+fjY<WP5F1}qFNV!aMI1F{jJ+U4;}EI`izO2@Ti^^nTzcV~"
    b"7}DJ&@(t}oQr$)P-qp&{N>Q)EzT5nDlE|^)l?@T&aM3A~GFo$gUmyZle#x1Q)5d6e{jK{^dJ&5>L}wkx=ovf1bfx}!x%?>`#uE6c"
    b")!AH}RD{+xUlaaKo-0Uk$#`Ovr{6~&dddRDJ~RZcKHQ2kN=O1R;Nce{>IwW>99`TTKu_c*!^(o!7zt%QS}?1PW$ef>S`CcFMKDE)"
    b"FuEeY><*T&<tUQf%MLXP{T3CGHz!VDBo7boe05jq966ul#<iaE9f_pi2jG!*%JzZFRx3W1PMPf`w(TJ3Yq^u_i&+lJBkTIj9lJ9i"
    b"(j6l)5`};ZXMU6&ilKs!&X*v~Ebu(`NHGv+!{#ZQ>FzbS1yRQ1l$HDUw`>FS#{W@7pNhce?kR3+g8o3rT8u5bxTQtmGrwCths&kE"
    b"ebFOYkU)P3mNGzAu#K+~<u_;RNIal_*LWw&*R=IJId$<VX07L%9)u%sG+D8PVyhbDil&J{4Vod+8*?TGq%{KQwl=wV)2Mpq5(1B@"
    b"*yqJJ_8YY{fQ9){WTFu9R$P=E*&oM?#OM*($DEm+ZQ3YWL)R)(BGRnGVrX4NlSVk_yeARwxO(Dqely7?dMz>{9=lMjX~<zwJ)pp%"
    b"8`^^Sxk_MD8R5v3_{R&daV6Y=-k2)cx79IJouWSns|ezf!lHp`ZPquhsg#_&)5QlzkewR92Hd?vnV9DF!5gKRDv*)thBv+HS*b~Y"
    b"$SRW&-+BmxBp8>RzSy!grfsGF05+dV&7y*T(6mo_XJzB0-9t-TmpFGjPuXeU4G!6iYWYIXaYme){JP#&@Pa2^l`%@F{lN-llmEPa"
    b"G)B>pWOEsjjyJ3Rh4CO>=tLfLMMrX%vHs?<4hhl^6loRRJ0y!e{$ads+DBT@nL2I;+px6B@WcT63KZ5an_G@o#T`fX&s}N5fD93P"
    b"R4hpuP?MdLZacKHT87y*y^{Zojq}ZPHnErC!%@RB8v)2^HPHXko1c18;HXAp(G`?~_!;JQ09Pbu*jJ+G5Vf}`*wRp>&2KD-&>MOY"
    b"VulncgO_)iwn!Rh(=^IsiG(Dr;3m)zZx(->RUkaNk-v@#bNPBKyfO6R{&#{VdQ4xgHC)aReJ(C@b;j?n<uWmqm;e{sYR@xej{QV="
    b"tJ%K2>)4Y8g%WjiK~S0>AJfHgjS|H2uc*l}_u8EMSO;}B0_;i-)~%ow3|N4!?71d8-dy9*fH_5{V<MFD8<W|(t|vp^a^Acz9FxwJ"
    b"^3DMC2^+&a>Ds*jgIzm_6^C&)F(bBTonLtCgB89xQ)duF+?FjiX3eF1LTPPA>?hk+)w`mD!?-%zTKBk2qlq!lgxQ}omPdY6G7fH@"
    b"O@OV0rE65y*<4dG2Yd`(d9tdX_n3cJ2=~XS(cr9#X0zhAg61YjP*U0;3LQvF*8xNHc5fJOZE)Gsd6VC54zAlC4^N+NN@JhSe2rxb"
    b"1DYS0B%EV>E&95M96X4ys~Bfd7chLd9IP3K;LH|2TgJ656x9LgMe~t!D}m|*GT(XyIZSv=_7=lbzzD<BMt+<6a@{-NSV_w#CAHnn"
    b"Q$es}k=m_UD1B>_--}jKDFzppy3nMB=j$vUB_{vetAJL&T`L&EpuGk;<}-Ymd``%K^-)1K#|{0my+-E~jySh@$q}ygzz@p!J_Lq-"
    b"WKn~2#9+Q^>N<FBH&%r%KzJNI`$mXRAr+&lw#nJ6e1~y`lKOc#nKf5(`A+wH_A!5P|4G`J$mA66EqBrPEGvlkIw0gRxmAME&T_Pp"
    b"2AsY#6B8g~NFDyr2`5w@c$QRf%mEK{=slP%&Yn0|*-e9U7kTYd{uZ!yJi4f{BdOy+9I?D@pmM^OwMPY?pdkHq41&E+oZ-<GvkRu("
    b")dFY{WZ6UhAQGNr3;SgvV3XxY2pRA)G}oqk$z&U!1dkopmXXH~F|ONjmnqX4en?v5^QowTYLIa_NKq}T8wdq|uqQMvAw$X)xqF@u"
    b"Mz~uFWkcaTpW?>W+7-P-W@02(c^udrpJ`FGX9hH}yQ6IeP9WQqMRFsJpe%njnkuBdk*g3CpMn!C#{4!r*++wS|HZYUBa*+EoHKkL"
    b"LX)D2={?#X5dCS+)t(389oZI~`Wck--6A;Y|BdEzpZSU~SL$Bq8FEl`u)4DcJ-LrJeT+JGB|5iGede*sqy(G=G8FxE)||2-=r^w9"
    b"7sG}{n;0>ftdEz+_t!oY>E-BGIm*i%9PC*S4U37$Qx@=@WFx58fAezsrq(5H4p`e|@UJN0De{qO2eH)?3cNjfG8Eg@Y}lUNJ^bys"
    b";r7DEM$py?T0SMcT1$}GL-o*CAbwZ79OZ3qjE}m&y4|I#4AN)=gtRc_&`CT8J%YVJ;PkB<TS?)olru9+1#-FeZnz)Ph>^P@PoRdi"
    b"`HFn#dbKwXyi!DwQz$%`C6qQb#{y6}oURfUY4-+e|HpGqunLBZoqk1Pdu1DrF||cmjJVPy-mDit8psgyVErA|4G?a3QGRvrOk5dn"
    b";xFM)otvEV4i706VAQpVF`RznorG#t-&)&ypK%a)*Irc7uK_+t(+=|AXxQ{>>t9{#224c}L+y5eiJ7##SYha!A^=T(;Pj=i2`H{q"
    b"hUdHRM7~gN;{~4-02~g3MOjd(n47|_pmeu&<CSzhwzN#j1TvrjG3990n*qTg|C@&*0loI64v25w>@%_;^-P^No$5!msoDt}pt%BS"
    b"xXfK%mo*l#4IF*9F0JTwyW(AoK&ZR}HN<2|uV*^mj|B6*vn_A#&5r(qv5R7<(p{HN0<faISW36`)K3pb{}pZcYeT60o5`ZI@dIDe"
    b"KZl$)v~bSMv682~dfioObF0*?{~4~L6AM?(#u|6v?@_&)#x)v$XEP&~ZaLD7+r<Yfu%!;ID|Q@S#j~)lQiLZb_1_MoQsC`j!HutA"
    b"2yww?0MkkuDI+px^M7L={))6*pOaE({&VoRa5gs`+>da#X=C-niRed`@)42`o|q}Z!%DRn!VV!z>IjJyY1RK~%6HNW?1m!!N}}a>"
    b"_|NZ%`K84qD!>cCvqo!*h-r+}YB-jg%VoBE3?Q189`6@XBCgYM`1SR3Z=K3WF4Sz)W9PliRq9Jh4_uw&mdXn1b1Cs6F~I|trQP5|"
    b"lKnixe?v01XA3wdvx3mvX*zF}JIDw_U`LU2%Ytu<oMNr}YEI+`txVG^jFpX;AtdjBSMGfBQ*`$r5BBwzjs=#T&I}&zUOq}M16y?i"
    b"v~s3uhgpN8Pjuy6s2CL6*xDB_V~v%Qx%d~fR|y%7c&|4&YS`&!HOM=`>ySj)8Y43FFc)lkEmuG2b-G$8dueF||IG!H;o2@3+E07$"
    b">pf&+CE}M#!ibXtgQj&-t#MZ)4PNZj<~owDvc=@~zr%|5aOI2RgUP-#t?K(+z+;_uP+lH3qj=%E7K4sPanxd9jXLOU6q+xm)Py&u"
    b"C^^@m1>G(hJh7(+wjH4(U{i$)|4v1j8M1@x@c1dWyL73<m~FthcHB803NZbG&aP?Ky)|9wCFb*?Hy?b1(2~-+p4)X%jUo33hnK>e"
    b"C`^VPk+Ed0x!ao^;Y0;gamLTGy|k+yQ@P>AH4Gg)nO-ZvFtEZwT7U_9_XJLH39}%@_;U38@=PLnC(UYRyunkojaLRebE)7e2#eA8"
    b";I#i`!3P#lrixd6+Xch&=>f@8mR3BfPS|_2bZ$1@U@fNU3E%jTXB}}-D2qRr4qxjIs{`aUaZjdGK@opii0PpOh=weFOnBijm9-_H"
    b"Jxa9)tS2H*n~|_wVGl6@RTCvo>?Y?j9-lOE^Ynv!A}dbicX@sJAyE9tig9!Pj%Q$Gg+1FQAao4tQCy;$E?p$K&ihoq_J4|5kD)~a"
    b"w8ROONjs`p!KlLSQ<Nk6z{<RvCzgdu7?nXATbB#SIm2QoUS5coK_^q3`c-YAE#TJljmA$sEzDawfnP>*GB8{V1(#GT_=i6jN%?LG"
    b"btr~$I{J`jB$@X|vVmpvqgy|DfFOaH;?Tre=19P5Yg^o^4=j<>gdUp30y^G!rO1GOK{GaCjL5XKhwlz6<2^vxE4-qDh1BAS9rj$~"
    b"Sm%Cg62Sg`GLaS;PYe9(ku4CaY#IIw5B)jsxvWOze1ccNZq37azKA*Xx<sRk?BZ5n7)B-8?GE?!paolywSFUIKP!=>bj1bXLv7>)"
    b"5^>B`ABNm-Ga_MhKXmGHq_u_K#Jh|RXOSKu^_Ml;C7F#4E+sb6n4jgRjDNg*8jU;z&WZWg?qHS7Vn(t0r)&w&N0MV7saqC_aH{Di"
    b"^-VY5r}v9aM*>%cH<&8~Yj$@>UC^J*X4Gi8wwrzyNooU<j61Ya{}}Ijf|9D&5UPwjFL8wsrzIM<Y6=GAteFQZVK<e`xt>pPdG^`}"
    b"w6@&&1$b$c^x2?O--SuG?^XBdAt5yWq~YD8@fLu?EN@Sm<e9(lsiMu%9^6AhzZg}I@nzs=-%)ifs8a3Rz}6!EW7Ts_1P~qR4Tl*}"
    b"TE~EYjZ}6dteqRpq+(V&w2cr@bPBHvDPawF+W`8;ZQHD6LE0(Jy4-T!ipY(HtU7U@)SlQ+9-^juhu_DqS4y*Jq3t`3LL?&=eLLy9"
    b"B}r+m`MI(USVa{=<){_(S|j;(M5Rg5H|UQ8lBjw*^*6NIF_1d4<(=0mKMWm%z?s^F3@;)p?oeuapWhGHeKv~^tk+G5?@cn(CDdD-"
    b"F5&&U+zul{i)T1Su7Z)6J9Ev_CIayztEnA^3fN6(d(J`-g#r&ALb34TiLm-0<@sK3Rn_S5n@pB^1-e!Ei{a>4i%W0xJs_*8G-~4x"
    b"oD!}Fmhv+*tm*#g5wicw-4iWLfS1_z_Vur_DDxAP0-=?KXn4dY`jszr4{sf>p7L=*S@yCG#WvZ=ckiD^bW(M$`E*c|Su;&WXZGjo"
    b"d?dU56}ZQO5q7bfjtO37erR!Be`RRX4`azu=VLy|dcuj!ON|ZH+=8#uReOwmK${s9O@AP7FW>!2j~UpdUz-#&zeA!%57@UTIx!$k"
    b"04hoCi?@~Shqv6oe?p8*P+TK<;Z>n<BQAwiN28bgYG78xm;W5O0UJCy<x^7ugq=1YQr!X)*$%7~V~RvJkWdTT@?5Ub6TA}1VPhCA"
    b"O`ZOp*_icoAqw^hmD50sLA?%ae7j$g&r_m$cyZ>{%d$)=6}OMt;LejI1oO6=h9Cj5swUy6isALTi^%YG{H)vkR*ZMZR9)iQ@D6jb"
    b"r<Hu>BOyp~LJW3$&JOMs)gQL>_|t466}!58Pf};Hpk7o#F$9<088SjTZh$g*=6mxnGG=5mPTU)x(QXKzA{tpd+8ULnD%7fQnhI|f"
    b"?d~mjdI4gBSA{%3RVqbVFQXyV=fvexie5cn?>uADV9o-<0DT$nB6yQDGUJ0ikyQ!c7WGeQXnPnq01f248!UI{=r8WeiR<C0GxJej"
    b"^r1CahNFW@BB)Rf`4V#>Fqn!a<_R>F-sK^M@ZfPTd~#Nrf1m)I(tDy4EM32>#%wFDTiF#fn9}=K=6!u3un?NA$d6~omy~-H@2JHq"
    b"38>#wg$KU&di)9e*)L+am>40#uw70qhh6pSFG<!5S0z$FLT7bCq=V8&pyL=Bbon515+NoS$wL`u{VpZw@VGPln_^xa>i=J2w6fKA"
    b"Dr72FiUKR&w+%*r3bL#nX$Fyx<FDXyFw`q6*!L1jOw>yoQQMAEvL69BQK#IWw|cm_IeW)*D9!14+HuUDR9Ip|yFQ-D`OUKYQgym1"
    b"HLdxXqY$Pin^zkIu=2I&j7|%pwZ4lUUcP6`weI0HEj}!(c?`BlaeJ70Xs$+M-!5wKOJC(kDL=m6dO<A2FedpAc5laU0=aRpwRPfb"
    b"Mdkj_9YHQ}4w&LC05M0X*^)fpCf@AC44~kN2yt^Z4}*tj)9Vrc!uBZlmCCi<5?Dr2^LzVF8uguOIr{f(PU}}%V)>r4=fwfFx(Cij"
    b"R_m>Wk7F5@H}~tEJocujDJwSzBZO4E_SPzrZozueFvu+^Ik2Y@N(vlaI*aHdSk+3*Ae?0zF8hLhzQb4;J@FjrLFcCmsaHQGZe6?1"
    b"P^N8DIgy3*YHDskaap%dUt^x&Bb9W1FL?(Ub*brZ4W@jaAQpA>AT+8hP5hhfS$ED_jDc@cdr}F*tib^bE8S4yr#N%+MxI!1;3tF$"
    b"RaNPZ58uA(ebACa-v%|z5Ge=p{hmq0rf~8??S~heKH8C2lYS+z#;DW9_yZ8A3^@&wFith)1y3`&-Tf#$6mj5*9YC0zMD|Zm3S%Pf"
    b"wp>+4uLG0IQc9g5xQ`bHhxf1tq{Ai1G8nLMbzj1TOA3n?SKk}RYx|M$hWnHg2_ynT5{eLQJr5yEByCZ_yrp@GNF1G;a&*ZQ{tKrP"
    b"iC(MP`RkHA&Su3D-OavDxE2jEI;ljhB4zl2avfqaKIi0F951L6-40(g;h0+YU>`=Y@o+ot7Te|W(4s|;eCJltvUzRk2`@YR&nG(n"
    b";AJlbb}peT3y~mq)!GjnWx~|Di?#RU`#zL>D)Shv+rtiN+9@Bs^Sr`Q=5E`Q<4b<%<^wIvCw<?#_KxwT`~wJ4o|B<0u+w*mXq0Q_"
    b"s6{-bJYfL3ltK0*QO6NuE^zBTdd<vG?W-uVBg<o%d4}WEyO1r&W-OAu3y{r?*`IrF5&0&=^=k+4k8q01K*oFpBjvQuswFI9Ctx5d"
    b"mlLS0$vo<V9o2jkR6?%A+cH|qA)7F%{scbh?y?-)N8hdOQJ9bwStN6FD!7{4_w;8Z-=<~3;jWns)K?XLR@e@7uyfhB6$oRp4yiP;"
    b"DrBm?_R*p8U4TZtg}a?e^;nJj2cOFHpn8V*9+p;%Sv<qY!YQQL$q(FP&w65a3vl2Uu@^2@aqpI>8BcJl5+S^b<NUs=r@Mf|DWnM7"
    b"Yi%<~Xz`Qmx~{AznOc?l`=xfzvfX-SPWP8`2JJLcmoQsr*{;`NphroD7_s_#+b>j^>h|%yBESn6h36<70_qNwbf)AqoYF2Q|6T{V"
    b"9a{hs8%Om=Wh80>1$scGZk_it<}>L)oipl#BYeexf>yWBF^|=u)>ElV{wbtv$_kxFG}&n#3pmt6&#s~7!)nlsz|?%^aY-7Fk&~d|"
    b"M%WD9_NM`0YDK!V;KI9NrY(>Ddqj6w3-5IeJY+q)(98NwQWj^kp=2x6M}P{RVal{B-Q&C@*Y9nJZk<$i<{ZUg`*CaheW#;$SEB~3"
    b"50MpR?^W$Sptr4QB(+PJkkS$-YiD`Yzp&z0j`@ABt@tuF4-~BkA68)X+-Nel11Z^}6&ybc-EnQ0t$#&`rC5N#D2eN2xG!X_lBI>U"
    b"2Y09$MbU@e5SY`zSpO-#FhZl@2rdg`D*+67G=!H*-z(=zFyewEiF(uIwlfz2kMwU!xZ6SnMOd^S!|ZS<DAtt<A24ZwRTa}~gz8LR"
    b"gRZEi+q^{5OZ8rmFZp^GoQU&@7iH>YQecOk`oRtq>CzBPHNo(28DN7J%73Be4e}sBBHlUL!ZuxfC>BxK>A=zqM;5sd*r+8~I`e;V"
    b"wi;b@1hgwDBK#ocohokjmUoqes(rw2<!V2J$R>V_^95;shRxU3={SBpgmDg(QnP6UO3vlfDcI70kQ)3>2j*(%U#Nz!;IfwS*W5mK"
    b"M4}Y-hnB@MZ~r*AEj_bcr=4wcTV}Zj8D=g8Zm$~<c1Ra`2PEy4_R*x*dC&>NS__HPW$Y<>u#ue`h2z#ZbvbL9ST&!EnA^Tb`i-ZW"
    b";HbqR+ii&_UQJC4FL|k(S{F1D0|H~EtVp?eA^TQ`p)owyUeFf2`u#wr-4r>JU~VbMmP|LdJia6exT`*%<!u`uqmU_w$1uyvr$R^n"
    b"gf*me#J`_sBP>m`g=IwDrCXgQ*Nb!~Z=OtJcHHCaLFnhnn2Qr_#@Rt~c@{^Z?8^5>_Vou}Nip_twSnO7$v<tC`dA+%*F50(2#pQ("
    b"gQs&`(vh~=(HXKv<b=jfWs5V689}C!^K#Q%ild2#`%#Y8x%oTyHWPh?PuIQ@GZtoHDR$QeO-C)HFTc`@)5HnJrX5E6MtyLKbYLYV"
    b"W*aYwR5pj-CT5g=e<zz8eZJmeFOlX;BdsRl5oV#6DvZ49XgIsWyz>ABr;hx%{j8}sxfhy7R5IiBBJO1bT-fbG`PTMD(40?BD_I8~"
    b"BQm}~l&F3ns^&*ihk;t=nXxA5j00(nkC&@%NWz)!0l)U(9!O)b@X))pK)#7rnrhj|ORe+Q`>>t0NbU=N5+NVF{2gdEAo;a`Gk*#O"
    b"xo2HPh&Rd;<U{0)2k=fiiQ7UnRWM8JUr}mDxZOF7kF6i0YQac~mxlqQ1L2Hin<&$NuiF?*^4*J@%ip{(zs<TQ_Hp{?2wka0lG#<U"
    b"g_y3@@dXK?b0jMm(8T0HN?P`7iM<MLAwZ6)X@>)iw4GlK>;HxtvA;K|1aI#b_@4O&9tVZzYnKRtlsc~JbQ(g0+#Ep-?pX!TBii0p"
    b"vv$u6F!?%5X6c}cWB<u?c18+ESRQ0_=F#P)ga{KRXECE1PI#kDG?V&DK9Y_?$|@r8@2i}$ox$&bs8?1kVtIWYMSxVR0JDGva|dKN"
    b"L4t2^>NL}JL-R<YLma@3Idp*-5cdw5J`$S@TI!3X=ZP~h*qKLxjQDIM&X}f8kKlEQyV@&|*w+}*%k)7c8P^C0T`1xRviH?L*2sLK"
    b"5A-@(agG^x&$TPjfxBs&Ba=vrSJnpIK`<vcuk_%6P+Izk9%U5qiK{T3cpP&~CGTt0)P_WqW!fy(Y4C{%bf>v%^5rKr4RPsJ<nk4M"
    b"ndZUjsosQXI%NVpb75PiP*e^K^4U>X^VWuvRe1--YoBtO5Xxx*6jLp?_H9CS`Nf+cJ=E<%w%Z@*IK`b4<Ol~YjaF~%L^mKZJJrNH"
    b"anerocV@E0sTZi5MwI{)6_w`~3p;KY=_3aOeEYQJmGh=1e!d5gpuh)+@MV#hyGV)<)$i%P6%<24cep|FQwZN<x$xYbTE!E~>c4`c"
    b"8AdAy<`_gVy8q+6gR$@@vTIejLASBs$lTyJ7>%mB%zra-L)(FsMH7b*$_e77yl<n!4MO1Nyq##<INC%|CdTgtj(iC%5;Q$V7m46B"
    b"&gHfNzl}|R=4lVeB;O07wN>d7Zy(?-#{YfHf<Y19;3i6^q?W)MZR*O1F-~wUqzp9H6Ewu{=s~}Cm&&MM4Vxqa)eZL47UVwXbfg(v"
    b"^>3ACiI#Lx+f6Pztn@>zUP$S5xx9e5)S}}E9$z(zxNSz74H3@N`U5S?U?%n(_!EaXQZ<#XW&|LX$HCa$wHTSvWqEiK7z!ov`NhLm"
    b"YNOr{o8MJ=gpa&cf75`q9RfPn@)jzc@fA~uR|(l^`BxAT`+zfE)I$M*mo1~y+N>4lQ|G(IOSz$TKXZt!-`s7Q*DTLL9n0tubOwbm"
    b"MPm5;>snhQSH72y|G+C*cxj%tid;JNOYlI;0c7N^2r5SABtz-f+XkO`Tcy~ZFyHEqfN{J&fq`>PerW{raym+7<|4^sYYXM<big*w"
    b"ox!9`X?&*sxa-5+c_LdEGdpjc<IPtIsFXM!;YlR-vMtV1$$BRy2b_ps`Y`|#@Uj{BQi4waEm9037R^5Wz|thhR4A9^>}%Iv+tw8E"
    b"2LoYZ5}iB~4sUuiJTk}O_^^K7uV1c5Cw7A8g&i~9JsvuC0L%s7KE|+xqrxF7e-uZgO!7uI9E`bc1`T6%{Y2&p3eG2z=|qpM1tEaQ"
    b"B%-4UrvppS=ZLELO@mPC9$_qU-Q@WSBt5KW0?R61x8KY0U?o|+Hf%`U$EsOFvoaa`Bf`sk)3(>C3~Zql_wjO({#IT9h6>OdQF}yC"
    b"1fi{S=LK#4qw;w&51t-3+QZC=d=_KD!ff;#-m+E;@j_+>sL{8`^||QLFixt!&<_c?$+ppbjx#Z03*rXC?<B0w9<!p%iyE_$aEybS"
    b"6-ag}5@}2qhMNqtFi%J1H0KQABeL*G+eK3|<M^3Pq0Xiy>k|ys5KIB^p5usc(e;E*RqYwVtRYP4TmJG+DV>O)PWGaKSd8s3*=(5x"
    b"2o$b<TrVq~hQ7pWf{x<gIOidPHW-z(cV>$xs7+cg98S_nVf}#$yRd}gle_AAw}WiB8pV-7TCd@wejGgs?+54N#j`)QDX-1L0i8s$"
    b"=W9fL!iqxk)D^O$nd?K^(1+!V+@%%NNAx@arr^*-g2(by84~tfGR!2f!_@d@no{6}nX`pbP%GXUiKLy8fCeL4FdRXD2_ks|&jOAX"
    b"{E<vC1&<5HKQ&ZC!kNDYhW?U`=iVQeO?27)#o+8SM;{>(<a6Uy#}2e)G4o1KjdP1x-A_kan)=T}X+9L5L2ZI}J+om#>-a6%l7Bft"
    b"Iv@8a*(6qu-bO;*A}FYfdwkKT1i7WM4F|sG--K9x#`u)Jk}`$38irt#j4A1Dn9qvs<F$|LZ^9y<d&w{IoKJomqh6MSBl+s)IDFs_"
    b"@74WRp(+92C@E<3He>5jgswtdxeKl4JDEbu1)aMlO5SxbRxVyka;+jR!%ScuKG%ka#6~_!Qtgv&C}SRHx2u&X2C?NXMD(4rL`QR1"
    b"b}-aMnrTU<cQ4P6C6JTMTM^wY@HM*$mtda;?*`<zcDM21rvC^?|3P<$3}6?$b(*ux;+7M9&cbE+fo_F~?6aGv99IdtlCm?wr*3VD"
    b"qv=CEl2D@5g4gS6=JO;o&M5<f!QYNndTp`C+Tk|Z^Iw={<x7R(0TPU+b^(o5H%(<Xz{P)^Jmkn}X%Vz75S6d<hR|Z}+_>0Vac7RV"
    b"*mbY-5+E?+?E&a1WdOX{2PJZKF%f3siA9;Cvn#t~=1|Q|Bbjy`3rvO<Sp>ZBO*sz8v#sHH?q>jRC1%+=`K*llS@%%ovgFYoGgZ95"
    b"@3&B^N4~_Z`D^Dj42;6r)T$?<DOd$fn503MM8-wfcGDlZK_69GoOKZZiQTkGso{uuQ-gjjD;yTUzWinjxK|~IX0319XK}>UbcgEI"
    b"`Freo4mf&KEKNU0n{Z5~F4YHd!|XP#cY(z_n+N8*zSaAevRIGB=>|)Sb_#G;`;`}R`X@E(52ZO;(X7zK5t4JLp<iyuQ#Ul3CWy#m"
    b"t}@i8T*?Bw&M1)t2@0L)x6m>BJsJ6Gmej$W8P3r0|0e@&opl3M$#awF7ie9$o3GLN?5Ys6(62_M*lwHxwmE05Vxuql)cJyjY}X;Q"
    b"d@?(l#>2gq%A`o}FpJV+C}C(>v9zH&eBIiqiI5O|LBe;J#{sk=BeXR49@9eGo1=`iN`BZ6{WKJkzGXwS8IiI}B2z*2*ybP9eH=NZ"
    b"JYG32=Smi~omzM^N!SrX>t8i$0QW^URPxz$^kKA<`JPjlZ}tu`XhzL#t0%}@nh*0py=;L9m?B<yM^`=9(@lFhEi|y2P;F)0-&qbz"
    b"pXQbky_g;%K3`Sev_`p=+9Y&@Bz#Zi6g6@Wup^FtA76YksB>h4JgJMISKCDFb({#S##}AW3yQ=Ziir>lKNFJ!^2b-j;}X6*^PoC*"
    b"9lpK*KHHp-_pcCHvm9!{C-Xuj?v{%>342A0xa`u(IHTkhaNO%;!YB%S0P^aXc2`x@yQY=6Wfb%3B&BF!(k9mCLMJdAUi5H7_h*~c"
    b"fM?mx3fayka_DzvLX772Y-24Ze7kVSk%_xC<KBo1Kqb6ic5Z6x03@mTjpkD?ZoAcW=8gbXV{-<PY}ope@YcI^wm>mi`Jh!9?o9$S"
    b"@hPVg7Kk!4xiGQX>G%~Izve}U56cjE^9ckf3{b9u4sN*@u{DIb+kJfem;*S5wMF>yO<|+9gNC1py*vZ?i_t5T(MSm+kx+VjIHlKv"
    b"il@;PJ7+Nn5lo0s=ongmdc^2mGNWJ)^zAbH6rOeuW)nVCrf__4b-{|>>r2G+*^kYja08oL%zFgDI|x^=!g7Dpu7m=RkbidD!vp!c"
    b"6YyHW&`@TBPvE!Wc18CRGNqV{a4#Z>nvb1|WqCzLwOA}Sv9Rz$-uf5(_^Lqf$md=fI-~OoGr)f(*FA5Ir-%g#`?E;^3liMGFRPR&"
    b"7~3=g!j@|bfm6$lIldD~PpkLx5~Sx`@G&@P`*iBNd1dUsDa79M^0o9Ob`~33^-O;}6~sGkvt$I`*8g3>Cl!^wyK-S{v2i^g8RHOK"
    b"EM3P0AJ*^8bn=Te-nCQR`8y9E>T+1j7Gsrb0<I5u?+<l}8MOGr4JXrRUUd>2Oc_8kEuwl=44ukVDb1f0VqSGD1KuVLvTt8rX9bA4"
    b"rtE@RO(2yl3;J~22Q*qq(7{Rl1?}G{=B~y+X7XYe?r}A_(Z>TdNx|z&Xv^wv9XmH88H?vr+l^1cKw>#%7#eZkVFsC=VRe+A^}c~D"
    b"u;|U*REVs({W^JYi)(a+J4?xow#CK}IFKL{32iI;tva^5;8Sj2-<i4vfd`RL^2G~cW|J6A-IKP|Hhlk9EnuXKB*I2MGUowZ(hvuf"
    b"I20o?Qh>0u%W~7r*F2*)XbZh~p&}zi1gNoKgQvYQBbztYR5cn@3=thzF!Hz||H_tXsuGxI3+FdIT^8kXq5l^35eALb^R(HcwBsZ~"
    b"rRwOu6pG3G!wR_8BhyHTEMS~kmAN;Mt5!ifoHsd8pY>r4mpHmNB6=NN$${U~oueo}+yp4Jz@L=Hbct92ww{IY5QF{FVA7|v%R2U("
    b"+hA<Yzu;A*%ROXpN0TaW&9MbR4?}z9kIglQl>W04Tt+YFSd4v``iq+Kw)dTE*OGfGI8a%PxF|kc5h`U}wo<hxzciuH{<q&&#tROq"
    b"QArZnTWb+ppS4*3%R|=3*oU$k<+-$7K_di)(H4KgS=D5*5K9gjE64kfgl{lv-kYP=z3Z)tkZEkDB25bT&=<G$X+9S7)kK4@OijM`"
    b"R_@4K-oBhregVi>w7wjA10_J3_L;&ar9})|zW|pDax0R-n5<*5!L99bSu#0K{}|<w`w{4&ymir_ws|Hbhpk0El<f^Gi1%RTe$Zae"
    b"^}!>}Lfa+VsX4)ko|BONykMGyv3g~yVT87nxiN3&Kf=RAp$o{m>ET%$mHWe`!N{8V3ImXCIdRGOwSyR%d=TTo^xVYhX;X|aib<7c"
    b"k%|G{VwtLX-+^_-5b#YIHyTJ9R{6=KVlXpubC_X%(9{#|OY^6}vzq9#yz0HnFE;$!jZ=4@9<q-&<Ws(HeLkOSxwxW1Z0e3K9pqfJ"
    b"3j;4g!u;mN8ToR1zvEQOxupYgpEH<I@N8_6mP6gq@^?cNiaR#Ke`ewxYFg{Qzo7P$<(4KUKxDe6rw%z}5_#OcczM>IL5cxI#`nUR"
    b"w=1oR%n~eq1|0D9B*7ZScTu_IY+*L1%n0gAPHYJ09?l5_nScvl0L6N}O8st}``06p@q<xw*2&-m-4H`<Z7IA_SjoH%H&|%GrB`k~"
    b"Wr|MGa3e+?!s7W5bhyef`1f3CuJTXwy_!6W{A0Mw+tkV$#&Hv2WiZPygA-yIS|ZTYH}L?gcr}`n0d{^|xds7F*kKx^iAiryy>Ccy"
    b"R8r-W_JPXdc;PYi@3aM;xh~gNM932O-#Oj&)TSqj)@aS<FXQT@JJ`EYcylG1PK%L@gV0~hYAx<fW5{oGRAIiV#~mUB^E$7ZD+@>W"
    b"SFSc(aIc?=8x<M{Twlxse_&i2iys*Ip4*SNJ!^oIJau`RZnBGe=uzOFD8`xTXqU}QJUuN#!@$P^%D_bDw`Ap-r#A@myjT2=OY~Z1"
    b"eT-X6x|YtnchL^bitdyMIt53|=AMQ4?nXiHQ&;O~N6xSO@gh(xM#C<=mDHbz1l|hyQortVp;>0%1Zk5Qf28T^^Mif)kVSUL&+Dir"
    b"bmZiW=UJsK41HaHJlam5))c|8e`gAp)Gij-U5HWB30fZTVK;FUIuCzr2l`#JOX#rs=@x6}@XyWu@66GBGj;&O^w_@9F*iB3KFB^3"
    b"(-sl<Cjld6fkDeSPh}zyqw;HiI#SB0MN5G|dk<x%zQjp53-IJW<S?2STF&k#u*a<8iMO;?D0cZV$hiDMy@mOQ<LvKy($C3CY~R|u"
    b"q1OcYqMJ`%zZ4H9Va~Fe!<$bW_a-2(m33V(<-jsiNuWnfwZGJT6g48jK`gYQ&;2_d?N||~rhN&p{sQhm$x)o7cFz`fKN>qbbM>eR"
    b"Z|`LC-P$z^6Iqeh3~qq8z`uk(Pl#3rb&n>)aRngY6$g&Xe0SXc62~0vt!(g3k@#Dp7N|(g3s-N^oqe2|p_1THj`bF|Lb_1V0vm6u"
    b"i+lDuiokc)bhGWOhqm@|OdtaLBpTYZWW?{c6V(Z$#XhRaw?!zz2T~Zlh7P<CORx>Q^DVk_-8<l^Rl+db34;f&5~@6Z)JQ22MTDq4"
    b">N_1Cq4mXRBfQ<5t4T<~$6z#<_rW>7{<-Yq9mFHQ|B6h9<IUrg(?#Ju%`GtiuHf{P3{i9eI;Ka;^1a^1m_bN#qi85!Qn<9FDhNRK"
    b")T7o^D1WImG>AG_jZR+MEW}|D-5~$`{w(q_o}k(+$q1ft_to9;$k~<oiBb~YDKKQ_pzUo)CC=YabBBRU=Y{Cj6%aMsTVy#vFVqs~"
    b"a{c9QG}m<y>EY_U<u_Lemb_|x@EOBF*ITMgBE&6B`Z3ei!i;Q!C)eIRg!qLwo3r6j5rr6mr6xxSIz2nUOR7KKunPfwvCls&*LQ=B"
    b"54G)NTiw=gmj;3@_zfT(s5`zU(!G?%v?@#x53?QV=%1ZSoB|vAt1Jf)gp4fqi#m#Dvew%9YKjPc=WWWX%AdeKPMlG8qYXw8mqj!1"
    b"{de>iG)`ImO5GoY@OR!{LnDg=^lxvY-%WIuzBC6$w7`U*^~-Z3SSOa>ka8TFExXVacq~F?+F#Uv4tLgi$Omd0aVw1bJ~Px#j71-Q"
    b"uRIn#-~=M^s1J!oS4Zq{74D$OVNl)kDV%uQi(s+m<E4;|jgwir7fz{kGwxxVQt+ydfsgWdPYnUzZezMWDeuvZKT2wZ&T9~}pvz*|"
    b"%9kdAFlp;S`R?a4>Y(5o<bJUP#X@j6^vEe^8XjK2B7mZ3X#|KqUQ|F0n{6)LbUZ{RB?XBd*C5)!be1#%z1lBwOhPKlO~^WY07f8h"
    b"T43=p{-~w1rD!T<123Ljv{`GrsTDDiM{oyHj*lJgtu-uRNhZm3@4z^cAy93)VK?Bi#k2KVetoZf*~PtF6<+C7Zve@l5f!{MCc8Ox"
    b"qcNGFAh96?b~DdS(J{2aLR2-PheRs-e!fL#^b)@iBCt!m3PbKZ4*eoWOFvAitBVD{PO+*i;2_>Ef>cB&k1R*=SVkyfR|Yl=UaWyy"
    b"<wKH@?sgW9mv5<hwtDiMMVE@aJYCp7U;jkOybX&KGoC$K0hE88s{5^&KN01VFG$mxd$u|}a>&thDghqThv;70hUWNx0S4x4MX~Zo"
    b"*FV`%KSerz2XSQyX?63kW2>cPGAtv(tf)#2=ZAV(u**P3^t$PN|GJKT^vJ*<DxQvjY6cM-joh91W*>%%ekBXwYf>vNi@SS2eT}(3"
    b"+M*vqun7;C%h?T9VBLo0yDXlL-a>gi%%<1O4e3Ysk`z%QO;whDNF%t*Csch+5+y@Rl&bRdpp-;T^CZ@vrZI5GHV?|_g_Iko0u+mI"
    b"#4_V#bpYPMD_?2CQs3!yNv^E#1G0l$ne{W;7-HfV^E|F6uE7RRmcvE~QJ`z6Eal42ewgPP-AG7})nNp=Rq0fTp<ISYy9jM?lUa{C"
    b"he%CQFqK`_E4&I5yD$LJ-@@4yvGyMo{>xx<&%1y7{2zZC6~Z~#wx?^||4%XJvA4oJfM*Jtt%8A^4G}<)&8cnM<nct(R^YU=*nq~M"
    b"Cyj!UQ+Rtc;#7+V&6@qD<C6%t(6g)08CWxl{$3IQAItDWoH}V=#JDXNjLwK_TH$a753za9aigzZqmxha&2+bhOol;uV^Qsyl(#jI"
    b";ec+E!n|~y8zaH*&^9p3cK=_Dkj0V8Ix(c~<$qO*?y^w;yNFs}nK%i#P)KUu>leGp>yAA?K7S>I*%@%~=IK5}YNF3D{5HmLiS(ZV"
    b"(d4Ph8U6y>VWffCU-D{C;lX9|*VsPD{B##mOOpe`c)~VgdYYYdHN7?XSK@gBd>&S~M^0%^n#t=*0VKvHfirAahgHfWKOGeVb1c5^"
    b"-~5-7;_as}nD87Qc0h*u0C~rM9>-Ll%`U_9UygE+_ZJ90SPU&1%-l}hnN!3kLNvz|Dd{?aA3~ag>^N4KZL~kA^c@_y7=x{WOhr1v"
    b")rGPCduy!28_KzuK#JedF4YvAwcK_lcdRyl!FfGo<p%EgauYz|h$Gv5Fx)iN!b(HPwZZUb-vuQ$&A0ZiH$6T;1)>Vs`v^v16t7A{"
    b"bjm6fa-`05@9_Kg;!8*VSArTYo^6Y3XK_mIJ7s@IjN;Elu$zaif4>w=(i}TPxrW}iUmuS_e+rP}S+o67Ib6l*>MFt#-V;yGSf`LH"
    b"ZPrl`vN^KvIJu~}nS1U`dE4TlxQe##-!As5-2Dba4Hwaz!JWypuZ)z?jVT|}8#2Ilac)Xt9c&tnxzB)S+*#*S4e104dZqXFnH#gt"
    b"D<KaIUY&rOzSCTC^X0$@3yY`@=h%p}@=@9L)ZKVxGx7(zG$b}&h7JNyTv-&7aA#Elrhuw+zNbAfuwU+eh*f5=n3F@qA`t_<Tuy&Z"
    b"jG{)Hc~g*MI@iXQLV9>;9A-xjkf(K`H*>Z%9$aM@`DGHs&-nOm5<j}oGzL7^bj~(&Ej|pUomZ#49&D$x1g_3C4*yqKWjcsNN6kl?"
    b"=dm#JrS<-tjL#&hHjK7;_H+S>b<2v<%NIlGp0wAdplP-47<tQofMHd7e96@)wmy!$hb?F|7gMB;%PA-J|0a<@-ys7^W8z90LIYtm"
    b"p%X=s5Rea5FYi_hKw|#nHg?>x!^qI{>%oBT5qizN#c>N+(O%f$>_sT(!=g~mfOYG!ie(t~YJJ^JWzHqhfN(mq$K@zIHgf?Q|DPx?"
    b"()3*e<An(Cm&=WoZLOo6W#LH1Yuo|SD0<9Gle0+*V?N?7;vB-;23n!7>1(Q}kRT+|@?8BA%B15>Fp=s3^k)IA*G4%t0$$pRR4?1I"
    b"lSv6Rd|*&e+Q_VQ7^5yH64lA{^=T*EW`lhm6d&nYAN9`gr>TYJ9RnqJ_t-*x3x|DOwBz$oOEab=n&tDQ<?#whZCuttrI*EP+wFha"
    b"b%fIrB~p*Gj^Nq8T872hL}#<fS+xR^4hMgkg3qs4SCP?^$YPC4mTPdu+n{ZQ4iW>WzjQV#z_HZlSJs!uh_V}yFDm~eWPsaW?c@a8"
    b"42WHXU+w{l_$shgcyGK#(NR}A6}hhw_}ObK)fCqP=pc7cHQA~3{>9l+%wsLD0F1Xew!zULe(xvL&H&Kmy_A5QmJg|E5*?8$ww^X}"
    b"1B}LldO>f`@qQd3D}_~H-A!Y-n7$i&8^0~e1(jWyv1)3CTErRxR(Te!WPH+gSnL@QE%BzYW1SiAOS?h5A9GRlC7;0G`!|##QlZ(K"
    b"`MHoh2;TSEk2ev6>^pCX=@1=%NOkFTCiY`3xEK5u(aL!j9e{|Ai$PT`<9qQIpkCHZlDSvDAosL)S3rw4&o7Y=IwI>*E%O`7cq(L4"
    b"wJ(-I-W=&Vr^(EoaFb6OJS=ZXMC?t=B)g}BbzlFuD{RtbQ9Pmx-8>dkqzq!x`y7$MEAba&B!u*smfK28c?0cRuCTzZ^J1^>6Oyrl"
    b"V{Yf3Y3Fco*YFnKEr^=a?=t~zf#q+;9Bq=NMn}nMPwVuwpb|j{d;X3BF0htX$E6n%Hbvm*RMXNkC)QP$qHI>VSXRxl(Eq!yrEVjL"
    b"LJ?PGTkT@2(M~u_E@0zUpwiWr`FxpXfQ1H;EK{umO4|mD2NlMBqWK6`CMbK&&%W~^$=cjf!_NU$xPbUF$p_4~mi>sE(aAh<eFOX%"
    b"`Eq31f5lPC=NATO^8rjO%~0={ivZj_D_`W6!}#>pazM`BcB$i<`iL?l74Y@n25V_En3Wq#G&6R4CQ9*S>&w!3_62Mp!EKxpAQsY$"
    b"th}CXMlXB=P31wAiJ0}bCwue91%vR+2HfB;JHetI9l;)I0af~dCGIZE?s;<wAa*<-qSeD|=aZ;bi7dPqv;0xgL%@H~2|@CZz$Uve"
    b"<BZ!#ie1EQ*MPO?J&#6J8$eB%Ysn(H?tYL7eTq|;98h=<Zg>!T;T0jq2eE>%)~7jN<G9+okCUAnrY>XXqT_xe?83<$f(Kz)Q4YxM"
    b"Qen$hlSt1*vIvD8Lywh}4j%{H$r(BfhQw8+ri%KGQ1q6{hF`$vSq+%zPTjGWyIn$fr3<H5dWIYINr8R>alyEKZER{X^gXu5NQ8#9"
    b"rkfFO@it#T41@~SI4*RcY@=!2kKv{#YDy#~dnd}qzRIn1SxM?ssby-xQFIX+K1#k0+SZ@+2>!lt-Aeb@hPs*y0GiG(CRhV)i^=#b"
    b"({koA+>iFp+!tsm<ut&C+@*h;MEfa3lP?$&f)hIaNw(Ud4Ey;i;z0Cfb`}GeI{e&*u)B)0c<RE4QhXsTzn^*=vDFxT!0TcS#modH"
    b"#=FZE{(~7g*~9YHI(oAVJoY*ltxFRAKQANH0GuJrtwXAAYh&?7_S+`KdF1)C?cdOtQ~6~gvRclJ{7=`K1Bg}j@9dU4KE9mw>a_16"
    b"_~W#IxXhWmxdh%u75)ew4~{y%I|eOcm#C||L_ofsI!&)9$R_^p;?8SVNqF3f{Qhru{`;SZ_>V8yGEPh*Kp*@8XVT~JNMaT$cK4f`"
    b"N&!<SYL^BUT<=F~dohQfMj-;P<J$ZUNiwld3|TA7NEVhv_*%1!<+s#Pe^mFKwu5%Xx|f4`D<Jjt%O_e)a`tYO-(HL_gePsE?N4yz"
    b"HW&oBAjzQ>l~a1gD=0BsEv5P{td&U>1nv_Xqc&pr3nyux_N0q5zM)MQE)uh8=2_c|HPciyatQV7bVMDUXpbj&A{|Ht#6bBDbqpvM"
    b"4z#<v;6@QWd}LU{*mehi$H>41m*(K*%Tx;rQc7=0EHMkLpbTEPbcoc)EkV1ethO(j3F|1inBf%H{f4s*pYV}???l@&#SKcia#;Yl"
    b"BrxEoZ`b@kSr@-ajJdhQ++PoaGU!+Gx>Y&K7D0A1J(e8ieu^A)S6PCeZr}5&4hg=~dcrDXrkUM@FjG%COR`Lu?~=Btk9dhRNaQsc"
    b"+Lw{O9wP3JU935fxbCZ?li|V_S4YM*6S6k&2n&@r%Cj^TMvWQpow-PKrdTHBt>51eVAp<Fsx{qZ;Kb2epDUSnsTA*VD$f&Aie|0O"
    b"Wh)>{?Oi64bCD9e$_bQWUf}cmMDFluDA;eQ)tO&JoPJr3+nVH}(TBSW;Zo!XCxkc)S-%>CzQhc+?FrG-+BzrC1w9w2vR{VU5<<3N"
    b"9yLjqN?6a0y$Mu7L-R;Z?uRA${OldS`$Sb!G$ZtlK2KL@<@Zl9`}&#c*l@@0ed1pSp|J{9er<XPTU=hvqTAL@92N!At53@8Ljevy"
    b"iy}h{e!4d>B=<~;7%mV)dbjvF`+6O+3!|B$OwCl!<cc0<>z4Dhr$tjLmph{D=%v?!xX}kVk)3n4zRvk?Yqz<K8p_@Q9_-GN`4anv"
    b"RWBIF&LpQkHfIEwN1sWx&GG0x09JMQqwYKjQ`+hzuK(9;a#iGvA}q9^7tyrLlmjqA&!oPf$ls9JCZZH)i-xg7XWhvZ!^NNq@9W_}"
    b"Y*mY|aP47h5qCi+q7k>T7)NZ#bX=kRFRm4O-cWy6?K!HVu`755nl$^ofWbnQ&7s27ISCfC-u*FxfGAjvh-V;vB!l3mYx;|5UWYS2"
    b"Gc;Dcp5IxNfOk&hr#awWvpE%cWFjPpVsT=`x|?RpVySAXs}ka#zfDTnbLxq3nK*s<7rX(|a(|5J+m4H;h7lxAws*|`9rnl7xpmeV"
    b"&cbs<?T`>rdb`wbD3SSx2>Y>WtnQ>@K2@#S<t$q3u!9P#FJ0S4N-4fMu0b3SDHw5Jt<7tm!*jbHS^B_I*L>jvpx<WA?JX0xRN-<q"
    b"IE`e&Rm(QUsmg0kn~pjnJ^$xtTP6YC;mX!vv(7OcfO%ziB%fFzad{WWC^59$<XY#V9C|g}LR7~UIw5J>rbl~J^t)?s4!Spb(Bh-C"
    b"x0{XH!)|ZXUe3_1N?T*K$3k>P2-b*=j%U!73CO>&XZNQydAhV)l7^?OgYDBuPR!m`Y^>bXhVZDi$mK!lbu$b~TuR%9UOzGe+w;Tf"
    b"UWg$gCB|V3i94qn>Kn-<K|_vlajpHVv%ur1b{%$+<kHpar(D@-&P~5x;_5}tPhwh>N2ex>XbtlgGyKH4&u^7Pnnhki`<}-zpExP1"
    b"C{BqkB;q7e-H~#*FdX>S|5Uv1bC?dQqXYMCc^T3poP3y7BA}jst@x1$v+~?RU(sZ#NJYeFh8j@Laz(K`-C`5q6JW&v8mW?Zh1zko"
    b"83fByWHfl?8pQk?keDrPfya`p<7g+bX2JQvrlMNN8y(Suad0fNF(|{=8|+b4m?W&(-pVW>HEUpY-!u{FRys*k(x;b0D^z=i1HVCm"
    b"O+3-K#OtsiTu;_8lCqTFIbU^9E=P>&e*3&`1BTge-nJ3l)lym1I)f`(vAm_<*bw|J;#3FiUYC@swMVrW<3X{@IA|ygG$Juhns9!&"
    b"R2c3(dlJA!HA;Xga|8E#Bk5XCcw$5Ep0;ptozoB}_$|aOOfcBd6nLdI<Fo+2G{a<AaUGXt!G}4zGztZ%LCW6lhU{k{>DIJz>E~m8"
    b"R!GT$<yxm0xc0Z+$e(_86{o5B@^Xz0)ZpiJbQqk!2-vq(h-UX=g?3Bps9c<|zj~)L(q27)bb9Vwt5hT1j_i93!?V|Pz0^YAHjr*0"
    b"ir7{+5_B5!SCdY}>EWttFUAzaA*c1}B%aJNZps}jwe@O_cEsYugrqf`aGF#>W36!uW)i&{K>76ZQrHT!jG3N)n#QvoJ@aToGn%pm"
    b"Y*{zP)3+2lXfWDf|7P(@W$Yc?MV6DVW5D%$oYIv*yD-80^^I7p9;)?CAGT*lUsT3B6BJ7yh#;oTfD%$vd%nqt!9v2O2}z<5Es(y*"
    b"fi_Rw)jzXAIU629cs;IoVqrTflqM=jgGJJPSb&Q{U%S&s1QuZYW+OM*?%g}B^saw5D0zhJ32H<7eU!-bB#Ew&1gIvkuZ+E!YRsCs"
    b"d-!K}QYM&}h2={Cc}g93&ZG?uRsidX<ke-Glj$kOA2Ma<dCO>aC2TstmPMNSQo%dFoJ-)>NQc4<^gH}C(of<<9=Yz5G#0msuAB9_"
    b"N&DefhOuc_F!m`xKeA-#+5DBgyo-hQc7Az6?1#_f(0Vv$cY?5JNFggyqmYQl2qm}KkI=#RW=_c21&+v-{+jmlGus3;xb%S93--XV"
    b"4oj26akE?=6GuUC@T?P}d7v&a<R{>}P$+At_l{15+3{T7y9r)wsvoZi#|{tNp}+NEmVqXl6DaN_TG&4<j_)rf5%H(lI7Ai{-~TH9"
    b"ciS1x1IbVFQdu81)78!fW}z%ZkwE%pFb&YMdyP0`uXh<&2tdtBjBSITMBB3U(a-iHVq><$$+|Mn)YmU>HAGdCL_2Ud`svHyb&B_S"
    b"|EZ?=@8X**hA((iU<m&?>VpedC*v&fSE6dRCeJk+FmJzTnZbk0+Od0+#bcOMZ}?#sUfigeFc#+Ys;-bgTstGXj^w&l#N#T6u(7<="
    b"qg-6QbRj97s**yFId}s@^}v^bfzAgu>BES5w6%-a%W!gs59BG?rzID#7*2nFrXBCZK&mh$IL-p8lNDPe5EqeAH|z(dRlHD_ep5G<"
    b"6{NjeH0lIhAQDa;@M}updr0yrJ#b-v2({<$zubh@a+41})RpC%QA9vj4a*_q?AR5N5nJ4I+Q)HD#9)|16%E8W=C*&i&8~BYsHg`t"
    b"l~qNw)pcowAE}NjVM;LaC6Sx92zOY31F02YJ|a1C|9|2iVSJjTq};ye>wAFDK#*c~GqQl*y^;+dm2xeiBLqXOAdXKby;O}u|BV}q"
    b"=mRrZshwvtH{gw9mZR{@7%o7E8fLC(c}ep;W3fS4gZjZfKoQIunOB2pB92-}{~;V}AQtBRio%7$I+~q366%)D338cry7ZGE94GlK"
    b"a&kHlZ`CYB2V<aqR?0phMs_D(xt*<AhHrmJp4TmMqZP*nF=8arjEl0q7^5iWxfEuF29V4YNV<#R&$=tYSQkFsfH#h&x$ecJlIm)D"
    b"qm!c^L({D1x1MRZe83X`eSvIQ2P>2H-estWf`@9x*J1EWg<_Yoa=5tPr<cL_*%N|{NEy0LDC&$=tbA!MqCB$jZ+^i}H*2{^|H~0A"
    b"c0O3$3#j}Pr)+RN9V@hkfFQXKTgyv1V}sZTNyuUdFEKi-jr_3X)S;#u23A-KR@*35dj@3|BBQQkFfA7AsBaX+Pr3ymwX3mw`Tn7D"
    b"Q4a8_v2~{oaZZTuuXw43-JVcs(K1CAfa4Ig5Y3)PW~Jz}aXT@z@J!U!B~Vt335$wm#MqW=IWMC++0~(R3ocpQInn?%(XB)m#$#-<"
    b"I2sW2fmi;5FM@BJC+%};Jr#Q0RB#r-2IAoAYQ_C2#YEv><?pF<U#Ay$_4tGwpRo@AwC)i1kb6|-A@??n2N9(-D4@lIAD2tTr5rn~"
    b"`=3aq?p%@eM_wj#4jGnrBg5Dj*{vwXP>q+j3%{+3VbZzvEWNsrm;OvmsN8e{0#7#6f*2;hffp;^A{|;8(I8=11OO|PsEi^9CYzK)"
    b"^tFd7Qr8KJ!9|q*?XurH@YI!Z!9w7=K%DRLl!|e0=s*x{B~^AD_J9vQL44IWr*&JG&Ws*ZhuzA5bxpg{VUq0o_g(G<F*d+PWXXFp"
    b"upM{O-Io+AI-0t%Ko1}M89-aTKgHOc0!?nsfjJO?gV4I2*9hPgw9H|wt6CQKreGFQp_l2r_S$-{U1GX$3?7IS5%4ST1J&h!_Qm|j"
    b"#7nD_Aud$TE3PSO`@CB$`B)dRL6nA!08=k=<ATYkeB1r<WaD*JbpNd$g)F&yUX9RsFtBF$a%l8ei+{=fIOD~Fc55%oY`F?{-#U#$"
    b"Jh)7^qtr}jSNx>no$m@l6Xyo?8JI=+g!w4Uhhnh|-xA=j6)E6a3E-2is_<gU{@&q1N9=#=t>*n2#%mH3M?3uhwbs&dQdnBTMt?Tb"
    b"Fd<xaj;J)MUD>JF{O<VgIA0Av*;ij5%B={*O}ygb+bEd_S(B1-f`BOV5Q`)gJta!=1?#e+qjrt3)I%HScIEr?g}TtG4oT;&6T0+A"
    b"{pO)Wm&=Y}={r`6+LPLQ0SvV{{xI|9^J4Ekf@H^T#q3`%X_XK~zFsG_WpjV~M*Y`&r_NtJ+akPqvO$s?|C2GMJ>hb@#VYrl3hAmR"
    b")FVi23mLlJFDOezPP$c5Ld5Op4_}S%ex?-*azI#M?Xzs4g>@;{YUY9Xp%s9S+}Mf;fQ(a7u>?I>U}11;Gd+3=Z*T})V%W4aTd=Uq"
    b"G+vZ*fru+D$=8#cfeSc>gV0W`Nf&r&)!>OR7--~0u{NHd=h(9-j~9S8KS}+6jt#>Cwg%8wetr*;6!Gf(j#xL@aM4p3;$6;?MX%bo"
    b"v78*c#2f3g8FA*7i>_V~4BQf~=*p?aFggXuiPRsu9I?*{-wcoz^2`#oqgINQqn%_DIX`(!ci=-dayE|vf+k_T@}kxk=X_@rf&-dE"
    b"&6guVXcHwNxUqBUax0-X>I@zsM9Pd%?mLpTWhfvpMz)9Y;-=B(<)SNtE7AqITc&bd=P~%#%wa7Au_h!{d<QCr%UZz-i&ym{K2y%#"
    b"(tZTX)`HITM)u9zTdO-&UU448{KreBLFg-nVEHeMr+W;_1qRT91w1wdL}YrDUtl-NBm3Q`IIXdY70Wukzw&0d7&AbmjDt+9*~Vb4"
    b"QMvS%o`X?o^n%g;OBmN(Vy+qlOvHR}(7a%dLQF>|K1u{1>q~duE5NlAogtQ4u1T$Ij}DL=|8&0j9fv;$e<J;f%fd08_l)_c5g;M>"
    b"E;#HG3&C>H-&oz&OEpGG`dl*Mc)e>~0?x8q%331r8mgKQ27oVrje~G1r@O_nFQ6IdSE?{+ra0iZ5aVV5BvB{8&4z)e`KlILS&^-u"
    b"M%Xj@D|Mh;50Tf9ffcFbCaRG`TBo1IziBX?eoX8jN}Mcf=oppw+{oYP)I<_icHigVLBPbjE|W$`GPTe*XUuZ@1(x)^>Ot=ivp#${"
    b"Byaho!!6tr2Q|1J>tGKbkwl!0a3OV@kDdBi$hS&YOXsL{b5GfnRO8)*<C~<U5Hl7<Ov>He>ENVv);m|@QHFGZcWiwrpas^nw-1cd"
    b"ozPW5F-3V13}|8qoUJGAA!u5h!>|2zurZC<bT*q1oS+_7c)jA`(yyWpOxVX*SBD=6mHmRYDpqWo^0;z%HVJg8p~%YQV&mruH}#pm"
    b"7gxo5soQ{n5LZocVK>`f^7noorwO=%-&tyRUN0vIWJebj6{9$6q!2OB3=)QNgxFqdcB!vj{|JDny~Uw@6r-r#_gzAz{x?)6XcR`l"
    b"(@2@Zts4x53(bJ%!fX-Opfvnn5M^QFkr?kMFZMv!+_xe7aDrRJ#{UgEWXJD2sH5wA_#+Wm6jy=;i-hix09maTrx+M!k+kjhPEnSG"
    b"AOq4H@ze?%myA}fWBwJL3$Y0gRmYe1qs;n$2WQpDNrf<}nWK|Gx06uhbuRDYe?2wwJ8?fh68ea=v|3>O8N*k`EE`k>CBLWex{8sM"
    b"BKBRtFqG}2nP(7}pCP*<4n;?ptnE!zi6-pK<kcxNxd?!{?amK^Uoq&SDXnCWdn@7-v#J|9p~7LW+Y?1TY9A4L04sYJRyby+t?w}("
    b"``|M(R<0?R$S^8?cvJn%^AYjelzus;QEBu!q=Sl&+lD;+Kj{P-$!i_Qh$@84DRMKA(^6B`6WN~_TTMFl-C9crW$GR;7}cHOz@982"
    b"IJ(fj4B-@yhD}!(J<ueT=3H}swWvTIaGYpsmZhjh%jvS*w4%KOGT=#g>cp@XJyG5RdatY-=|D;=XzTnEBQO4-w#l8moMn3RqMx)<"
    b"Nd9VDlSMzfDP&KyZ<SOMIShaP_$GThJgs|*m7D8Ju=}=mZM{nrWe}Bo<!<f!$TeP1fq-m6pSh^w(cplOspAT-MVXy5{WF^O_Swm2"
    b"Y>=-pt35H1P<#-oltXm@7I$|v@X=l}p@hT&OC5(AA`j_-Hlq#uteYqNg;Qa{-q6E5O8@{T-aF!vVa1dQzA9Y^zu;&7S>Bj^I+Eph"
    b"Bw?kc$tU}Y6Y<0SdK`PztH(qWsO-2(d-Zhn0>nlS{AG}VE_4w`p6I=f#w4OWEE+)L+TxAEL~WAFH63{%aEALAZP?NE5hIc6n>rm^"
    b"z7e_S-tmVh9QoZXh#}7N4W#VA^C%BO^jLeY@ZOZ{S?*2vX80LBrodH>&wnTUU}Bsd(Si+T#r1F`U07(N;|?U|#k`|bOLu5Eg|6tK"
    b"Qb5G1mCsCCjB&siD<4Ja2k^Qc%%tZCDy!CRZF$J3Wp)S3`2U}qP}(AAJ-914R{`v+&ZgE}f-1Sxxr}tP<Qjxb<8Fs?Qy)-b=Zm_U"
    b"l>RNKG)^<%z!6A@R%yhX2=))F@JyrPVb;miTBNbmn->GC(t4h*DIF^Obe;n0E6SE5xdU-ve@s^t+V||nz$Y%Tbw!E;n5hd3H(bdf"
    b"K?Y1V6RZl`bK!Ge>anDFq8*J3gv(}DAjRz;J|T~r10uOoEyXAbzzpgqIj;@sApfSwF@9&T%!94E>c2NY^`QFY_vu}a{GJ&o7|s-i"
    b"rj)FZHjeCcKxrmrA7%*USt=crJAn98PqY(9V<5)Y4h1R1pNHy9vWy7-{wH`g^Do@@d0zi?9a`O4V#i5o#srYOW8>FAr=l8X2|PvZ"
    b"wv+lIQJ=vKRf-MyMihyyjf@`($l8|yG|n3sO_N;e=ONBbuHD(^tO5rMa`}gpZS1*zI>b;v8uZFa#(_u@e6d>OoyL}KM!JLe3xng~"
    b"-`lQ^=8mRMZzH&A2KO}+BId}&kO?rl6iJr}lLOC*J$mJhoO%N$7#35N+injXxd?8=CwtGpO~o=OZl0Ds7~uccpooeXI$guasA8i!"
    b"ppjhThbTOC9H@I^(Yjhk@j7xKCl=C@J){w8(%nwls&nW7cHB@IIJy=@XTeU}9O3s7Igft@bs?Wi5I)JEPZTk)+EGg&QVi`ci|FNe"
    b")9R?Sa*2g@Ko|5*V-NB3aIwCUNm)IDAz&$=DGB+qbMy6AoLyrH77&QW`|ab4WWdd+6-H<h%dZ1@t_!ai=np6g@Ecud;UZWO&NqAH"
    b">ZI4|ylr)2#Ax?pREK~p+^HHW!-)}=ESMe)HWeOVW19uI>m^%(K6>hW2I)vDQ5>sFEInCb>Vk=#S;m%_Q*>y<f5xG5CJj-VBdlY?"
    b"fzzx(B^*f^CLPDC?QRzpQgj0GiB(}RIfVMyW@>g36>VF_4|#E8;rR@(O7jiZT&^MFJ6~0p2!JBV&%1v+W*z<1q9n4m@vdRU;LH1q"
    b"GfrYWltMq1#ZuWbUp#mE<9Uh@UJzJXs3(iB^<@B~1+=bKBPQ^{wSMA27%68EohRQGc(6cO6oFRYAk}fajniy|<=29n(lR!W@8_)b"
    b"p`V+zF}2%>!xDdkSqf{6>kgD~%?z*Muh8>YR(XQruNmP5SpCsEw-F;Km3SV1yKQqFX%~8iuM2U?Qd#fIa$Tn#Dq>Lriad=G)1*pp"
    b"s?`QCiS2!DtxyIrmU@5vOFi_=&B;jj5Y4YI2&bp%KkK2#^3{ddU^^goh78QClq~3Q*Cv<Erv^0qsm^l3v+0LfTIWk$Vgs$gg<Nl5"
    b"wKh@AI{k8OAkcX705Az+^!)vg1e_m*w+J?S-oIa@#-?tJwSK~l5?QK%#Xe3RR_1yqLOcC7LNna&=wF}R=wPDc@2|Qn!_?{aYcM$k"
    b"bX(`!ecdepG{|36Rqi9llaS(IyUXk#orQ3fQM;9m94e)rLp}?mJeJZmA-7T`fs*})fkK@3@!O6704X{t^pZOCm|j0O#_o{{2{^CW"
    b"LkiRACh3OmnYQ|Kb)g*o+UbT6yp>OA_Ep-GW47Rd(ai;epACD)j?Qu_VN1x3Anlfz!kho1Bj(O(fYyO{#%vXa<M11|5ACqp9tgue"
    b"W9)VsS(D5^`jP@P$5hxU#Ubk1nuziipM->H?Do?@VE~TQW1w%*fek=Jb;SGeqa;_59LZ}%pDyeB)1GfUh31Kr3I=gnqwJDc!I&`w"
    b"E2|$2{U$sgx){>i({&N7WmymG(lv!d(MlM5qGBrZ<&99}?TO-in?*eAH$^gr)e@LLqkI+b<)RUxeel<0M2^Cq7Hw<Hi!1LY6%Y_B"
    b"VUF>CEn&3av7M>E>y?&oxA~<iG01WDhD|uupI(b;Ey(jpaXB0Aj>YryHpnxlEfm6Agve7_Tv5$|%%KRp+0B%gpN#_c7~!XJFbN?P"
    b"f20|2ej^v!)UN-~_7aDkNHliQqP5`H@qepdwcJg7bZ8`W^KT<~LC;R-fG>%`+<h2@N+yeL2c9<>j+JT8U4GH1<{yRjl=h8W=4hp7"
    b"XV6-j9E9AWIo^80uUOBs($+jGvQ_lz+>0aWeQG>?uYbneVqqSa@M;S4(gYToHH~DRidPstw%E-L)8H)EI<nk%%1QLB+)_}JZvST+"
    b"i7foLEIs;NE?7?VC1Bsho+qbmyV@=^=0g1|)p%H0Z>_@Hx@<|Yyb0NcxiOSkQ&1_s^YVxNf?JdVUI1d`*6iu?OkSpLAHi=>G8W8o"
    b"$NZjCpC4}{>=JeH8~(J)&;e0=f+RqXkhsD65N^WOUI-3jhuz$iN&Gmx>5<ww>KBx_b0Dr2uC|W5hpvJ<hN%#wiXLm}K-x8dy}KC?"
    b"-Yxa?uU$)h2&OHG=1@hEq}&h%HL5An<1DVD<fml89c@tT1i3o}-Ro>3>1Oq{y;&8W*rz(*qES9qmSo!@c2WMALnbFr<diR-0hFdd"
    b"q?pAzlT1tHLv4H*d5My7yul3Ir-4#sjDL6ZMz3exN2;(bW9|-Cx-42{L9kYm(RmWQXWV2|qv|qO=u`<nKij69rPn_KYYw?BuGU~j"
    b"u~6=ot$ctA<$ncuhUNirP`}f_MqLGRg<J*;b{sZ^MjMyj()Wxex<|yqA7UI+olP868w+5M;(3q;_JX#abEIThLd_#SC&2?)3)xM6"
    b"z>L9*kO}#`V+ns_1*Q(mIC-f`G{V@ByK-quB?sK5`S?4$Gms27tmJuMt0At7-~W!f^=|jKk5QtRj>}*X+<kzs@Bn6@7%jhA6OQ!~"
    b"a|=$i=yQRH7~M9C)#vabEQrLuqXRM;e(tTb$&FaqogYxXw<OJ}B3fADRmP6QVBG&=ss?0&w7rR)t@z2XX?_%xUxEgM^11u#+9wT@"
    b"=p)j^26{v$QTf*HUTDOaa&R!u+qGdTb2-;w4Q?oo3oR7SiOD$Ow+}7gkW3=83}Dfrxs~>lZPt3zXN=F}$k}wsYbw$+j`>2_KeF5y"
    b"fq<uV$Ki9{J&|GY8Mg#$@pC32>6~Fi^p$8Wz{SmmD<;PG5Do`mly6N<B8wDbVx6`MoK6$?+p%(ILnayKsam$!N%G$dw54X-PsL;;"
    b"fj_vCNt6oEs62n_@TG+0{6a?w$!)G6p-%_jK|az}QX4rU38Sm}+Y<C7riTCJN5T9#8p$c20qIn5@N~WWQwZk=Qho!PuE9DPj`L?<"
    b"yP7RYEdJZ$x}Pxu7k->;eTPbPCkehVQ2)EitPmWLv{*|yKX8^>WuTXKLnv`)!BPIQZ?Zd`5>Mq4dfd)mqd>1EvlOa>!Y3SMEMQ|2"
    b"BIyJeFIM5y7R-yFySo^F?;JUVlssxK33N(n-1n;?F7*Onkz3;<Tg;G8bV67=DleaKXDViRx9{T<!HgL?C?CWVo&EVT6kABU7I(Vk"
    b"#_Ty@17*?pV<VMV1@o2SgtZm;)zPTZm?bUG<m58r9T!<24jm?A<r#<?*isax1oa5<yauF~6y<AbE1$En=}yCuL;J*l+Axof-W2ed"
    b"F=a67%B)^UHHup6TVu7jAKIYXuT_^8zQYjhorYGiv-#7p_YTv@GQ;PRj2xH2TXlMD8)d>6;hNZhF|}QrAm6jY2+|)VP35}FEo#B4"
    b"^^-w~D0^|?>DPvF)D|L=tzPyVvh<k<xZl%4K)R$?4Nuqw`8gT!1wy&q{r)H)oFnkLJQhjs!9@#Z<)e!R5lL~?srnw|SX8skV$w27"
    b"gUue5#5!ASh@YycE(wH$M2X~BB$IDv0N<Gfm1>?uh?W9zjN4d8Rd)H6WnFE#QoLO5mse-7Rh^=8iXa5g3r5-b<Uu``-_#<jkvkLf"
    b"1V#^S7}n^dy`#}g32z9q&KR}3ft*p5x*JyT&2slwb?l=mH{||q4<2d>Qt&?vA}0~>qRW213jY{7#H!%{!aVOma-(iDIJVT0TN;fX"
    b"qdyPjd!V=Wm;dGt!pS(#17G=AL^{66_DsA#TPCH0!Hgc(cffxIe}c|*U9dD!{7Etd;Jz8<fKa7;0x|Mj-GzvI3Q4A;4~H%2@*G0b"
    b"o=JI%8&qnSc)41}N*U`5OsK*>%<?9CEWS%-i!Qh%Ni3ks4Wq^KsAdNol+|z#)`Z&v3q8H8&l90Q^Hy76bE1on*Gt|0u2}>~SoneF"
    b"so?0AIf?ZHMn+OT{Dk78Ad8DOSCl2H+>^(H-il&Jumn?>d@}CnsT`i=q5)@f>pV<eO3jHxRHfK`@_E%Pm7o@KWJ;Y268-|*(uEf1"
    b"FqTg#5thR9@r#+l3%qSHK|V4tt5EEqx|HCHHnY|{d#5EAJQCIT*6M4s)DD1^7MtiRsjyr|UZ4is2ezkaI13^A;MMdL*kQ9(tI{9Q"
    b"!YSvzM||SgAx`+T)_Ms(im%Ul^0F)#-R;jtaJ{y5tW|&u62R9Kee3)vXEOV5qXGTR)`P#1Dz^+_IgfAAMMWofVUYWlOsx}F7MrwL"
    b"1&^Elk1Zp}{Mp9E<iG7B-ok1A3B^(pk*|Yy#R~%edi5%Z%945b3h$yA4}50}2~IiAL>NhpJNjWUMsr-aS~nS%c61o$(xU$~mUI@n"
    b"HDiw4o3T;exBt^|uY0+t{?$-sSU{Fx<>vhYQ34tgIUhuCy25;qYX=e2x%wFB0AwRy{E;V^)0?azuZ`JpHgQ%f$SuPcaN{ujB)<SV"
    b"7nML3GXPHIOfT_~SsW+L!8pZJfwDYgiIK_MoWaP37>%o1=~n!0UG()fF>qf4rMhQ&I6_MEtWa>}Du(GiGw1m8j>+xCfLUSjFT_4r"
    b"4As8AlDARPhD27#`@bd4-l;m3@~UJSLRs%Z?Cz%0p^9>agJ1ccsRx<1xf-<omer6E#E;|>WD}Z_4tBHLf&2ugbQCyyE3ah$=Pm9I"
    b"x7we}okK(pr<W~m<Y0@~z~2qdN_q^NOvvUh47DNeTo`Mufji@s`zXg3OA6v^2&eo;9V#&#S85V+lHy88NqxBUn3IR<B;V34MmN$P"
    b"+xG|m<uDGfnnwIj8|W!KtP}nVC?QA$exA%~0deNDLuL4hb>U$wFX_>@{h|0-xV&#1GQmn5#a=q=PMoySh}G^*k1d5#1Dh9W*md(!"
    b"GayY|!qBV<gf>U7Y5})Z*XSkT)`1esJb%I<Bp~?E>aAQ5@p-osxyfwPE(@K=&!dvNC-s27%vJAOuWOtji(!^n-=sf=Gk@SQf$UAL"
    b"$VfJvNO@@)B*?sz*9irqG=o3mw{maoT)4kJt}3Y)zlO9BQpfL!%jeaR3qn8xgx?5jW_zIZkNhu+-PEalZff%tty}K2_cK}MltPn}"
    b"UFW4%CZ6)!-34PYiN3Z(#7E7w6b{;*kCJlC`1OEfy;Z&gz*@z)*u-v<`jF}m_21X7)XmUhQS~YFrS_ZZyo(ws+gbTP8c5mArB~_9"
    b"vk44EClU6Slr(JC6x~{*w9$eNz$~m=IQK352Yw@{P8)H`ya5#d_^fapT}u@R>AY7_xL7zStUo(u02wuL0<-%fC*j^P_CUzaoX(rU"
    b"uhUYPj7P7-IeE~B!)qwh`pcx$_#?d(nGXFK^*)Zj`Q*1Nb2-|SB}Dt4%sL5%_k!-A{XzenZ>tt^hcKI!bQOu2a4&Y?IZ2%W;gA6d"
    b"+8}wX`u3J8NujyL)I3z&^p|@Qr;)n_hQ&Ak2cyu**kKE`*~j?0SL)Vt3&?u#59kJcw*_(B@vZ-`QYE3)N&N^=8gG4WC0z@*{f)1K"
    b"LpjI9D}D<37+|e~Mpl6#D^5v@SI?WAFKw3G#59W6C~16aHH_+Ev-ADkXvzj~pCB#Xm_5ldCS{!yc#qWYgdk4Pih`VBilt=<*4uvl"
    b"9#YOGRjWEAt31T1^$&Gy6=(X<mD2n%v4$I?dEaTgNCUD+R-fRC+Z~NR3Qfg%$IF3U$!%A6TDS~bBP^q^7zxTrua6CdqDYx?5<@@X"
    b"MRvc{Azfe@ANCPK{(^&e#b_xKYh9@}_JB@G=EiR`p}=;%G`KYi?(`|Cj=eLEnh`zM8_LaV<af$2HoV$R-ILyR6oGiFI4c|E)Bkt2"
    b"%?sbAQ0NJcF&3~XD!|t8LxqrT*!-s@4e^vOF&BR)EEuQzVjhzt$+#@`LUC3JC~Go)=NccFod7$X!In)a!#3-$Wyiy?8$HHphcZB!"
    b"CthOm*`pt{KC|EM;uz7#7hxA|p+u-;EPyGg$e_+&EhdeJUC|zg`bYc>Pgz)g$#6QV4;?J=GR~weu8hv9?Zy8~0eJlv83?D64=lCZ"
    b"iaUyN<05L6wTmJshQCxl_KKK{uvj~`?3-+1eP5rB^$&>uS;_(-yGNvCpAeDbuuOa(@l?vRV~=w8>`iCaK}G^gGzHe5HAMOh&9}+a"
    b"ZnH|ecimaOjOT@_y~=gsF`*fW_Y6NdK{yqisRm>K{E-(Q9%K8}CugMxvChHxyx9L%DNzOA8#S9lm*IoiVCWoth?leIfsDVj6Kj!3"
    b"Z`-e&wU})7<}ZjCG`%1PRcJ26fy=U}V-(PY;mLV1vR}3IsS2=1rArF_S`ZAOe?{I%w7!0rayn+``bPNHiaI-0x~VFIpxO)8#rp#^"
    b"h9)3A0rEGFocKx=o`#-<ww&1i{hWj|%&*ZoKArgD>4Bqj^EA;)M<g!4k|L2(gdsm-&0@`?$8mrQ#y-!X$}NDXg77#E*F1L3>2{&w"
    b"Ib+EhOKk>$9P>P@knOUk<(-WnM`ZeCPa33yJ0ca}#BXI!E}sub4F>I?{)rfe!<X@$(tsr%y`46`C56MRff@JDbzQEFp)2Hj0SmsB"
    b"qBzs5i*1(0>e+>Z2@6&V!C6<eLMwgKmi1iJT5EY^tnV1*yK7I8f(-FBU}*rzQFZIGIbo6NeKe6({`g&P1gxqV(CC9XiCR~%Lrsku"
    b")j*Jw;udGk*3q%T@CmvCaspoTmt7lS*sQKhrH6P<T`?Lrc<~Bo)+G`%$gm0q-R;FgJm-n=IQ^hkXyf-2b|Ec~b{pDo&i)ivQVtiY"
    b")6NL5e(N$K?gOT%llwCq6O3^MN$^jTk?>0ovhd~F%|-fi&)c!#6`h_T&00KLb4m;`z#mUNJ=Rjm+@IEgl<F}Cak3NDBt^^<VE=Hp"
    b"`E*53D@?nw9cN2QR2m}$DcS&r298{enxtVQ5|c53)vYYi!f0cK)lNHB?`0Q88}E+G=n#jXbe>-|hTuZEG&X5|<qSSwx!eT?cr{Bo"
    b"P)>y*d~ndaK5Mbc8DC&$>G;J=LkA&Gd~vhQa?ZFnigX~GQv+ehJ_$CCSv;YvMhFnVDs1O%N=&iWV%}eje_j4kXk7wjSO5%W{x0&q"
    b"*5%}RU1v=-XX}sf@;(N0C#th^lTi+<-KSMUj{Fg?RBq;UOd=|+)05>5{-2(c%uX<)wB^BkiAQmQkqo+-nxuCh^@W$Lx2B%7F`Bvt"
    b"jy(ir1!|acp9SxotG-2#;V-PfsXXO4=)0cD%;tqca(pRmDY3jr>#Z`p1DU=@2Z|*d%~1EiyXghx4o*HyJyTXCZJpqMQ>r``;`%bG"
    b"H3%$l{M3XBj;CfHbN;?{kbmMnR+{{Z!H|^6u9d}8a1;_^-lA)QsLVMs48HnPXlQ;KRa%K$>P@4eB+#67FXH_<!vw-)yvG2sevivs"
    b"X^#SzzR^Z>+N8G@d&h<UShBy~Z{Woqyn#j#P)+4xgS(7W+NyU3pu;4GpuI_yilS;B(h%MtzW+z`NgM<0(4&WAx)k=HG2#rmQUbJ="
    b"%m=^dY(*!Gt*3k`pm@{@GOfET?~OOZ9oqJEZ-PIJ^_--W{dWfbqmXF(D4i(>C`RJaFz2`G)i!EuUhIUvR(8WmN=o-T^$Tuvrt%s}"
    b"O;gYZ^v01p)Q;GZyk3u!CBILaQUXO4Te>9`2x2&VCnqGK#TPqr4XGjsW~j6pqyJmz#AFlT*RYBohr!&rofZ>=PDOkiNLY#?7jTOz"
    b"snMFEaz}E~vH;*}ILACIpzU1`M`pF`QeqS?x`mo(+t!NhHEb~+AWS)-_*3X<s@G0+I7z1Sk&!Cv>;9T9_H)Y&xsB9KYv)a0j>&W$"
    b"Eg$ugjAnRA?$NUpFysDW3jl{#+cuh@RRmASE$Z1)rwmeXJfjFD8Kgu_dCtwov<Er!&)mxAuM7|UM&G23xvRjL#adHMPMfy+fe~JH"
    b"5E=rrT#mL6XoI;XO*z%P<ZA^P6Bpzjie?5@&N02B(fHyYidpOYEeSJ$0-0~6yb%m2@!;zur-&GD+qj&ddtEk@G~qb{ENtHDs@slr"
    b"XSwg=9mSyK2DW)k>gKnNcuvQPhQej(&tLsimtHnQ3lE#E_MYnY0+>1DBOV^y?y04OkP@Lyt6wh6uv<AqcntqVk}-8(!Gh8L*1d;2"
    b"P1_clxIm<V`m?mmB-?I(0c26p(Uz<-Hkrst#mm!AIF;<Cw&RD6o!7IFVcMOGu#TZWmFVAD-zr21vsu-tnQHOCVC8JTBxKX#XX59C"
    b"cPGpWf;*3=2OVXu)1QTn?h+>A7SAh`epuC4D$-i&23d<szJs-UzY+k~aIILTkMR*Lr7k57Z}y1`-ahuh0v*NlKsl5n|3f$sI?B}-"
    b"?7Su>ey-_#s-jR)FaFo99z1lz-R<B`u+E}Ql*KD)Y4|uG%9P{qR2;k%8|+$X7F5-<Y-OKnPCQ^I+aP6%`_cUnWtKnpzzo@85v`OR"
    b"H+0>h)yHq9`Gnu*kpzPB@mu(g1RB9`QlZ>9Vj@}MXt117!pb*i4ASp&{BTBQQ0wNDtMn+1wkv<hr;@^h>9NF`rzGSNQw6RlpMB*<"
    b"H+H<B`K}|~C6B<yFYb8yk8%zri+!nwykBjGe=(gltZM4SAzC=FlMBQ4p@+coLOod~k3EGg9c{340*#RTa#Mfl63l>^9X;W+oWY`q"
    b"lGci<`Wdr!zZiR^dX41*pm~QYt&g5}w2z80Z|wk0^Me2mG2Gi?!m!9c=HYq_1YcjGM>C<EoS(0Uu3xJJa-4d&K|R~T9h9-0k#Yke"
    b"f}zzm*OJ&gqFhUb*K-+tgBVx$&~^ameLj||{2}(myOw_UgsZuN0+XWFynZd@%V*1?XJ5cjy;OE4;zU%Jh7X(-Qw`<U&QeklnQXyB"
    b"AQ7pE#jUanY_#KvQ{uB-H517+(pXdO21TpgYbm|$l93#&5SSp~l4VX-W&EX4f46YO=KxW?hM4|JHhHYNmuNCR*mB839kePaoV1cr"
    b"`;x-vahRF7$2!#Wco;~d(IjzFN6YTXZF%_|or7Wxi$DikzD7^{vpQyW2+r{&RZI$m+_Msah%^2_M?y1UdyQctQnHc6-&Mtc(w2Ve"
    b"Snf9s20)HXfbygaG-3a||E*53u8{j|RkDv)c`xub1fzFU_-Ew5mFvtqVqU|>oOjA$wgo)AH9M02cV^}QWX1ujYawOkDT=0OJrH6q"
    b"ijY{+uy2)_ktA|~m|I2QJSM{KC|kzl3H7_1ENdjt2I3WqQzo-x`Y9l`2Rq}>D6}N(rDC^x*1TfN=TBGkVu&0Qx;@q(N_>r8{DI&e"
    b"1dpjFFCS)Z>gz|ZNy(Og8=`K^4npopuHC7rfxWL&+4=Vod^<T~FKMbdC;;=3<Af(>*-r~ei4)5vCHPwG90>U&TTjt-_JuXc4Tvj$"
    b"_;icfG)O9^;`mT<BWe06Y$vVU;{F-aj#)R@Rh)ni&&R?x^_qiV0L+toljR&}{Yx}6?s^ETieqA>=@zdwRpLz@<1hn5cXbrkH{D57"
    b"AD4&^PWkK7AOfpI&!MC<80esQA$`{`((m0pthLm$F~b_$%ym&|>{S(%J4h0KH$+aQ&sUJQTx5Ckhd*513`wR78D3KE_AP|kkhu6C"
    b"PTI{s_4wFCADC&i0%~-TSAs^Y)1p783+1i>T4p|J%`4b|JkK2P)+SP=2mV5;7u)&IycARIIn#eRC2)dKGyz?tAas+Wl;|E_g_iJk"
    b"*u%SLvfa79WPc;D>x@aSbY4-vxC=(@w29<UMuAGIkOGOg;+-@c9OM~2_Q{W@JG9+N2p>@KqDO_}6LnSQaP}T&FyM=F!D?R_^j&{{"
    b"p@+;T^!7kmD3h}M?j#k#FjuQSCk)l~P#Me;=fZ*t!^C8xE-QAK6=ihqp32)jT`6?_F2_F@$&wvxp;Sl;efrn<2SFPJLyqPy0-<-G"
    b"4$ampX4d=E=bGZsl#;&5R<q&Xct3Y%)Fp*-?C*pN86B)jbAP2A!Zqw|>|xB8d&oezXX5HLM6~hwEUQ4!)>L-j^TKe|)$;`>)5|tg"
    b"Tk3rc_cjTYYLSn$l$o_b22Y6I7y{mn9@|s1XBTY-S3NZvCj0Tl9jO`%;FD-1Q@=m|<3=pn^X-x=ozFNOUk*ISqMMV&>mE(u+B<et"
    b"YS|1CGM?+Vu-u0!!Z;ZJc^z&Vv~+6BQ|pv-p!!}pPCC1KR3D`}==m52LNY>>-jrbRGFc@ubD-`HcCLT+T)@84N4sTY>G^x5Ql4U@"
    b"`x2?q%f!`xhGBKav^N6f^kMoO)2DenTBcG1(uI%Z2ydM5k##=Q%Kgd26{OfO^#}cysCz4qSPVekf|;T_%|o#Hf;*y~qG?RsNAsvH"
    b"LK<a>%0eW^Z?D>XW;?`$5jR{5qWi)Nl=DDszvDPjO+bBHJ*2?W6I1izZiNE#<PW#SA27La8hjBw*pZ&A+CIo5l2N|W;!m4BuR6=N"
    b"1^0jvF3Id>HpaG+i00slrb?KK?879V6@`ZY)IkA+lx&0oq*K+3IGS-KX7GGz-5g-VmPy2Sbe1F>6Wg7^c0c|VWFVdgN))`Nmf^8`"
    b"(D#lwOYPdMIn9Hhmk#`Dp^QW!<Ob3)j?L|k6+*Fquncdaxy1B~CRLHgPF^c_+)^;P&g_%`hXzrMM3S$`@4bMDsetdH*D3B5{qWqn"
    b"NXeQeV0e&v=rvc=;}VG>61pJ5YBsZnB^ScNhQPTzDG>$B9sVXUj{G^vW(tC3Q)5ry*Dk+BnKTzyPzogNe=Od%92=yb^lltAgymFb"
    b"Sy*XZewOOS#;dq=Y)>eTzGX>#mLn||0Z5RyRG;<ihQw>!#^@9Lhe)wTk>|O%!`z#o1p$CKmRx95oc0ETgY%v@LF<kWMyHduv@nac"
    b"f03$TtbWbvywp^HGJFG=#Zx@ur)~fRP~~oL!IsBHda%OpUPbr%28ZnGKtG#%7>4J6v9*N>=K6f}Lt*t;OBk@g2sG<M4PE1BpW?e;"
    b"IBeF3?--dU4+_1NtSRvt7}RC5R}bm8Tg2%oXQJ}GaaJG<00I<LmomP5YVL-1U#Iv0A0AU)3=|xZ7KkMa^T116?8&i)7?2@m@{FuF"
    b"snWEcF7~-=AC3PW=1uJ3Q;=WQ-v|(ioEbEP+Br}`btzKCgac($@l;9mg}#f2%=5_^n|@rCx3ozqal|+1J7!!eSvdYD86H%F*)9)M"
    b";7Smz%*?<$8&kH%w&=Nygo6$0GOOMDzcZ&x6^(R+OnJbmkESKsivEPA-M-PV)P$Qdb_LQe$bf5_XMbsWgq*S!s^4+e$n!~?r@zOJ"
    b"LnZP!H)pi{+HW&Sz@$JT?pC9APCdp32ue?!)_fFU5Lsl}ErP-BLO$K^K`L`p-F@N3YSgL?{_op?KSp3yOEhSII0+yUl5?K&Qr52l"
    b"tY7T(C`ACnn4!mZz~~<CY0w4DGP1n~Y|T#uVA+i}oYOrK6+)Z&&EgH&A6adQ)pO^XsWc5IC92HNb`|%q`6bHwrCPVzn(Jxp5%!i4"
    b"u1jSsjcu{at6Wzg?TEGgf8%eIiD!WQt~f}7Y0X&_oPH&VlesnlR(*|VCammdrz}jD+B<g~#&pN0j`vPlW@WYZ$*VB{sGMNuQ1?}w"
    b"X)gJRTd-8GmGe96-6c5iMVWeAvs7vN-Y2k_lU|hV5mn_su%t+6Z+e_QtdOAsM}xZm{$a4-63Vp`w66WaJO;tO4DNDvz*JGE*~;5u"
    b">?ud)!Uw}0)E`h6)Ju`nHcMS1{IN04!%;vof%EJva?s>c0z`m-wftNIy!@ey*HClH%f_?Rasa73`wMrbMpMQwS%$I!-5}wP%#>e)"
    b"CivjCuKM+Ms01vxz3ctBI~H`MH#1qIVU)W{&;`U0d?7Z%m`z(iyCwA`M<?|ix>m?y=lBkt*wXfxw}Aypw2R;=E-=Ns?Wd484-k$_"
    b"g>?T*#C68CgM_bR<2~fBe<1=gMd1FBQLjjeTS3T8a3}6EdAiE|aJ%rN{2MQhEoRqFp*TW$9=FGswnr0toA;~1^J^nFIQ%hgE^}-M"
    b"$!ng#!9{xzRourKE0`XH-Z>X%*!~$2QmdRWyRpNi2ZJSH7ZRh$cPCLZl-?(DaYGa=m@3JpjMaH0?@mwHCA-5c5K^=R-&XoV$5r0x"
    b"8rteTkxdEuwJJL&`I|k;eNUC9)U+-qud6~Y;A__a+uI}q;x+ZPe5^wa2w%<=y6Cez-57fO4Y-1?Q-=mM68V{DeRCRicZ6AWc^OXl"
    b"7p?Hd%I9%})2{BTp8HewO+Ol2^`xb(8OYEN_hTP~%$v;&-mFP-84;Pxc4TX7An7DNXj3@ap?A0^|0)rkUZmcXAUoOv{B86vV;S7O"
    b")n4fe7wD5#m5pTpBG5(y$b_*a85co&B@>Cc&2-XrUguUg7E{QYL$vPxMO9&bDH=+jLD5GVfojttAUmiRJTum6>!EndMGcKp)3qDz"
    b"m~DP5KP7ay=uivRHWWy9TTTL<u0|CJ{biw;Tw;RgJ6GpM)!;NLDvXOc6^+1XLY>7Xbx2;Lc3O5#eWE|9JaS~<#$H+aH9tz=B~}=?"
    b"Lgaz)ybi>0@FaGlM9OpkTebm7$1w3QQ^v*9cA)t5Wo)X;n}&FPbBM_!f{iir3G#nI`xYxh^+MOi(|ZHNq)IHpq!}U_oU{lWIYuy+"
    b"Y4}_MvC-e6`V?8om@==Y7x`$Wj2R)5i9|CAO!=$wk3nsj2xbSMH_X6i>MsQy_`L7wF4eATWsSR*BUR7z-iO0FtWI%%mMk%Q(#)iM"
    b"UGSY0z4wNB%_%IJ>?au@1WESvY+B=!-EKo-F*iy>0JM}bS9|!|Pup&PYcy*r?GkHe{3Kc=je7#DwTBGwy$u_l0*wDd#6}P>{HU(@"
    b"7?l`Y;S4BvyzSsPNy%1Wr2+4n={84Ihk)BfejW!GcLC1_p|zsfTLea+y)#j@Xgy;IuO(&#aDkxOa2{^n(Kw3b!>b16Jp^S|fw2xI"
    b"jNZ%^8Mt5UcZ05VvJ+GvCJ4`wr->e>w|iNN^_|wejs*gbMv(+LJy!niKuFtuNMO>!;<?C9Y}GP5Q2C3a7V_xe(3bU~Ut6je=HKF@"
    b"2ulW&Uz#~=QtKoR46||V2&%lcAa<DC?i4}4D9>|7ebxCax2^Vz&a6RQWB81~&_-Kq;pu7%>>dEC5q@9%5XAu}H}33qILUU@V$ju^"
    b"dyTKgwz;eVgAp?5a{l--UhLuF*pUMPqAJ5y5ZAgG`4YYJ^Adm)_Ks=N6|-IgN*o*Ht<?lwY>#r(&+;RSnv6jshJ7OokQWj^xK+kP"
    b"sSL_*75xVOk*rrF;pb<faK(N0KHoTIzBhsQee$IlZIFOi%Z5rCnW?gqcaFK!C<bou1(Z%wEecu%0~F6z)X(jsG_0BUvG8T4XRr;%"
    b"q}$NQW-sFZVOSls3eDRQm-cJuwxR$Q4*V}A%fuoCju}nLQ>s!8;mrlvd2ay$iW$I***|RR$z3P^+DE{F(Wj~AwQUsojIUCLc5QC@"
    b"d(`2a*I8`5qmEY55-HeiG~v4*SgPly5XF@9^}TBgF4du4ORGv$8t4QW50-?p<Dc7=59bj<Sz0c3xH6MRH$VkZO9ca%;ov%NE|d$Y"
    b"TnPL+3&}|ARN@Hd0~dAuyAI@@OIIkolf7H5m;b&2s;MYrp%=D%e+Q)8;P+%!?G2!j_<%F69;!dHKfmd<C3oj`@i{KbL}cV+XM0z?"
    b"ze<=;r;RKSb#P?1vthARNZ26?%c1IzW=px3Ind^g^Iyxkg(mgiivp72pU>)XC)3nXxz`Z8GuoVL-~R<ckqsFG8ewiCL&PX?`HL#g"
    b"kQchs9>br6&Wje9Gc4-tna=CL9;{9vvMk*vXAL1bHWy1oLqukJOykg<-a8`wpv+U{PPkK@G-}^^0b;-a39!56jd1wuavA8~Ao$v#"
    b"@3!x<iG<saBhqferAD@gEL(5RXXcetQLpVk3njE8Z9J>zri$rRT&}Og_<g$?tQ$|Rsy?NXe2$l$O}pfSxeQC}!qbU!W9r@oC$w|t"
    b"K>!_oLsL8ddF0b8Y~#u<U|uK+r)+rAw+OT|yw>1{T1^xRQ_^kCcToNh?I99q8DR-Ci2{-{TC0?Q+?L>%cLrJTmCdkRPVk+EJ7(Wk"
    b"F=P^e^O)Hf6vwXLEg}PG<fInhf&~Kzz7%wDY#>6)Mm>*wII+7^-}#ek)mOrMxv|iP?#0`I2CVaqm3xjUqZ|WkG>>~lUgzL}jN!Mq"
    b"W<aDW?(7TFg5;#F$|PoYl<J?zOmWh6u=b_mteOPXRGfi$&~8EPOP3f<s`uz^bOnV)@5h)Kj(4m)?ieQKdw6sL4`*+_fm>0Wl&@Dv"
    b"VS(UkfK*v{_$|IbZXng@oCtWZ$Oe1rL#G`a-@<oI?*8(q_O}b$Qi40<%VGOT9PK57u?&xdfsoPWG3#*eK*^WcN~X&Jz=Ke4{@$+a"
    b"baM-}i4~7_2<zepHx(85fK>R6Lg8+9Cfe{Y!0s~r7WWYUIxlndPF)#RxggG9jWF*G2xS|Xw-h*Rw*?+++DsvWjl#caO{P%ILs2QL"
    b"u&DBw$)q1WsL2ukLrLv3l|GD+CkLQaD@PwiG*@Uv^Fwl;>vq@7v6~nOw<xr0)k+FFTj}7s7YR0%EvB_|CjXi`<ykaDNvAYL9q2T%"
    b"#?)hZk0f=^RSfvCd}#UO>ayx*!CH%*Jh8QxKXyQs6bWZqABa^`PE>Mece<oKXaxAU#{g^mr=iruZnMO+Wu=0&aUI^*eGj%wV*#k_"
    b"YY&06Auo#m()}tr%=e^D{Z&6fJS|h`GF`<%?<;8QH!NTz)l{9!s?X9PGucas8Ng=D9^dAkUugLDr5g`|A-DExyH*9$O^z5IDyUrE"
    b"t0tGW+lYX=uA=8D-mow`zsQUd*2Ne17x2YGaS18SWx^ZRzP7x76Q}|$sJG&A8v&wzg`fBWqZzX`Fv~xbMKKc8hCRJy5K9!Y>#T{a"
    b"grJ&Rv9i$?M(-8|pk?9mLPnyl7-Kzy9C8s`;f`E*aNKEA$AD`gVdE_&NSECx(?XcLC#|XpHyfzxlKI<%0JLw9wlYs&tn3Evn~!#1"
    b"8nme5UM^mR+k=)EG>fJW_dT_~>rZ(ffEGe<s$UDBWDeiBlta;!n>}1DBnz<}ok@e0HUT24^fdtoUokB;;*9B;wLlESOzbNef0<0^"
    b"$tEt$I6IK4{gw{4P`sxMG8Oc`BS}y7rOq)-zxds3*=qjH+Zqbag2A<c`)83C^FQpQ9WMSrL-bDqLM7Pzz6#)gIB^_OxB|b!Ez5Bg"
    b"hP2Ro!uyui5#ilRcA;kegkW@(us?DlE#jFP;^Ui)(v&Q}qUqJMvWMH0>yRm;53-yI$>Vu$lon!$1c1DAGIwccw`qOOeqmC8Z|>!y"
    b"y`wOy(i2<_1vcPVanwZ5`q13BW;C1a9LtQPVrDRzHNk(Y7_$wmi+T__-MuldskuJMp*I>EP_aEi0N%d|Z{#j`1lwI9$3z9c2`?Kg"
    b"77X5pebx3`WyZTnlQ`3Gh<pS_H*!q}R0@=W8^ZRYE}sg8KPt=Gm2>p7M9blm5%QVg$T3Q8p#A8Vm?YH<QnM7H_x7*fsJGbV`C`Bi"
    b"SIY`}yScZz-hCtS@nOy%D|$Kl-<8CC_wYB(z865_msEu6(H|v|sY|XOD{25Ody$g4EK2im9JtjzHZ-?dyPKi%T`9S7zvE@5E3Ey)"
    b"60(QEBMY}t*NIQHbFpzAvvX;4fbP`c^}#5b4jncPJsgiz+WCa25K?77=-L{+4M4q<Uf#4faCIHwGenWY+7NXvC{8c6F|unSENpb*"
    b"*aj|2GcQPZSk~bMDl>^7M1YIn>VZsQ@vnVF06mVJvVFE0%76NG>4IAR_^(H?-BR&>aSWh5Jblt8OsDlDh)DSd4}hM<(X^y`XYkDd"
    b"1LFDrjlZ-Dg$s;Lw<ilkPNDE9g4!=fo9y__EMMLaTcGTVfze4th>vr2ovbO7Z^Ky$-n$X86F?IWnZzRkOWWb2Iuf&3NZRtN0~?@*"
    b"9Y#$21B;YJz%^9_%x=~(r)K-1H^SsA<KN^9IZCZ?9{P_5Ucp&S2$kR=Y0WMDIyUet!N^I8^508HSNmj<GkS{`@g@R4@fzH`hV%f|"
    b"z!7g6E*W$OKtt4PGh6GqJ2@|mAQMsvn=ZxS`ZQGVQYxQ@JH@-p8{GfSNScHi>%px6M`g^0uFI@q!exP>IQOb3!Q1ydfQ?HevYeQf"
    b"2)IL!ki&n^IjPh*-$q}OMjfWRO<HBIO3%&L$UUEYY<DQ7K7x{udLt)xF5sv)bGA6yAgAf-%;jTudZ{wwd3-C=8+c0ss6})+Titv8"
    b"gSMkPIr=w|v5J&DN9eUZQ7YahIU8c2)Y~s(!A9<y-;6h-mGbNc>bDlvKTh-Htp{r*V@jXmeo|`w`4!kHP)|+oA@pA$enkzZ`5WNs"
    b"*#86C8ANG(1uJ)1+d|w%C&1j0SN}(FZ6F10f5$09DK{bNR+mV#swG}c&6Wrr0QNXSM-`|hO8KXf2{J4jdB+Rrdc;z=8O4oW*8yN("
    b"32pYZb=5XBP(rCEZnN1K^QhiT>ZRB>Y*zZuuHCDg6m*P-H6B00I7QKDK-08{Ci<gZ!llj{#0h_An)h8lE6<~HQ<8=W;V*xtbmA-m"
    b"()Z&QCn&zJ&$8)M9r5df|Di?Q)@%HFKWs$G(;NJyfWmcxa>D6_L4X(uRqLw1P@U=l3T&jvdA#LXy|a5a&Zz|;m|tL845yb?^9bIz"
    b"ns-nHh!xCMGOa0Q|1;gSP}(_EA=)KCpa^M`1(rEezSB+WuM=<Zqwo`ZhI<~SyTIn1xU|WzFMdyT#L;k(r>c|*CYXt;sjn8^i28pL"
    b"h@2)8Rv>J0x+@Xb$OssR4O-cj5>IS9$-l_h<ir8yEfXhK1ztKLtyCd04EM<#iUoCJ-lhkN%@c26&1kqgkU{S~#a_=B9#)4ANQ3Ve"
    b"l6_Z39^X4?%J)g7%C0oNy>uR@m5dPKdhjdzl;#|+o(*x`NigbqxID-u7mOYjgjh!n?qjw<(Ee0hP#GZtk61hFQzHyUV>chA*g^jx"
    b"sM~V|_O`Nrsnn!UaeW(eo9g=hnT(?!MJ<VMt6P587J_OWc%pyOBsmA^@|9))tf{7Nq?U-Vzh`+^T1CoK<vp8OQmJam%j|y%8N3Om"
    b"@m%};Dd)Q=9&JP+Z^l^*_(BDoH3M5iHqd~I)<D(rEU6fNG5tXY{yajxEAgvuL?&KXA%PPeMzpaQDtOc0ImY^M_7)R^xU%&qXUud0"
    b"Zff0xj3u9(`=yQ?YEf>t&GQU=Bc}h2z(lHM>&|XaZtb$r+pOTB+z08{ygbOPV0V7Im**0efA9rqpP-g@du1Zi{lJ6VJ>AVM^NA}<"
    b"p>7A<vEBPPaKM*x%p44QQQ=8S-TJ!=#5DHdSN_+%{(_o^MfwxzUDJnKo)==41O#;3?*to(jG|0MsGL%XuX9wH$)Gr9?=QXig|1fd"
    b"G|XWIYDPy3V^|c`BL4!|uir@}R{?6`+sLfmwQ&5OVlb)M+8A229I1uwh}Xb%!hfagqI!xb{2VN?T^qHxS=?}}J%sZJ3VFu(lFzw5"
    b"kwD98WLT>vq4qObBbiPRm<n3fWoZyH@&C|b3C3D!XNgDAtz_|Ksdwm-aQ{T6IdH;7La(AQMy4A@Q&iD%*+9QK;Sz{RxC^{??AG6*"
    b"RH>jgl}gccW@q!)cR}CiH`EkNgnJtLw@p@Kef6-SwVWr%4B`Z2kSOZzHh?hx%~3<EtjF`T7HcDUWappPUG7HvK^?jr9Wv?@u>H6o"
    b"WH7Ar^*scG))-M;kMds9B$Y=J`D5@_h@`JhkS{GG4Sw{nCk+|OLoil;5{N>2UCX7)6{-9EOc<p(30)?&2#&KCKH&C<Ti@YSt$p9n"
    b"e#YzAO7t9>yy6Zo|A97Bv`&+tB2k)wR^D;?S(VEfDFB&*YlwkjHi~B!pat6vnc!q_amQ4wi+7%mjb`!X7<CupYDS^xOPNC)Z3Ur%"
    b"oABp%9Qh+Ei(_a)WN9vD5yf!r%}e;*Uu+tLg{W5t$vPo|9}5PR1fB6>8xj754EuxCAadI@;acm5{9ChoD9&gywTTgSo!2P=DH2^O"
    b"!1&MFlN}TlRi3dhALmKm!ipc;&M>zdlRT(Qny8GBjBaV+I)rT<i662za?}D8e!9SQV=&BnVy{;`#}=kh3W)DI#_YlndG6}kC&TcH"
    b"Qj6!LG15KOoU=t&NzX_O*IfeI6UA8qx7R`Rq~zmRf$}$LBsAOpfQ_#sk`C>7X8&B=V9>ZSw@&^tY`xuNOwQJGv4l@ENa=b)>lj+1"
    b"uAufm`%j9rZ+#hC0$Z-uDW9%J8SR?X8YATJIUAjoDpGR34SI-WXRcAQ35hhj9DR)7uuBAcT(I|QF-LGb?loD5s+|q4U~y^2;FUC%"
    b"f+5mtaR4?Ytmi3v&#tjcTwhZ?ip{(mMCl-LbX=00$wL833fUA@bo=U73pVPfM0XU{(L8MrK@9go65`Aq+lc$(ZdX%jV)+U23fh;l"
    b"qJm^f_7AI?u1&%OuuSgcsMxsZBs4H(wmVCeMo5S$JW?Ll>Fc!XwGqZ<>Kmxmp|h3KwuLIu<qOH}LcrxGpu97DNo!E=?1oaA%5@?0"
    b"W}a=UUQv9M>kPuVIq~JeZLKV}0b5Nt4jMA2r3+e7CBLp^vlsM;3i$ze)Fqeyu8`5?3y4>gtf`AhFzy+_yV7EW=Hx55Se<3FD0ih#"
    b"6Yj-MEhPLI?HYR??J2#?oQ13k<w1(yFTyrCH{UMP{#py}52P6#EWOnq_O~mFK@kA~D?xtQM#!;aKg^Dw(N(u$vSq#c&c$zIN01rq"
    b"HTYzWW@M$^`zEGK>T#tavGYw#KUUVF7`%ih`IQeo(e_z)Hro;*O)=}=dO!6?nTAk)p9Vq$e<8wEA)*0$EXSH>`2F>?P%+_A<*d^&"
    b"Qb{O(Wc+Cq!_L+DQcZ|CyGpU0OXt}Fl0Q)-(g!?~?l9U!Q_LV3aXK1NpZEKsQ5;od?QjJ$Y&0P-HL!Jhe3YynQV1Rx;$M_K5I{`+"
    b"#ZUC1EQc6P6u%#t^FBUiv~+T^;v9xDYeWGHg-h4;ahjO6;-=r-!}{y>TQpm#l<`;9XVKJ)lDV#6YeNY$<#1MK&&^gJ0g2<09%8iU"
    b"{8$%+rI=b-;CnD;9n7~K`mFczLg(P^M`=l{RX0m10~GLpX)VKvN@$fF?SmtW+Qj^A&#UtpNXBUKp}a_WX3P)CL<VgWXT%b#^1$7o"
    b"OFlbiXK*9KV6lGj$g8BB{3Vb9I4=9SuTI2dacb2e5mBPe2&+E}`NFhlf4UFq(q=kRPTqjZFkE5a+&5#2|Ey0YB;Dtyme`<na7E=o"
    b"!=&n7wAu)f|62(!Xux%6PAwt;=)I}Wmvno7g8JY}6P-V25_23<IgmgSDH{ibj=MF(@h{<(*0gz^0lM23o02$|kk0K9hMgwx_tmE_"
    b"BrT#33W1d9FHi}h>Q@9WOL65!c!K|rz{Fnd<h~9<vUg4DBr50JzQ#XO)wb-4(;Q3^NT2@W^===7$z|!d6%6`uWBf-n+Z%{EiQd&T"
    b"yIxA=0gG=3n#bvXpYT3x2yibEW?#Qdxi%aIo|(4rP0TTia?_^O;S>fbfR@0n0W3_01y<@`S}5TvVIn@X^%(TfNU0>R<O=yCVCrV0"
    b"Y(W*^E4ug-FG(7PSmG6<jFK=xk$LP&J(Hh<RDIOVdS-#)0L&rJNW2GvAZgO}h?_Z^^(pa8%-F|a_vDsdkav&_GcH7Mt;lt|k)_V>"
    b";P(GLJd>1Q{Ie6KZbJx{zV^VIpd%4SeroMca}-ZTb}AwYj=(lJb51*v>%%1>A*4>MrJsr9zY5t!o+K$HW99m@PtLZ}6}>&FgelfH"
    b"`|Td>UC*rmv%Nr`3^}ilI#6&y{`PmgOv+@B@rAr<<Kz1nn+dMHkkS?Quw9O}MlUgiZihTJX-;d(b7#K##Anu*pA)VvyZa6mT|^p0"
    b"qwEP_i|AqU#shRYPi&GD96&FDH={AjuC+$%3!@$hH&ME}O#<%32XWp1t8EedF>8u?_=a=E%>`>w$Gk@~3rcC3q2@Z|6(4~rGCk$R"
    b"WfG8-o7Q(eN9kXE<SUCST`$ajo`kgaD#(INH)qjYgC3TPoAmun9XQzl70HV|iEi+60UjtMz#4y+5tvPXgGrzY$~&){iv4`=#x>ZX"
    b"Q_~7qxqh8Bj9`s$#FV~!0JMu{*kq49Fdf?MnUM24NXI5Y-7Poy*gAN*Ijgt8YI?y8CuG6V%6Wbtsa=NLv*$#MTb<8!q<_~5KXfp#"
    b"7p7KAK&quTA^lNKWNHw<tSkGDYPMb9C7aS@grtk9c;5O@eE;-wnyOE`{rPCcsv4P9T36g54HhPG=ple+8p})|r<w1KNUQ$cp1nu^"
    b"_V1r!M7*5<jfB5GF&RP1VkQt=HFe#`?S13Ym06Tld5;kmQxqb-a7QDO*0r0O5bU(yN*@PeTCLY~G;+v(IKJ`!ilK`={$N9~@Na_v"
    b"jyO&$2*6<x==}6}X6|=S+pI9pR*U#YM3qqh;(%@ul?~EZe`oMZ#>q@{w#yZNmU4WDS^mx%OUn<e0DUhvMTi-OHFERlmMa;ysJ@pZ"
    b"nQs(l;y<6UquxoNSG8njarHgMk7qh9NfR=m4g|Ld4}qh_iI#NDDhutcZrBV3JZBB`a^eER9I3%f9V2%Qsdc3C+X}UiDKI=douQC9"
    b"FSuSvolKDg6e!6I{se;a6S+(107bebNfa>4V=5Q0-Lnkb><jsqGS{q(#(+GC?ot43N&|OSl_FdTja5);AdV<6LJhX&<6$cUcrpZU"
    b")BijeG-C-Oglme*l}N)L4?OdPvGBbaN;+u0UdIUOoe71W(b*$|fmd4|8h;s_Ln;?buM8WuOykBR1VUC)q8sK51zSmZCe&lL;pz$!"
    b"cra3hnOq}&V+jz38&d3iaG)?KqIEl#iIt>!fMJcRaPxud&rG6;wFur*s;T1Fyu|MIyrP~Arjla|f3A@vCv6L~!gevw6c^He2I`Nx"
    b"Da#6A_Myg``Sg<)I8@HxZ;i<rXMWwH)d-Z>mitHO+-L#F(zF@2Ft?mw!{`3Kwj7N1$B1E(6+T4kp`^YuGSwj`&J`4wyTS?NLhRjO"
    b"A>p6`*|n>+TiGSOjY0Zc!CUIkQgurJ>-anf{8{PjEHz^__uL;Jo4k(?_jrp0Jy%W2<)3epGkghvsme>c(dYl;XN)%gwB$qxiS=$E"
    b"rpVp&rE!^k#tMgG=kLx5p-dNZIw|?GF3#hs$E?{)X?Uhuf~2uO<To)5AAi7q61;Jg=t<rd<a1RzZ_caq?Xpl?PDZBfUAqX{fPzjY"
    b"RJOk6nxW;2*_XR;I3`J6bjIIi&A>w`DG~lmOC+@Y1n2;c-yj~L>h9G7#4QqK8nYgXOnRaMR&Sj*N+N~QD>O%tbi9e?AQ743Okmp?"
    b"(A>M?=#bN2X&s*0fT_yLAIamv4qkkU42|RCyv<T&$GB4Te0~bh>)dN@FtOac>;@79%>IrgqDh(R2v4pGRqJspVYK6t{e&eHXD=$!"
    b"9n)r2|CC%^7QJ#d24CPAj3rkrBDT|{sD4JrRc-~}d>qB^DY}9M;~zXquI1aqa4H|R`6<Bz^jbM|M@u>6SSWP1x3o#Mya!%WKNW@1"
    b"Qv_1^V``sXI+jr2frrrTkOQJXGNauLNaVgE9oMV2rxH1II%HGj@)T?jnWA@K>rrGu<wdc>$2f@Q%k`hV`zY07Ythcnw+&r=RbZ>P"
    b"W7hC)b(Eu~bL=dX1r%+)4Wd?qU36VA_i>rS&Kh7+yvnStL87^ON3y1Yj~c_FF`|<nO-IOXIk}#|O@wlQA|M?tX5toI5T1wM8e?B4"
    b"6GZly`Jq_*N7=6YX|fXo1BmI;v2*6OEKrY;4_6eas22yJyxKHh_vtI)v4!Ilju4P9AL9Qf5_ZQ-Yn#8OLDFblI$eL|Sn&Ef3B<dn"
    b"b^?ZNDM;e%LtGOmlhlROT-b`cXoU}d8B#(-Q0DN&J{Y%cps+7TOcO_Vog9W?f+}mlX=N=_`vQG{^%q{iI(YB{njmp$?#A990xigT"
    b"bQ!jtY}wCUzS8dwi<((Fq||SYhbNfz?P094{Z2-_DU<ustvb&F3o!C?dhLg(R`3_S*?fYjxKTE1j}V+qj)0avC#`D8zi?X#&<Vib"
    b"$~pt$X&U7Apck(H+29=vT*GnoBkf@dLy-W*s5pj1{p{MrJc_bKg(7&D3W>E25!AhZtNLhn#27g?0aCS9D)z|0B*Z9<y>d>t`b+U_"
    b"8i-w`O5?~u`#7?la=Zzou{3zqN50TKT8}d~y@UNHo|?%dF8S2;&*$Zt9htzc8XXaaZ_ppW@myeA7w*V5j7=5vbLcuXhOZBW+qal!"
    b"`jcxGfwx${h-V1fN@y@WdULToN&j-gUsILL67mk%QCSUx`O)V7mU)deHRBNi>Zs&C{{`_|mr*Oh8BwQctNo{^Z}T=@)<$tkIb2@H"
    b"<xvOu0Zqaf#4|-vL)>vdOj%IkpO9V%nLY6Q^R)hf|45$B!biT?_p8(?W5-7|jl`g=YR_C)MM;`rlXZr_<C$MUX`IIlvjndnkK9&h"
    b"=pO5Xl3+S_g(U_buM$~UVrH=XSXE(~a0vTXUA~h}x3Y*S8h-k8y2<J|pSw%siFFxyz75`!E7Z!P0FPVXK~$JH2Z&CJ9@M#LX26-j"
    b"m~Yg@D(E93*x9G+D0O$@rK3E4lmrwqhLiY7IoB)Z`?ufZUw#>jR{(cXrU%lS^NXQR)SuAgUmFB;G-vqjJ;)fY#QbiV^T8m_K<rs_"
    b"(NM92{*jO(Gmb%C<`4I90wSZq_ekWOMX4K)Zw|(I=7Bw!<4&}EGFFjVAz%aIaXxU%u6k(ng<zQa5>#w7T;9DfeuIsY4ry6=6Mki+"
    b"<JQhgm`1@{!fbr_TT?fpKbiN{shGHjPxu}-oC^7xF|C{O1iAYmcq5jjf{s|HGW$|zq)QTNwvRH9hWZaNeRg*^7qO~x8Lq`gD}+~("
    b"sQqK7N%3crcEQ{iH^dBaGC+`TfRT}9Dm6vxS>PclXE`30jz+UT+WR8nU1+Y1G5)O#KWOB&^8cUu7C7Kt-yw*Lg&S)C-oP-?za%GT"
    b"Gd20%(tJ2DD~QJ7X~FJ=F^4rtX0*qO*5cJ>COfT=VTNJ)@z<!Dki<A5({=I@gQsAP<!(Cf=zbsA=|u5PJ=<mI1Q^wy-5|FS=syH4"
    b"|5GfnwyIOyANi~hm0N^s|ISarz)2=l!?+7T-GfNX{NAY|fv0@bIj8uNHAJj1Y^(&)V?}oG;^G<~=ka2ju@y`eb-iG$B=KR$(}(^;"
    b"?M9LG&hV7VrC^ctNePR~BYK-&w4tnG8(^6SUPX}7X&iCDQ^+%=_=Kf>!6<Rf34WughK&dn^Q<BF<bHMw7Gt4fL_K_Lo}ag0c<LS~"
    b"u51$moOPH<lgd^`X^9>9vj~%;(owtk)ia<O0nbH^g3T1>sHD*#wc+ZrESv<~?wo?!Xc$>F2dLNCW^@3o@5uPEE?KCbWH+!Gy9sF0"
    b"E#QH8fDVYy_P9Xj0aIeJ_M2&DD@m|=oo1{1`BRQISqPShC;Di+IJqC|do8#?xb)>rXI*6@5R}gR4k8{8(}sdB5@`=ixb|pR5D?JE"
    b"ds8A!07qjtVYQ%+to~EM6bRUHU?81ylVwHdJ#zj8O|_lwm|VL)<Mb~5sI18@t_wsOAW0syOzb*2M>dXG84DiQa#!M34#51Hrc2J3"
    b"Ud%BxBaJq_t=gyGr=~2;oD)m_PGB%|#ian)72%<YY}rTS9=t_B5ob*|Lo(4=ZCUu~6R_)*PRgwA@3<>hd&rK+uUS!iL*box@&*`Q"
    b"%mKjmq%NZS>)~Is2MM=~UwbMa5gL&{W*`UyQ+M?wy}~A6I-)%IrcLiuDOjR*Od*kel#d!AiRGfg-9%I*7yOQjL}vi7d51pF%1G8T"
    b"M8$!1(^@@gHsNEtv-$mnZ=V2iQaPuK>!>2*>C)NXO5n*L!Y|KsbQ05S$c+7b!V~LN*}p|CCAMw#L74p{Nw6V(c6s$|Zz{!->Zmpo"
    b"g(!v?c`JYA)>+^0DS#G~F*a^ewhCZmBuK~^W36FR{~|E=@Z~`W-G;ZMvfvZgH~tih8|iY}!-ALLW-R5z#)s?${~k23CA_QdIkC?J"
    b"g;lVCZiip+iZjHC&Q8b;${EU=RRB{P@9tH59VG~tK=Jr{9F^&YXQlbR6SSm;-~LyZD@kSEPbu_Zk?b?o{wA;0$D`+WN`g|JMUC^K"
    b"*L4?Kbw_<qAsd8*rOC^pz_G-ig%c_hovCvUitky%P^31V#!}injJ4Rqvx1Jrx}O4oHaf($P*h|<&w(wAZga#kW+YWabToda-mfm?"
    b"AD6mW>~^D%38RzuzLo|FiARN?9TL{j{C?Gz$U<?&Lii&BTyAoc)3M+&COyZcmn!hQ#j(Z>lnxrP5;P$n-D1%Tj_7>%Y#4OWIzZ4z"
    b"iR9%wSk?@)lfKXXaknDpsXAR;;O0{_Umt{CK#_?oH<YMPyfN!lS-BE>=%NfU2j~LLmx&Y5Dx&oLJ~ppErMuYGK4@MRiSAc@sd^dX"
    b"IupuuH{g}NCoyalV@+#ge_3f<ui3xg^4N9fdFAEeOas$y-gopeBOL2{DijQb_(9ajIhC}xux<&2pmFL{vWcs}zVqdFO6Dz7plfwm"
    b"&I;Evf#gAYgwPs^(R2j&q=li3N{JJ%eNB8KM5To5x0_b<C<b1t?DYkM5rA<pV*A5`rCl#K8CFjJCa;*;5_hu6t;7k^*`TS>#3N5;"
    b"V7|sNAl=|gp4&xDXMQ>4vZv$~OYT7|qilK%nj)FO{wss}DLMBmm~8C*wm(NeHtpePbOMF(qg;6o02n~kHNtvqT?mp4=pg#@k!Y*-"
    b"KfBB!au#!SAOefPw;!s7mXEFEVcm+vnI7OoT!O#pFG5hI&Na^3rJ@1KHLXKgszin?s5|Ul3$syX+A(j>{G!XA26O(EQJ)Pv@s7-S"
    b"TpZ*;L8Vo9W4S@<iR$8zdI#k&gJv`<;p2OrrE)cpuv_Rir<g(!*B6~`Ii|_ouUrax3B4(kv5KSwvO6tXB7G4J2(`gA`1F~cuM8Z|"
    b"dagj%XH%L7#1J>}G*ECvXEb-;PmLPi08peK7&B&kJa1lQX}j2>?vZ7Ozk8!e`8F3}2AzCC1@P<guta9=>#+J($0@1s(H?a@x!F8>"
    b"Z&w^6b}isfZV}mi2(>+xYabz-AuD01V$7KR@0;3^7nT7pN*!ensiunQj*OS)kf~05yddtP(W6gBOeF>>IrWV_*(^qHIkKgrVMS}v"
    b")Oy>`aOo|kDlDt*e*5NB#I4#*{On^@(E@$Ga`U>zDI}3ni+cGaSyLkbT1S>&vEW?cghs`yHG__W<=9H;iUVe13fs*VW(Btf8lF=$"
    b"M}CkmEoj%z3zq0!HDCD)e#yJ^$o^ShZN6Y!B25wp{y6KRuxB8xZPyb<luH|irK&$_YJ<A4zrr4WkGAGJ&Z`@3SVE9mi8M#SopPfd"
    b"8_Um{*MHFi&BmskZ|9doA%0pZ)mFPEoxrdEZ4WTUD@X-_wzYEPrvHRG91Pm(W`=R`1^G)T^A85YN#`h<qWc>zc0@P;yLVE}V-M@9"
    b"0DwS^Z|qvXrdq|!=$->Nhz4Jd+J|U~r@6<oQ@6+ytcrI~D6nR`ATby8<2IKv5B%P`RGyH-&?*7m1Go__JOvR2{UX21q?087ISemc"
    b"=k0S~typ!6fUGjGhBbt?B8K^;uAOsm<gV3iX`ndTlAPDVgP7{YR=DzkT5_VzukLE>=VsEb;{B<mrS?!R-y;&q<;I8sg1kx@ye!Mz"
    b"28G7k($B<wbypzeh_=Mf3Yzd0Vlj`@_tL8lb{@VJqZ0a!jdwkB8%tWG4sSBDaZjZj!@W~bXypiuv@?HK4H^S?idW>FL?|Dg%_9(I"
    b"EXusSu%>44CGq3Rj@DpItZ~S)vQA@PyWCRTbOqkdG>hK(ipGU?u+b3{fkDO8@yYSytxBjLIXI0JO6+FN<RtQDOm6BV<3M>G!fD{S"
    b">FWg6`Xj=-R1>T9kzRQev-q75LLl=zP?K3{$5fZ6D^G)u>`$Z#_T?K}VJYD5OAYM!Io5x3M8i@W%KF#Q(L2#0|Mm@y4HtkE+POGz"
    b"7#Ar3+X4skq!K=ru)rL4x(-D`-?>QAEdglxJiJ~jY#iA7#n|0j5dX#m2d9o9sZcNs?MZx4*uBhk2U*GVV(*B!X$1dC?I8;|I>8aM"
    b"G4%>rIso*Q#Do?bdKzO#=z;kzRZQgt7Dm(&vGNiz{_>XkXL#s<IF1zQ*6k?vf$Z6oTR(o<RNdfOx+TJEl=9-1*GIEn3QkZ1pD$2&"
    b"|BeOHX8<+xvVqLwUli{dLO)4db>pC^)Iyo@OQuAcaKyG!Jb{040K_?CVB0Yh{ny`G9JCEL*0-($nRyQH7=kEEyV*K*G|4VaQ=|=R"
    b"@NPw7@#HSwsH*%Vq#Cq@2_xN{TeZOGYFKjXV=TH;G2Ivg`Tr~ZJ|mo#b|`NrWyABjc&8EICPgANUb{PH=R_3@`CugKCy^ey3Nz!&"
    b"kumcYQ<_xfI%hORw!Ga}&5hLW<~+`FdRq3^uZ`tJxkYc~?r#_?+>*h<m+VK25GjxvexB4M`7QyMdh=kNd6|Y!e}VrH__DU~=*~mD"
    b"^+j{Ch&ob0nTCa!eIdgH_55H6lK2^Xbry?RQhL)WEJ_Tu0y2mYJ(h?YA6%7__CJQ^aBdXmSt$lHDxHu^zn6StvQxVBQ(zl1qZaH6"
    b")cd#~D5997@{b@D>Dr|IYdG1<zXi$E#Jc2F7%{X6RBGuwbS%6i2b0bzj$+Hk{zSE%pdQy?P!MWw)5_v9{VP882jraYf5=z^{UvGj"
    b";?%~ReuY%%fO$i2k0NaNlryl4O<uUprKc>%1Xh*m+(A!FenuuQ1oi>!2LDs%$nSSs+p>Fq)QzI~wFXBL;3YFMg|r~#TlHcU>68o*"
    b"bX>_8zqN#PT6E}jRLs*6&f937YvMWe7QuvWF^b`IU#1g~tgMuoyF&Vm`if|WL99F~K;i_1-TBP8<y#jg9K7O*=^lMnB|jS1c{Q_)"
    b"2Q8<sDODS`&mQbYR+Jt?(g)X2tO#`pIT|d>#R0R$t`k|nlXeXu46WW2VP*N!G(aU|j0KH7gsk3geRfC-4rjgSgW_fmeu=lCA(O{I"
    b"63$eZDe-!pgcdpT*D^!1Yubwf0>ArDu;>H1mqY*pHGOnU9nP{Cm?m9q0GAu|keRJ}0rd-i%wBDHi&Y6YS!a(CHC7rSk6*)BiG*>c"
    b"?U%wFMKoWhOWMH^zd$&_B%H#d3MOx>0_#&2vcmSuF-RltEj|kA4k;&|Zc7JP$ubBQ%B_d3ca=omBYzEnB4}mhKSFo8XeXUK!Du)Z"
    b"gurQEMA4S(;ex+<ak4u^iZz|G(FR=2gHiFDo4W#HCh-0kPlqozZ@G=k%)x`@BrEninXRd6$$bozk)GBHnvKD+OWa`e#0}D>{Wy-b"
    b"%qKZ$2DSouqq&Nr1z<G}w<m6-mcYKiZhmZSg8oC*g4-Ryzn1RUyXSM{h03g`zCsY9pu-kwf_2D)TA^&9x#|MCZk<S^p2U3{rk?w;"
    b"OV-<sCh3f+C+FcH>ut1)lC<Tb$~msO-v(>UF&}B*M}_i-idrebK_|@ixj9;3nd_xt1@ki*<o8&r4I28wJA{j*TIRYAQSWlYlDy0z"
    b"VrZ04#yqt08v>$3`&6=0KEb;;^DpD#?s#dUhi9cI0|h1KjVwv7?;W_8hX3A-zb~({ghi$#Hyxl^DKYu^%n6pqbrTT=YO&fPCFm%`"
    b"SmxLL5h3s5pa|7}aSa!xW51IV*i?l7x5(BPc*{#L{4+w^4$y{PpuMU%EHw(yr#XsF5UkyH`o{$%o8dgteyVsy2Q8J2Gh->_G|T;f"
    b"qO<mD29)iZBmP{%2e&LJ>D{Kc%QVZyx^!n!2d1qPM5&4*XMeDq%Z8q*`@u8c>qU`JslVVE$ODUo2#;=Y*d1dau{#VcG?AE+T2Mt5"
    b"6pV+a1%)Z2BZv?p@ok(=c51rz<`$>h^;Bw+T>yZ%4`eYf@C}LYa6IY+FSDhjv%1`EuJHG06U}&#!0iP>#%2Yy4J4nha4|qoTy!t#"
    b"8{Cw0EnsV_a#ZabJmJasQ)=nW3Q8)F0n|p{+F>}OFK6d59ij>(jLxb#RImrm`$~d14z+vSMz@qTJ=~`Y!Qp=a@$=Z0MDK%EM0DO2"
    b"IX_;W>cYShHz<TU+6OVQuhI8_g7L4EyFNYyQI7CufimnKUrx}?X2$ht4<^{sWt<p;1M25D*aV3o*4*l+@$!25&a`&pCdNs`?6?V("
    b"1G4k&4$zida{*o3QR{(^@r>tWW($WN*ONS~mrdQ_;fn>ig#X;4R=OaiDvr{3G)~iLvDhWTCDn5Yvz#nMR=6^<9?D!81D})J#&(K)"
    b")qNHkoF+`_y!i`AKA!dGXp?b2D5XI~uEF&d=?uap(`g7xc;_ua0oDqU*%|#UPs@zgZyp#fkbz#t$@0Rs!b)Z_D62L@KsQm>{Y|RP"
    b"PMA(eFZy|gGHUq^Ldo?9jp-7GP>Jn{b*h@;e{-T_;xnDzoUt@%nuzC?Hq(h>iMt-3lV5K7LuKA=T%VLndEJ*~C5PEmMfS}Q1tzKg"
    b">a{uPfc3ZYk!`BmNc_aK;d%du6fgMJ2gsFR`f0ftm$(W2;6H}Nc8Xq9A{wP`%rEHWSj6P%%{REd0n1FVpM!T6tz|!H2|M)VV@|V}"
    b"ejP&W+O$jzF@)p!bqea9@a6`G2{qb10kY>AEHL-JggEOga(d^w3Z?e2Qs%V%mE!?R#dT!62k#Z(In)jEOG@}sC@cu#Cciat@}=?k"
    b"9$?X|XBM+a6|NnOj`*R`RvB;Lul{FbAKD4mJx(<7A3KBl&E4haplEwTGRoRQVF1XLBu%QL8al=iZrnLE)T~R^G&LJSq<RNNEu<XE"
    b"TSZ#Yvc1XqYW8`l|F{dgm7e{X^>Rw>|5DiZmhN=w@=ph<;=(N_du7_SV&~kgHN{~LLcUL=WH@_pl-k%$MAE0ZeKI6{c8)=JCj(KN"
    b"v5-E|L_~YzzKXkJ$^=^c2*oan#a-1-5p++f6{QH@v_~9WI6hZk`FBYp_#9o|Nhqu(?ZIfhak`pV>@rP%7}_kjCJE&usbGtZAL@(D"
    b"jlRN<^vIAvQAi^U=BOC9f@v|%CP~TD*T2L;kT5l+db+9p`ux29@A}=W-$!(Re=YcW-*Qii^5Dh!HtAle*>KjAY8jiCsczWicC>@="
    b"*`7ZH&sWDQ3FZuXhF}hWFp`&~s~x%V@3lVBBRW7rd&)z^nV;^g9a0gs$p_!HG%|M^mzLD~SvswD&?rck*qTITiG}F8qHnezj}<H#"
    b"tdG1L(3(&C7m!JWl}SeQLJ*^65?tqJbxOA872(aUfjS!$h=7?Fu3xKY`<<i>AH&jks7wE4-jNDBXUt(Ig6K~nGmZ-<--5;_VX0&$"
    b"DZT*e`-Kb{Yq5jOs0O{F%=v4=NcL+<PDwG93?gnuHKbwD)OHXe%ljYCGYa0otsdP{x~B@vQ-k1$`mZ+o^7q<_52)GnS+B{_5M2Ve"
    b"^y1LO?m>Nrr-s=eViLm(G|uJ!#HK$73!@GJRa3a@jt+`ulrGW%nQb1(1>a0Pm|IF_+UGr!Cf9q1xC#dJ35RTJNrwYvl4;x1khxK9"
    b"(zFA4eDx&Q)H;f8zAvGj^;$lWuTC%k4?HVnYnlbz9u0quiEoBp^j0L1$cK`cWqnM0bMc+WQGvNmeq4*k)0v0(Jsxi<^hAlcH|olu"
    b"5}t&)!lnx0qDGP`uV6bBCVjmKq;6%mJ3^QPKh2l0FX($D$(mzO2QG`aK<e6oGQi!mTncr?v}Y?k<H7BDZ=zF(URC=+74IGVIKWY9"
    b"#*Qw4F^WTH6dW{vL4D^FherUwLHRsq#^i(x+0dpgGbV$7Sv|Pz+YI3sb)_eNP{AR-d`bB^fODc}VKe<EoK-&WocEw6e~LR_1R<TO"
    b"B#<|JNwXnjQur=mp}&ralogmkU6WiGjDz2)8-BknGNNX{ksvtpD}Oy<{u4S?HUY@#zT%0)H^ACd=MG5qxTB{UB1cGq3u&YeMxoZf"
    b"+P#vv1~(hgI=(J1?GBvC*WPfByg#Ik;N3#nViQQtY+F!J3}w8nvRplbf}761OT$v4B-9RsY)K0qH8oD!xjYfoRdGQ>Q)3h$;dCMN"
    b"i+cK&+nH%*ejyZyQYe9H$R0w2hCk|N*vfmWDA>gg;x|j*oK`qmpReKIvY=0{0-NQm^a4}nm$?EQjzh(RNEs<}rx*LIa(e%tY}2R="
    b"q8M+NSelVCNJ8F|w<c?OaJmax$cOnOHNqRZ&xN&SW`jIAEvjyohUPEDa^JfU=c$tU>8W}Y84}Ln5Y3~W0^1x~;MV&<ZzM(~5sgAl"
    b"PyH0Q>v-yry9hpRU+JYAt?M3qVKpN>C^Xot9g!ekRep0pHFYPp7n%12<!v#|(Am^KH5}H9Bf%Br-Kz=N+{E=i3`sO+^g|{wv^DH-"
    b"R0`Kz6`K=g4Yz!?@h#2nwo{%?S%2K?wX)AxCR&nqAxUBK%b3!i^Yp$ivk73%Rv1DfoiqUJ4dJk!^P3O}6`bU<%3RtU!wdxrDvQ`H"
    b"tS9Xa-(!K8p$`@C^J3U#YHX)D1;i27nZRD`r6Sf)K#-u?!#$bHmCpcumW$c(Pip`{^+z+|lB{*ZgKv>a+oCBN9Zu-+789r}DccN?"
    b"O&dl0HB8k}c_7CXqn>ok(_bC{NnkhITjPaD)J~1+-KI_gms}euWiIZ6PJ-3C=?3>`683(PJxIFqzLw;YQiK1D;h19#&ow?b?5XDk"
    b"%@Fofo#iq$Ufy{O7KpI$KxPar0g#*ur~n$>w}X1~vjHE);OR*g>0QVsO$_Q6V8_X9J(7qlmRaM5&n~ttQZm8SF}8D|XqEp3i)4na"
    b"*=RT{%T5zrra)$%6@JUisE{a=cXtzS3D~>2auKo0&+6!<io)u%i=0-N#;T6qypgS!uDd)_v;*F~iHC_6J_AVvx=P&2{IX@kZ!-jm"
    b"Q#Sx%et)4+JK5UOF%*J$5`uINJ6Tue-OT36CH$P13X;CT?TlKwAY{II9as2851mnD|DO&(DE84(U!dQG2>ynsv)^(O<UQ1*Q6;mZ"
    b"PksbA*$rW;w%;JK1Z1ZC$o{zt$5&ym<Kb$;^Q#2A!Ry*+t*MDLe2Bl7-`Ks;Ka-E3<D;HC4fJuBAcOxXi#sWX&ibYJG__Nd7uMx="
    b"d^75MN1B)o2d1*=2P%j)jh;L|0Z$xbmep$Q&q$-9(}165#HK(d(=48YXQ!)_5r5Po;=~vt(|yRZW1@T$^;=(ABauDFOAHelCirLH"
    b"y25A%M0cS;fSI){n&H$jBw^*=5D)pa%sD|z3vm=f!rTh*LZImSK<dN;^0-D=I@ILyqqIDOn%cG>i_jm~xr`CuHNjl;I9sZKId9jg"
    b";oT=nSJ#T_+<i20)b~_%b%%EF%2lf!pLT-fF;hGWhiV;1{@aO;elg-K9W<Gyn<F`RUJXp$4Mp?BAf1a_{7q$McIRy<vQO=E^@8Jt"
    b"9CWbi$}XR?+;YpWiho!>{iUXuuEkzGx~Rj4*TWH7*KW)(b~|6xK&S*o6dYnb$<GOC>s!87IRkvllJ~;Ff}vX!7?i(RrFEoEu!nO("
    b"i7DoK7XQv*onC$UQa}(Zeny5Y>1o{Bk)chhSsrNR@o$KYN;}iz$4Q;^<0s8k3-m<H{o;-5DT<t6EYy3|%wMLz7z!t5S@9+J)G+4f"
    b"uCkm-^okv}$ag|eRD%FANJh{4Gfiw4g0Ep8_2mNjF~AF>Y&{$|0V|W#TGF!~Y1U=KaQ4y(%h5Zj$zm5nzWa${ln}iYZ9j)BclJ|&"
    b"4!u_>|A=CO_#M0Jm%CYwY-hy9@rFes4$g^q|3aE^8m_||F`8Qef9|)>w<i9)iJf6TN4c#duHK^zcFjT&M-x0uXNg#-DJztc$VQ_I"
    b"r!GW3JAqRUyqT}s0urbzeh>to-gw#YX$6=`VSSkNGpsxEs!4*9&XKQ<geg&YddE->ddEil28u%|Rf$Dl$}eij1%O@v0<qF;kwvFK"
    b"FIV;krbE5W5r1`j>i%C_6#3yLlSe!?4SopKf^FMg&U_2TBy&bTFcf)cxpR)qYL|nul-g!~;?QThbjSP5TUz0~VyGDr&!A%@AwN7q"
    b"bsPeQS<U@GVIe$-R?}wmrwWll=c)4!2jC0<WR~Be9uF00cDn;PbeH8Ba<<}%6PSMr2)X6I+Jw#kx-jDy25z)oO)q@2LUi9~9tpFq"
    b"!k?}wlY@R>NjtB>e4e96fYQpZ&2|9N4<Qm-H>kOk7Q=k@k+8c!4daLF+^I9n$3_0D+v@2UF!?&><IWevDymN%$$ZxZ-mz8R@v$9&"
    b"u5n=4Wc8$PEav)xH~Gy)SLOpf@-bGn^%GV7ptm9p>kmky_Os6@sqHu`q8IQ<&e57e;xm*?uC+%J(@C3ho*>*WzC9KRc`Xu=*cW5`"
    b"LMh<k;-W$M7@)p|rpmi7=#W@Jj{01Zo1ASk(z+PW7Icrj{BX1|9Dj??)|TWf&-}a-!+caDyDo!z@i5^$ODOsGFZL<rT(#7?Y4P$b"
    b"$%HZsh-TM+0&pG7FlxjGM0*-hRE1=X*Jux$I+qg7m30+UN!I2uuep7L$=jIBS>UmVP|wbSBTWj6C)nR4L#15a`}EsuE|eLNK46x7"
    b"v?3SH^GEQsC<Y3JRnBf(<^3u<;}fxj5_-sOl#!owsv<V28EV`U*v|6+i+P>;pk_}b>b3iV9vIr5?CdJ*16WymppPUx@_MAK2{Arm"
    b"d;ioxz6=gP73j=O6TTn`?e;SM-bp%Ba#cMpA?Q0K%a2BUYJGu(W>O*=QZ?{6Ji&QrKWOU4u|PLIy9|g{#8RA)el&{^;1U;iz6<*D"
    b"ZXzGPYDNwicfrZz{4`hSbas|~V9n(D#{I*ZjBbo`J2k4Gb>gIm<1?ymOsb3`nYZ&o4!C&Xj0|`RZ?#2hicVM2;M9QnnPIN<;~x7e"
    b"pe)p1P^Aa$c}g+RkDKf!WEVW{@Vjes9X}Stol)2j4o*J-c(q<DYS|oyV2mO}2`%sN*?2^z7Jn5tw!;UwVg+Xxmqg@zkz0UTAJF%L"
    b"5g0-(6f=-am|m%h?N!2jrXO9FR$Hiv@Z=nVp@0ke^j=}R+)h3ao%$?S<}0<uu$R3)iV=XchQDGxBKj^yWy|%zDIOP%mea7-YogLq"
    b"SFO-!1nRH&Q#U<!su{l&q{tNVr{f)xJ!6wA!1CL}q!{SUc1vZqTF_+2&y4DjQ61Ax{wf@E0WB@*5CJ&##Pac$q7~x!Vat#T@x!<Y"
    b"_(_|zw&8hoy?IaH4qq<ZRe!{~ukSV1V&^<c1Qp#OF6Wd1`5yA^Qd(vUqi{;QP!ERj%q=iTyLh@un?{U2UCAWpMru+MUIb|KRI>|+"
    b"b|Y+{Koo<1(>SKZ{S+apjCU+|3HpC`OIigvPEP4;mIC#vT~8RPb*N>R18d_H+tv!K`Oh*kM}z1L!R5+M>>5&CBVQ4gfH9*4Mze;("
    b"7AJ={E*dS&X{V&ts2Ta|uIn=fJ7`#nqFt0iJg0tE!HC~<$hkM%buC!l*Ku%{N=wrE8_UaDM4$b;Z!h2MO(j9Ud@kAl)26um#u3NK"
    b"82FqqX3alJ?K0P$39;ualQ~{+;Ny7&pt!+QT&x-4l_#8#_M}@aEp&<VJYmJ0>VGNkNGkm<ZA&2{#)lC;04W102OEx>5~Y!=k8~Wu"
    b"f68ACFR{&RhIYb*HsuIrl(jF&98?-qmg!DXlJJ;jDe#&q3NEK){#P;Hv86U8JuE5(ytNl*Olj*$38vU6$csRP4X4Jg#05d*L&%5i"
    b"aeO;x)Hna{42DuvDEzMhlL`oUW&Q%owriN@9VJamDdiL+u5{y1!0RSKv?ox*DyR@1*t9ATWQ(w&RZG%&z|+m4&3z2cFf#Rkm0>b<"
    b"g?PPK35atOTad0f+Eil5he=$v59gVF{WGO7SZs;h%Of!pd9ph7tX|cfUP#f}tU{(R6;D)F&g6aJOu$9$N~of|s%eS^YzfWgdQoq>"
    b"_avqMg|;{ryF6e5^%d~?PE-PsUq5A&?D4Z*9$mNz?>Y!*kJT$uq87%N9X}c-)O$`V!*R~eLK1385_ei315*U+gUD!{*8V30+b<D>"
    b"h!P9sMR<TR*tt}e#pHm21orpp8@|2@Q53<m6Bh9Yu+3_`!Q1SU7nb6^iDc&_N6z=H#uvFdf<Rp8T`zj*3z_IF+1>XEdM=I*!{RS`"
    b"Hhy?RpzGB67t-gL5~)zIn|=A>$<q0)wnZhS6!-QJ*lizXvNU1z(A`!U?~^G33x_)^Jj&3^)^6NS{%E4R<!3MKq3Rv9y=3{z2rqO{"
    b"cLbV_lNs>Dz7Sf-b^^O4x~Q3!D~;4>&~Nw<UQZVf!2zcq)}fUSg3$mt`1BW&)=l(l+5XJkDgh+ISvs4nU}*Jx3Pz8*ae+BY>a;9D"
    b"d9uP&mwoD*?xM2<_b8YRb5BXc=(6=aefkm<yQcBEc#-W&*?`z03vm7%SCzS-nGK6fNgNq3nG|<S)z9Ail?I}e=cK4KGb2FjFEz!!"
    b"t2~xnLjcgYN@AFeOpif~0Ob}(B|0~rRsS4IHQ?ARwYF|#9ah`WusMgmk!g410T~LWF;Et5*9|sN%$ETmVOomdi+MHA@^)3eNht$<"
    b"m1{ud_YQ3_li+L~&*}wta+HwlYfWQ&f(~OOD0f&LAI-}|km*d-vaVu51||ZEGbwrQNQu&+xMZTvjk(iu3o>HtujRT}GE!dO71gE="
    b"9!t=$594fC_!k6M_yEAW#laoXz4|h3DND_$LOZI!m{p_ybGGPL0av86`GRb+zd{JID2nhZ9<82BXmY=bwRwXEl)QLwf3|Z^5IwhD"
    b"cz}FVEj#t!VH?V*!#?^-AMMBsK*|CI<hcrR8d!_OM!s)KqDb+Xj_8RK0NGI^*GZ!WghgY;68z*S1lj6+?&AofhHo^*KN|Z!4+%Y$"
    b"v{W3~$7IjWmf88=i0k=6O?QRxvRVi*%}fe%{HE&&r=N_?L=8V<!1ikh7N(6e>(B$Rki-u%66m3u407dXy2uA*&|_4O#Nqz&eb#BQ"
    b"n-}?nBud4>QqxgXj=!l)6)XOdUT3!kU;m+zn?uX&+v5s&qi~FppXJc?SG`Zy@I|VqIQ**i%9`Tu6+pO3T~>!PRYw+m#b~Uza1>9U"
    b"#)RAgs0T)>Eco>d@c|J7(8-h()mp6dYkz>!Ehx^x>qi#+Sw5of(Tr(fdH59b?KVOTAE%6V$g3HcO@@w5rKNAGBKW;3F0p(Mg_4|q"
    b"nMOglHkTT^!PzDDkk3Z$=hObEJ0Kw^=QCj05mi46bc1oqg%Jk+r4W-sc8O~F^$jhe{VmJZ=f#<#Cj{>dMdzi7&F{%lCR;LRc^uX}"
    b"!avHtRE&!V-wJZJvDT{q$ykSIkaJuKGrv;?bL{7(Am$M|P7kl6Q3<D|gY{iUa^+nllvts&k5r($gpAU}-ep1cj?rBE51h+f%RZMN"
    b"7-IiPq_ieGXJKL{;x~in!_B{IM+Aop;5Ny~1^V4(bVjRY{5k(zs?8|8d$7<pSRBVT7EWD~RJE<Irl4Vg>ozxf<3Fxx9{1-p9yh@X"
    b"5&M(SzO|XUlEm%)(W$!pd^j74m1^N2Cb@>YcBYW4MR{>mNZa<)MkwJA?Dg0%z=T&e5mW0r_O$J}pEqk*j_-eqHV!YKbfmzvXnSzR"
    b"3ZmXS#H8k9n4+(GgMkK;)1JtL(Uv_XCdD>rhbedk(om@ZAXA1(+!fd^gi#M)8b!l(&~=I~EcxkbS_ZkV0_Zi;g5@_u@6@M9QabaD"
    b"d7Adl(qnz^T&{Bs+r^E32^N<*W$sYU$cfp!FSi)g`klpY*Z4j^*a{)yS>-lpA)Bs1JCwl3mBfx?Sy329;<kC9Xk%)w`A!ba*pzJn"
    b"oTIUFK`>fPc#e=E9GbZ8tEM4!GY@RbyhSk=%Rx?;cjDCczAebmi8=|)E~LHN3nR0hu2@RVOe3+|E&lA$4d!y{!T|;Rj}z0`m6API"
    b"=cQhY3HC&M_}ALrANO;o`_PeC&o4xFf4R;TcGTNgtXru*3K2C0{Px-`+ko+V>E1;c>n+0fW4y@xOx~Q6O$|hqp<sD7wtgRLbtRL9"
    b"Rf|N2-B$HFIS$Km1uHH~NJ#v15<B8%&|&of#-L4IXGD3}(odVTbNe2kE{fYq+!O^3CF)nG*GIo6%Pe-44eeR~^=46!TAz1%Q)}P3"
    b"LvBfcV8-DO-@Z0ueI7(^{5<MzNuKx*hTk2U?NSL}AmA1Eb)RV4ou2<3K>1iGOwSDK#V9vI-mOFMFv534XTc>OtNRy2@FeI4u?(>y"
    b"-heG-+1UF5C3IGajaUOdb}4WIObbj82OX8R`<SdK1Xh49?*sMz|JExcDvaJoXIM<~cyAo6oDDQ@eDE*S{P8-2vPZIKE+mTo5k<PJ"
    b"KF|8F`n|0TArevKU`o2(l0$-0g1>NYoTUsg7mjiV+SvFSPSG5$0*4~^dYo_X0cDIwBp;huLmWK9qg*47TnL`g%kY6<46IyLNg~}w"
    b"Z0*jmHu43rvI>R0MlNZ{`=n99U%keP@V_*-;BV9aYrwIHhCBu_T^#7K4j|aC$h2lads&+=hXX+8)>i4U)5%Xu4Gv_%tcHcTv4!!3"
    b"t`q39dXLb)4+J-}|H=e8ZHwHYK{cmCrsv#L_KcJ|Ke1#($Cq24BCF^APk+AA9$x&J+nu77h1ln}1EDU4+L||R#}Ey9CDcoUN?3lU"
    b"7f64Bd4Ymrum`xDH%F{)Ych0n){tmh^QxP^z<g7l4r3LXglxF<PYlE6MVYU6`QEYNFx;fg^kdtKGa*_1yHr9nVDOrz6~9mK1>byk"
    b"D8@jkG6<cVU-gL+z4=4r7DC!WOo?|SUjs@os>h8YSwtnVykHpmJuA94w|&6<2>)w<7rXRZr{WG(UBxsHmO7)luF3;E#4%id=-zGM"
    b"X5~g4;-cYQ_pspCmd)vpLZU2LIV4CJgmZ8CsolYm=T{|e2H~6d-0{AR>(y*{w9M#ti-{c^Q2~;?+8spPh?b_f1f>-OJbjOhx0PMN"
    b"zATQYNM>h_O7y_n=X$mJ*knAK5U?P6%4c^qU<Txb7F`qeCMLwvi|TFf>FYJyc`a}#j^9id*JnP<Hh<JVx^R}W+v||EML|NoBrO`6"
    b"Jc2HWf4#I>J}56sFZFXVqeJ?BQ&Uh&3q}aA<|P3~NZNJ1oNA&%Yc!*ZJ}~4zSWC5>Cj_I2N(h10`S3<1L+~ESXJHlkjuTe7X*k#N"
    b"*2H^Uja$IpCz(m1(u>)_lePb+^2YjaMT>RuP=ZhtP$Cy(+CK@Q#73-Q64e);@F3qFJc~!Hirm;4CKfy>i*p?MJ#pi+gw`etuf<&Z"
    b"kKPxtX#!^MVo`-rdY5O|RVDh=%Hf3t-?q)J-|+uADa`(;6rN%$8_dZ&>UEev6>@fUOAy)loj^~u8F}h!OVf8B@2(M|Jr=OSV#0zb"
    b"jKAX^r^mg28`zbl<Bp>1R)iK>e!R`C1G8rRv}y?j^1b2hlt<3F8f}=folsa4beN{g8+!Chxt40(QdNU4Cf7a}V8PiNS}_6HT|UM|"
    b"K=q$L&Bh!3bcSdzI^xMmNk&)Pq)PH7yNx3|^oEp_2sh_)guu49o`Y!aXCRNtsjOo^kVu)~OkfhSmezG7;z^<KNj)+}iYTCElICX_"
    b"<2|3N`s`Zw{X{2!-=ItF=s+)$V*_oFf#TEc(vq*ZxXqY%&oXqgwH*$Of!C@0COQ>AGj0ictvW1Piag#a$||$Em<i-nBfzLY?3w-8"
    b"hIA<qOhH4^J2AkZ8YV-B6%fMU4<I}yNuq$-mAH+BhYCN?q37`b7yqG9*Ohp0m#6i`W|bt*q`Y}8YTgtBVjug!1Vv_o<6=Y@Ez<@E"
    b"Y!H7J@P(B;vg*a3i?q{pcbT>f?Zw3)rHR2{)q37VBwF_B&b{@p(nt)j%5=#d$0Q9}&S?o@PEGhQ%noy6ZX?#h^hm^p@O36Q-XckU"
    b"+zp2?pH-Vn2_E;bQ%VObBjE2y_n0qdp_$>2Fb<j7MNs2!U_%4~6+0H3ymn8)#w-*5k|7`t!So8=As}_~k?2P=vEh@zhir<mK4|#E"
    b"pw(KqF1DvwT~#f+Bd6#EO>yxJmTfZS`5^XMQUt)=4f}NvL9uVL`!*mBc9LQqt=Xsy1eFt2a15~-3qF}5)qd!qTafV~LHjLEoLgSu"
    b"9M69uXE8Yt1t>@L8F5U}^_&?NX;Cg#v7N_aZZ~m;k<^%PH-$^?EyS`z9H(PwKt6SKM(ixzSuUyS`i4BlzlQ_KioXr|$VfWL!PYZ~"
    b"cyBm^yC|3YxYb2YAp%#Es#gQKk;K@BBSF4XC4<F*HPQz8D|??HqI*$?0_wCj0cVuu+#>3gQYNX(6*SI6A#T?J0t^2s^v6Cqj-6r*"
    b"7ugKV{XR?hs@%S{PJ4cSU&(f$dqg?M^~#V{PvOMxr0C0#?G=qohFKZj8c7sQ)vi6uhI0xi6h-kCIz!!L;(98j=-`Xd+i~ioEHTo+"
    b"xLO*U4~Vh#4Ha(7cwvq{$C$Rbn{YF+;Vt2@VY-u6d2;<AzroU!Rw$1~4Q!+kvm{i+lT~L<+Knjf6I-yEGK>}7M56|h?Y+^-uHKnE"
    b"!xex4`XVb&2%*xV9Bmuw*6hAi6U>8?ie{VF$S9?gS?RXzyQUkxLo!I5|6M;7F7PG3xYFdBlRgHM`#nwT>NLODKqZQ4vND^bD&Qr3"
    b"yNi1PPp0{Hyp3P;m)rGq(7(OA2vNJZHW3atuErFT^k)PZ1)P~kNCVtfJZvBi=7tMa={haT!_{v{hfi+`QpN86Ds6K#-$ncaF2@0B"
    b"PxK&FiDkZLGLfUURF^fQMAv8vD_x|gcj(nIoaMn3_)669Q!X$2m(eOoF6zWhxSzt@zT%GCK3NA5$bl*PG(8grLt7(_0SG7mi^e|l"
    b"i#Xk74ia{D??jLGb0BWdkzG0Gs$7`G&N?>JS5^?r^wsCbewW1uZzfEWfAD3gg6y)Q^a@mrmA~+4jZH<|LCohtg}yF<qIP$42va=b"
    b"D8qdOq6+)7M=O}MsLKLco0_zgStx@|s7zz7$sHdFEreJG7QhI34u(?c52K;hN8DwP;xwi{e%4{(@n=+1C)_C>9Je3t`H^dDC+Q88"
    b"Z>inF*z|IwNEpyo$!T7Or23J$E{NflSTd2~>&1FDAUC(0TJiV>nC826<^dveyv|lK2hhje%8nPM=MO*HaG94NwwNP8z@UHdzJUAh"
    b"PYnDnch<VA6w*|eCpOY_ZLFm9{P`bHxb&Zdj>pG1SWS7y1eCg=fnVug?OI}?F2|b03;XyO)ZKY~$!AU71zQu6B6>&(5&^Y*RkYkV"
    b"jV|6Da=`8Fe50ygx^T~Zw9M<4Kl{&XVDPQX;Jxu>IN(i4xmQM!oEq?-yn(2O!J_4h;bT}zsgpeU6=-61p2~wbvV3xv`6U<xbYiXR"
    b"(U2dDhVPub8T&gji(9IrKVXYP4n#|SPDf7yD=;YO&kQF9fwa9|7GXEG%sj$bM_50U)a~KgEN3#n%$Zp~phd&uvJ^zxFAa@wTS+rc"
    b"X!D@qsusvx$LsYEmbr4yDECY|vl}M%EYDyO`uEP?O9&5WC*bYl&2nXfz)$+#H1wv7YWtND`XC?y2zzvNNnwv}=QHCf=5sRG<#Rci"
    b"!_GQXG9BD}|A9Yx+y_-xE>!q-(>1=ccvb4hfOwH7?!j9JAi8)l!!`ERlcvX<69%WG&DK@E2Q8lPqg(Az^T<@X9O6l{$Oyztq8VPV"
    b"!g48;VRm5EMmWrCMM(R~SE47={jglE84iuSCNOUGVki4MY3?Yx@Y8p0YpCeLBb<MWnqrDrA$rh9fLXVjTYL+s(I+js=?h)LRvstd"
    b"FyFi_!Qd<%tP~pDkwgum9b$-N$bCT7uT&Gc+T5qF^^-t$&^5>Vh@s=(K1}J4Z+_1aWpn-x=r-9Mi<WzNU>w<Z?SfqYz<!9cGm>N6"
    b"(WG1cyj0_coH8H^d$1T1u@@uz<U5s)HOMJ?|DD7=rU>^$3E;CT*P$Fw$_xBV%Nih(rh<7wCUvqnLyKzrUKo~10#*%eW`WiwXkJKG"
    b"m$K=DGpPIReXW?O3)rP^He3O&@dk$i<hh+orPyv%N}r4(ZL@*3aZXEddf~w*wY#$gHm!r7CPEWVedc#7{v7!}>}BSBf}!6fEWpe1"
    b"=*ID9HG^GXRb2axNjWhs8PL3MnGY_-?E`Vk6YE<urevdMG_DQBCWYVAKRkG6{4+G0>RNDOEu67I<sZNH_golBXw1MGDY+jd^03jS"
    b"hC8b;zl8g`^mMxqp~M-#v2RkKsyO+nY6+v6TeYF-*4t=~SDhCAk)DVXHcZR)q)Zd#QzOBSFlVgA%P|;1%!in`wy->zBinmKT9%<K"
    b"Cv?;XvM45e>bskA*rlenv)W7uSl@^{v5R)V);5Hz+W=icF0fswxNNn4xfbUq5^AsEYGRnm>U*v*>TZ9$P%)wi%n)e`)KcZ|j}Um4"
    b"zgt>gh5A``i6Eg{zL<h{J1p3B2P)X3K$r~>>clO5qZNb~f1r96YqL)s+RAmBzfBe9ag8dOKEmZ*t7-$_jJWHgEXtqj(t~&`b~K$e"
    b"oIbIPol^i~$8*}WClY3dnC0q~Q+WCyIW1J04_L8a=HJL#49fzx^o<p-G}~u@DPhQUB3x$W;)o;_>&}CQc(DtAgvjQQ@iwl+^Hcbw"
    b"Htei})ts}me2zl|+eA|0mJwFchC^!KZnqWKUGj@j*r}s@_fpi&*X(rI3(3e)_s`!g&>^<Ut8f#Pd5iirlE2!LER0TCJcUBmR3h4!"
    b"lR`P${*KFj90y#rBH-CnhLS%i<?jnGaXqSE$<H?t|I$jSmQf2)+Tr1Ru2G@Me-kZepdiB*uCnA|D#q*A?_(aq&+x$RLM2jwrY^a?"
    b"38iwBcce)5{6yhD$ydsY_8|E^(7``=sbSu_^;C~X_?)Saw5{JlH`p%b2Hoc!{J<)(%)*6*6=*R+BR92BEE&qAI-tm3U#I)46B}I3"
    b"oN&})oqldpy0*#l&sxr08n%b`EjtI?-^B+#es-tC+KbH-PgCla9qhL~z$`ip$eG$)*;V``a*~n!Co`<0p~NV=U{h2YQ$~p+ituxj"
    b"a>(SQ{5HRAelMcOS1SoA|2&hjis*4@t_lASy6<G4_lGMKW7{_{8S3a2oI2}BKT`6$U#u)4Xc?S!9msG!OrFv}8=HLg%1MzLBjzP7"
    b"5ycNO@Q+L0NbrGbLfbv+^szrKfqB8Py5`Dd3oFqPa$SY9r~H}VLoZZ17-C+{oLR6Z>2?IqK^^y7QdsM^Nh)k3-N0c0l?3qHE%}(1"
    b"DQtEoOvFa(7Xc}K%~`jM87fO^>fkOi2eXMO4RM}9ultng*Stp7+^8U0T6EtP`>jq~s&<_VOkWKB5He!Y;tR!Cvg5j!02~%M{?by%"
    b"=+)T#)TqRML_EFCEQmSt0+num7_CkCOvRzZQ#Z-3uy&v6tn?DG%U3HsFKM?UOaLu6D6;Vv%aw;(*^68hX&g^CGP1+2zSxumwUuoq"
    b"6fnQ^znV4*%~2&_L)K=O)KOh_w%%!F94EVEq>WRPC1r2m{++*{q$k);hsS1baTdx+f8IN?MuG}C4A}Tnh-G=eZM`h#@mu3!gu@7}"
    b"E9={dFai6lIBPEKGPF!avJ&A6LNRpY4Y6W^C|#@dU>9!F>68jTxm%N6hHS;lne5{cb+3bZGmz#KKR(BJJC8$pu%pmgTdOAo7_#qn"
    b"!jN5A<<OM@*dN?a5N*n7r|iO!O!3=4^d-xRO~{&iaaZiNm9FqF2b?dsc=YFWWe}xu%p-{qFJ>s^WoXeVEvDKf!bVI7-Ke9fxbzNo"
    b"#PvYIGcqEv3bP{2=@^+mWuVzhpJTGv>?Tq|?xo+dBp2~O>^@Z|Rxm=(^zX|Zo%{Dj8RRd@%dNogNcAiFEm*!nmdsUHiC5|xtsa9{"
    b"%(r>}-eq@>&CtMK5_fU(!qxkeeTcYqW)sV2>X%|*zA(9&4tX36H@*PZ%WH*NZBFORj^KO1OnZ=yE7vywR<#xprP%ZDnHO>t?ULad"
    b"JXg-*J_WMlr7u`wG9jPK4cMSTLCu&|3q;s;JMObBc)Z1DUVo@s4{Br1gP8vuZW)EeB3`9%nN}uGyxc%npZ5pXck3rJXRSo%p%U&n"
    b"gT_l`6sZM$_waMBB&|M@h7hL*=UacKeGOK8(TBhC-Vo!{_K4kbn0c-RfejMpZ$ds`4}$rp$Jk?(UeS<3zMv(KAf^$9F-qb7s1eTr"
    b"+E09rZLoCG@y8doDChTlJvO2<6{V<h0QU!b>u7?*tNM+A66L8tTHrsI%b<i^_k7Mqh%sqwIdN&L3FWV)t8{tll*cPxJ(e=BV<%=8"
    b"pa@(GP;B~JRYV*u%=eI>YtEeSKiEiJNf`>r3uN<N$p2`(P2JE!l?6!6+o*re?)57V9MR>i{h{sZBjK148R)M63xZM)+InH+#RmCI"
    b"4dx#w2?vuZwm42cre<9VBtNO>;j4N;vldK})XFN_BFu@Ah-}-}B&)#2uyV*3gD)|1A919~nU(!vk$Ggm_-dtDAK-z-@F=1Q9c<w0"
    b"4)f&62=JJvuf_8{m|9NfYuX-J_kkb(6V&d0uH|Ea)nx)MR|M?sSCLm!n(-U{(1NqW833<=Yha!5lqycPTmAeFIk-@jq`g<{*(w4?"
    b"voxp29(os*Fn6V$|4DRN^ZPjqJu*gZDe5eRm4nthh*J$nciAoNLX_o4H~Zx~HDeO%JnkvZh}`T52Je|*bl`BdyVF>FQLzL)6_{(Z"
    b"#C*1Lb~O>q2v$gp%%|TRZ?so_K%Rnlm68;3MgurOr|Hb9srgkyWd_{yK|Fg@vtOGNT)8ojp;p+__ENr89OaoFjLmeHIyJq-rq0n^"
    b"P9YGFhgkAuX~MV$%WK^3E(I{zRy|dafT|*#Iuu(@kMG0L%y1(sTPqesYGOS)10XKFhnR&k!$@=%R^Eqww3;Raw*WM?OpBmSL~_BE"
    b"HRloGu|2GCE4;}hSukb!h|O^AH(a%s?7_V-rnv!a#FD48R$*yI^VkVcs!1&hPmc>24Y|)?T&>rYclk_<JH|of>Y>?jq_8QA6(fsB"
    b"mdUPdD5Yzyd{AAs_9^{RPhu%&3e6hpv$$QCbbbN^not6{@Qo}@KNaWZ5yiz=EBVDpsxWf5d78yi5G9DRVUpAb@^b5}8g6&DS=}6U"
    b"j4oll!3rqqI!F{t!5=}%#n|{=XVcrh)y`_!17_M^ug!;xJg=&zqFv<7o`Q+$PT_Y4Z~Zep99QAoYUEj|pPU9--N7u=g-PL4AOkA_"
    b"8I@jRq<OI7df3ukWQN%f(E=<0#_Lh_+e<=3#+^wy8O<vcA5}gSOKe0K6Gn3wr}Od)LQS|={B@o+Nzf;zR7^j{7)TEtv5azdaTgn?"
    b"(VTLVYj3wpjSV{BFsBf$%U*-Y0@37%u2JRwqu?-Fc`;yld)SZ&VDzhIG#R*`_kUs7c3Vn@!>X*>OiUcE8g|3Gphyqcu;X<L(-tjL"
    b"l|#WzmH_p@VN=L@W=07E@|uVoW(0PHBgKwtdu9VbWEACXBOV_YiPLMQxZwU8DF-=T0y5m0K1vy;>YnAE7XeR_5JL6Ro8-cR7G0AT"
    b"BjdS?p8(zD>Lp+25215g^=`+9B?t$;6v4$ohtCIRVjS!BqTpucNDzVSAX_}N_3uxYw?)tVW>;F)apYWNZrYNIk%dOOIaWd8b8zvo"
    b"B&NFuHDX02*l=aA>A71_=MRs4fP*;=3i)wRMfG+n^)Y~k7gC)apZkDX-i=%w+XGgRk`Y`}U8*)m=*gKJ=G2uqQTyP6#%bDNr*A#z"
    b"VqP$rExP5F6uDrEWlUqLo#vU;S@|JIP@6Qr=(*#h94!4cUBnw?E*-TP{q1Q*&>;(i%;4jq#;>EzUr7L_3T!ars~<f77OJI}rF#4m"
    b"@reo&MnpCl+~CL;dy6{XLS)mBEs3%n6b+O8OBr8za?s0akdnvbsul||Q4%yQ_+U=D!vBHr+vv*e9O2eK8Uz;@>#x=s_tnhv*UrV0"
    b"LkB(wGFb@7Na=KOFihCta%h%$CqZQn2<YK3$=8d}^)6_QKZWg(hDOnxwhsdbmpgBXGueBdjt<370$GB2fW_OdESB)jVu~W^&j$V?"
    b"r{H+>BdtDi*<4{ebIPwaEPXC)Sg-T8NpekM(;wkWzv*vI>5>p@s+TWA%_Q;8kvcvx7co?ELfW#cIy$ECY<>%698Wgz2=9dA1qPFh"
    b"$6C?8orw}TMYM`u;~)4(ZBxH+s71Mp`gZ)5W!Ep$9BP*ws{JQRFO*s)FDJ7Mo|o2)%QuUZ_hwdXf8A$v&8~Tyy_9oWC<53FQblo>"
    b"%ec~8p%UPYQLP1{lKbGj$5d6AQpdDxsCY`RAN^UiviK!O@y-ZO6WcB+V{j+WwdOWY`*<_(ks&Gb<vuWeR#VBJqSR9+ZDnMBj|9va"
    b"jo|>%vDEL3V%xCTDIRW%hxhD%yDKdB2{UYm2u;!wGN>*>ZdmQ}1b+;-0W@7aK%+_)4F4>dv~g4^-AiM~Gv|}G5TM8V)rlyJX-232"
    b"$#m3VXd%OZERQ6~y&zvi5Dn}4A&tDhtu*hO$TOu$eNnET$&4Kwa%Td=G=iq7k}4SW1Za4d<W5~S+qnWi;cX~Ci!{wbT!n@Cj=Fo3"
    b"`23F#%oj$C5xf(GqCSeE@+9A5(bK+lUT<HH;!>scRX@QNABkMXyGiDHK8G~9h><mR9fTPa?mKreAAw*zGd-r^h;W6zwAFIvF~kaO"
    b"gCU3Sn$kbap6)xa=7v1@{&e^Ty^S&fevRcrQ3hIH>VidXz>%GgkMpNyNcP1!3ZE%*Ty?|<wbKvJ!&iSV%_5uf?(7j@l}ab5?LbRR"
    b"i&wfE%B5Mey%C;!{`^FCbY)mX+WF%owC~+1TZv?dK<;OP^Qfg)0on$K>jX#u$qdp>>Jc?`w>S&j+ee6-ioogWwABz5+aS_<^nJ)B"
    b"Jf0*zDo0yZOo$)PnLM){6)3*QOe}8)+SVHo3%0b3J?yVRUHSx`inO-cR3^)p7vY=vXdziN={11!0CEkQLi!p5@rwO)1G2h)xZ5!S"
    b"Css^gf2n8q(?WprCKqr!3MMIo$|RuIVXxS24oR<H9G$$YZLCII@NZx)VNn>YAPiIu*iAS%VSs1#qWv=B;r8T4mhegC>~IF-UcCSI"
    b"7}Cq{TSArqfCB2~xm0Bt8H3mv(h}t&OlWG=*E1KIGRGmKZFKuOc0vO~XK;v(>aSZu#r`@3VG$TQlpI+IU$7(Gf`LtYAKIxjx7lcO"
    b"6L|UpsG`XeZ&;b%NA)U|d?}Xa&_$P-%7aZ;9`&LwM-5Yo1(YE{z$j|zW(_tauhG2(j2u#^btUu3q@N*T#ImewieHXMdogH#NhFCo"
    b"%a5;;KOU9(?i8V+mctQq-+C6G6lhYe;SX?W8bxP1jn`d9tHHHyH1HkCOX;XPb1L-1rgP%HlZkj>T61jfqj7P^YP>Su$AdXUo9oEu"
    b"$l^A>4h=mUp?~g}4^>7IU|DA`Pj6%gH;J-|1WwRvJJz_(o#ng_ZP9fO&rXb=kbJ@j@3=S4Fb7G}n`DA|I(rVW!!JxMSv1K4)6SHf"
    b"vWOb?E6AfrVrte0o#t4T<5?u=6JUh4cR2Y1c3*4JOF!KAjwJ61p0%ifq6_68|L{34(Ora-#}n)3tVc_!pKz~<aXv9J1rz)-1ChjD"
    b"2$u8)4|r6D&*`-PyEw<VMUKacrh#q29VuzDZavviZ(II8o{1;2uNgQETRw%MQczUe1^FRgwxBk9DrMz|O5m4)6nCwFRVG3h0sAI0"
    b"e$>)=ZCk+GO(cwqF9#9_Adi!qBPaS4CmP#mH+t@dEAY}U118v^Tfb!=Xt0!af`1b`j0zGpX;9iSg6}TA!;c_DePz+2{CPm%u)SDZ"
    b"nnld^Bn09EEWX?3GuajYCq0__;?gl`#6&&}YF^yQ5bK7kndbbGAaJGHW19AchuE`+_cNl@!}|S+9xHZX5qI@Yy!<5ls~K*jQKKrt"
    b"CpOxfA?pdKGYa)(p!x(sZSBD_Fo#HaKZ@L-k-e^%EYh3=kcu5#C3oVC;~w*EM()a);unttM!5eKhWSI$y*<{pm|aZy?xrC>@xMOf"
    b"JP`Ca@$r!8+xZ)LDn=W{Cae#YJ=OWV%^Lk(<CRI}=&7tjm(|~Y+?L6i!Ql_yl+Ob5)N#2I?(4l>#Fo1M_s{0n53RwyD#l#h&E#!U"
    b"8VEcg+zh%IkT8tpJ5sJo@h8`K;|~Pa0gY=oU8bEIJ?=Z268b`fqPFAW(cUY+F$=b0*ZzA@2Rqa#XD#1XlJ@>Ku%Ws2gz+^8(EZIe"
    b"ej=p~O24p`SWdyNEnbcb?XhtTG5nejDn;dOnXJc4PIZ&>S6_R3iHGAT)GmfUCwq}78)@Glh<htmSfZL0&CuXCCjm4YJEu8(ZfX4~"
    b"2EPikQsAevVtK;{!T<_7E%i9CT(BGj(eqD|*glP|r?#_^_3Q%OC6u1d@~4!ZgCnt41w&^!UC6(yY*^z8s3@Y5ri8K+Bu-ue%*ET|"
    b"%U7z4jm$QPbdc#}fZ*ca$jEwayCcSMnhNa5Q^3XXhADQ&ppYAB+U{Gep8mFokP^aeN?L2f=q1|rPFA)#ez+oZGKGn21|(^mE`MuX"
    b"m+&!5(ZQ+}Pnz(rjkiIR7Sjo%hB}^Jo3l1KdZayL*5i!nZMUM8weL8M^NMFgg}S7;;8iTYJxx9NNOB|RLd5RO<m~u>Zw?(5XQRPc"
    b"-j-oa#?gN%K{_DZ9Xl^nP7XBxP-D`9n)1v6vll>UZ=)1M!l0{_qRV|W+YcPdYS=2`U(#4sWpi#_vv%JH2Qc@8{zOycau&hl7uNa?"
    b"4{LQ7=vd-+%5?;&tlUfLY})O_JcVFzP?|gU4p50Zbx5bDCZ$Qp6t2->6=>la(@<0}sW{5T6H^N~8V~GWz6M|PXHGLkHReL$R_TtX"
    b"5iff>9zEeHaZaGm9@jZSjjZ!534<fnWOdUMx5sGl^#1#79R_lj|JwDh>PF?Im@b=?Tf{XZa5>bc9JZjY^y;Z`dOv39yBD{XAbcF>"
    b"L-Aj88$ElKn}jo&kK8LG(<p40x2H&Fn=~gk8M_K$4;`DQLx81Sdj%AO4*B)>j>9CcZ%FEonnkB$4dl;Pl??z6^C<%VJ{bOc^X^X("
    b"ynCD*Dbw46ocedY)>&ULea?BIauvfhlfXh6-h$cr(B=}bfvI?5xhC8OYfR$b_XHL6kf?WtJ0E!6U5k?`KW*WtHsM7Q3oTheQuEL}"
    b"3S5b}+@R})y*0th0wrbM#VeZwl)F^Qg$O`4ZNI<1Zpl)Z5~27gpUacOZO|y`q);VPwf~VHI{nY%EMro(_T@k3VL@#V9;=}dPqvk)"
    b"R`921#&pOEVTYU1Vg+DBN!~>lYV4Xz`OXIK6GSUQgoi>E+*Q04aEUdW?D5*7Av4p;wEqd{n@l-F{7V5&VSOPIWtK(^43#CA2C**2"
    b"c%J0%QP;{oOy<@*k23>>B?(o<`e&WeV(vB)PwOQ1ew(T%bUh69FwS5gGxiiFRBI`dZiP*%aq5dRN(8dIxi0fy)g0=+5pxbeO_WNY"
    b"Kat>>k>+Fc86HoCcfqlqJ)CZv+H83+`Eijle;MivR@TOl4xL5-d}RTQvL;Vz<+g3MW>GEVvV0w>Gw!Jd$-;oBsd>s?SPV)|FV6tH"
    b"KaBpgeheNWgAHgFQ;Y#x+ZMy_vS?393ftS}7J3>w<AhEn-tfCnmCWWR$<@4)Rw2Dau()wZ^qbJF`u8yf2I3A_a=6~y3;>_GsuK5W"
    b"2G?bw)+f^Lgu-Rz6f_#2`90uBlw+F$WTDR^g>R)w`d_ORQt*OhrKZ+hG3$5LMcxP~R3-;o5F8e;pBHi=^{W?K#tVsjuG>3zW$Ucb"
    b"It%ItUo%5b&wjEE;>f3yj{AY{{Bj6b^=vcCx-KWJbMwXHBCL}=D4{-m){02>RTPVH)%aSEoCoyKa%U}+NCt0hKKSXv+@*xs;HvhA"
    b"K@Oksz8Tbeh4QVroV#jgAJ=?U899~SS?xzdBw!E(TjS@eFj*;pa7r`<V}rn70Yw^d0X5t~gZpEh4aOwnFXZ7g%80C_ma=oRse|0~"
    b"!maP~O*b-1_PfEu!~D)9Y|ZMan*`Zw${?l-$>l$L_HpNe>RMpzYTz8kPB*)4C6&*LS1Zoo3sp+lm6LK3xr~5CR&3RCPS(t$6ZsUX"
    b"K9R&*#H`1KJRD<=zZw)0z5bv~;_g=(csul0%|)%X9dnZcfJCN2!UsSn#r()>n+1!&_@1(q|Eb;PvlGOW>AYBZmd15eiC>{wN(YI@"
    b"WxUKFsnGARl8dfJ{GlFJ{tp%G*#|27b^-mUYZDP*Of~p0d{_rn5Bf{x6tXo`No|L>jWa^=Gq)`m7J!e!Noy0dmRllan3=TjQ;epA"
    b"mZsZ-$mWvXuyU18cYFU;L;bf0v#f`7zOg?c0@3*QL()orQ#Ba@LWqkmcBy^=U;hgLKUcO_bc2729sdg8(NZ96c?g0u)EoO1Rqq~A"
    b"$N=U6(P^|7yp5tQz_iHY_?-Ge5D-G1DbL&s?K$p@K(+DVuRP<)>JdqSC%KDIt;4bwrs|--eZaR|7ZyU{KmKS`#8J5Lc<62H?^XZO"
    b"l^GY`0sSkoXZEz`fWa>UCzXa2y60MYyW-3@xASSMBD8zq(#{z^g)Rsg%Mhjo0Z{7E>$fBH0JPkHek={)gEZzH4YkQfKE1y6RqR)W"
    b"H0CftN=cRjhXk{dSJ`Zi74KD%5|`d@3lkFW;fbal5u_D0iLM0HWxqA4x;+>8iP?Z(1v_}XwPwL7*`<U>53!yV!&=zS5~TEZL10#v"
    b"`BtTI5UTzQ@^^X;@r%EBXx${9cJ0zT6Tzo!Rh)lt@6b%JG23EI-cIs2_%#f9Hfoiivfnh;Al(vPk+6VOY(WQ00v9B$`}riH1=7n#"
    b"9WYrZn8`McR!j$HOMSgpCU+usU`$8iqA}NIbd!=ccwF<k$h3&r?0u_y_YqeTy=w$38-yp?NrkL?mDx^THn~U+;j)&1{(TDt`D+<{"
    b"1$rR4gb&S-tgp+OHal5VUs5r1N9Kc05=aLBjP(5){hJPm_hz!AEZ_4zDNb!3ujrRJs?SEW7m6KY42XrfKWUrxs-Sm6Qq0SSllnP^"
    b"5+rqxqiXr5jK*nVRB+^z#|%szg)?UAlZG5EZRyFOyCW=CR#uv5i}TUyGg+s$NS|PL`m#c=KDIiWOkC*;$SH?h-ksX80V`-1H##}V"
    b"bQ@Bhp#$yGcsc!{sB4TF61*KdGl6xtt@~UUpRU3e6Jyd(4%~j~oene}iD-~T`H32<pLmd}Rh^!XxbIF5GS2>zf*g233QxgP=q@vC"
    b"!9G$e#W+H&4R$8X{#r)zJh=ycnmo}cDcuSyCdjM-BGW?!aH{Eve6{rzbu-|0Uo6wL&5rw)J_c4k2y4GYmwb_(n?oJ4SZOy!jq&*U"
    b"7XINzsie9b3aiSBDpyAZ;HW+)Rh7b5v<h3SqWOXgM)aD!&XYIGs67PlGmnN51yt7qVSAX^CspU5jgrbC!yF77-1~^g;frak7o6Pv"
    b"TATO)Fa&dD*kSavIS~pUIUCFOs`ja_*(I~$n_9c2e~EgHVT;JHsP(1y4Vx5)^^14nMV~~0A#2k;iYy#7pxAtBsYi8yK~YuGy?E}W"
    b"H;ReFQ~f;*vut!H^!WK`YHMUie|zA=`Ki_u6^M3zHHG?=B`85tE)?6_yJI$GkTniqZ^$_d$%Ek8mhF{RjO4?NvV{;=-r9trP%v_a"
    b"N-#{AMT?%X>JtHCd&8KOMIPJ|FJQ||^>SqV1<AX7Gi0*r?|bHJ7MW(HlP$LN)+0Tkf<=C&f~sXD!2@KIHsq|domv9q97qh%#KEq>"
    b">8VGMmQ$2&TDLqCwn57#9Hui%s?pGbOINTymW~sRf9M1U5@#{xZs$_D&|5Ilt^fCSbExsuo+lo`;?VMOh*(Ma5kMjUJyfrRWU@Qb"
    b"o#VpTZ^Gw9>O#dfAR+7>FtI$qL5us+1tL!e=h~k;4z`8@WhZN|vu2_T5rN^qK7R)h9mC3!tV+ZpH70xdKx|xZ<G9P^(Ik^z5aQ$9"
    b"YUu3#IaA38Ev$A3O>B;n3Z{~T(U_@_jK$AhUjkb{adiKsiD>jFDnF}q8{NW{7>pU8?CmFzG4dpV(hN^oN;)0$6J#LwXT=G2f)EMe"
    b"*HMe{u6skm4db2En{FP`O*-=?{Lf^iUg-D$GU_UWi?)Y3K?|u#<CpRJ%c?W4rhk89OCk$I2_T=~oCGAzDG{A2`*J1IyUtVL6E_ed"
    b"VFJ)_YiNy29PeM{-~&V?v4#lBLmgfF?@g5hUmlL+;eb1;!VUKC!k=$?xFH{WCwrGpYxV0CH)z?Jf>JciO%RFDlNO)?<6+Uw2FeF>"
    b"QQm$PY5Wk8$;`y1ch0mm%=h?tsM?;`p#RX#7et|(v97vW_EOO60gjQbMKv+-PWZ&nR0&|4n4QS;e_+LggHr}SK5j)IUy8$+WSXYw"
    b"{gj5v7{c5c_})1~d)@@mV}9U>t^=qunIusBd-!$6>O(9O5;Kbf?k~mx>7ngVaKt<7vCC1Jz`8H_tnads*<p+RfwIhKy})6tU?cHX"
    b"$!QuIB9MJY_MGI87b{%;s>0yr>V|oam21h`bE;5|4EFMrDGE00=}}Ra6xG*!AHqjrR&C7PMl>Jte11qf>nc`XAz!YCiZzHU>Q}kF"
    b"rp3y|JQB+|?%t?V5E}T`taTl#G@&eiCuMj+`x>Q_s<tz880LP47xe9@K0Uk{&;vsje?;r5q6u)N#QBuuWsDeTYd9Sb1Y~(i&;xW;"
    b"V<WK-{sL`&F^03+q<m&q#vt|68O1wOW2NR&B-Q9kH95HN{ekoh^6qwh4%kj;!zf47DTrxuR{@10fKX2{lP2D6ksCRhXxJ*lY7a~C"
    b"4zkLJc>=b1<U9meWrAZcQnnh;!U9_U9R1%v>vTL!6%!AN^JOb5=IU5*yOZQa_~7#eK7c)NkV~%MLwgNRX|IWcZRVk%5DZIM=Jap5"
    b"i126OWnL)zx--G(_2R9=$>J5Z#bRhQuthDtt7ZP#1R3&9i>MI7*_gsluEp~4f?~ak;JuiX`FO1c+&Ye8UVGmi<&xsV!cNHY3J(y-"
    b"OQQN}q{B7ylm`n7ePvM-epbesfRX2Q63mFuP>T*cgU18RNFkE|Xi=9(%0YfA(YsqZ&ULS>J0anUP%LlU^Ik*U**=N-A`;8UFN7j6"
    b"asbxFlR>9u2LMG!6cbW8{ND-?J~d#;_)Tprx8l-{_l32Q=#MWMZi9ht8agM-fNih?2w+9ek!q@zxTQF&nTaO|0bI>!ac9J$PmPTy"
    b"GHq9oit=6w(H7~GPZ)9owh6c_bB(<A8CAUYBGT)0sKn`zk>RY)yr0@5LtEPs-QNYDlEOivNsMXaI}#(!aasx?-xg6AX@FSSoXr>^"
    b"+>q#!l~{I-<bVLbxU@W32B4=gg`H>_UMH%OHsp84UtZOD{PyOwudV9F`A*WW$6lPp>j>Gt=4UlA&9RtMDqzs)67#(};TDKCtD-!k"
    b"``&Q(9RZE>#wu`8ihqyMpZBH@E&dw3j@&G%%TGKs@)wIO0ogJb)(1jP3F@~~7c>$oy1O~sT1~UtWV+86JEmr|;NGMN!nl+)|8{b+"
    b"nvAfMO-)*0e8+`(uA)OKLfj-|#+}`y3qI(sPep`s3KxxfSa>~4u&RRFt<`VQiz0izbtf=EidA128iKHrG3IkR05Wv^y=*)K(B>>B"
    b"f$aF1RRj3+eM~Z4_aQ2}jku!9Fj_g&_YR0V$@#ApYk*;_h0>^NcXkQIW!d@&*qFEiH7EXsRahR)Dxp8%45Tm?y%G(Gbpkblft`wp"
    b"$Jwge%!id|z=1A_Y?69*rd`T1T)0<2l3kFYIhG?G*%3zdV9CxMQoG}2RG7}+eAqJ>MvuAx%Ay2_i^aYa>1U!_<?p2Q{smFMJtcDT"
    b"0=`1u2X=)9G}^h|{9AaeNBxl466jWtDN@7@01(0ui~`!NZ~ku&l%mjf{sVA|Bpd+w_CbtGuB{H!%ZnZ`^R1FqL$ISmS`Zq&!~ud8"
    b"-G!mpy{B*mZgs%F5N8Vk{Vt7_=t$+sVPH2zTyxq}5n(#DtH+dRf8w;ylBE&#9dMH}8p^~TL>LlnPMcsmu|jyShfQQtE?W(4(+D_r"
    b"CRaJ`YQ)TS5)r^RN+)N^d;wbzRnfEc+7b19$4eULDJm^;iuM6As9=He9pWYC-68R!fo{l6&f5+P_6KhR9?*Mn>I0o!SA?c!@#TaE"
    b"LLkNP#Y5qr>KSo=64o^<cZtSA>xefI_}qPQ0SE6G%W*)9e|5X5n3K8BR{Ll$K5Rj>y68<FkO*P=snx7JXPB0hzcWu_b6c@85B&P-"
    b"N5z=S$nlX$F5&Xn0^nR`+s^E47pO#k`H-G=Zo6+7VxKpo@1`5H#FSn%crP&OtjfcYoeo$nMfN#55Y{K}PUuRD1`sm~{*hE<+QSER"
    b"IirWTxp3W>`FZ;J53GLP>yVtj3KRG07#sZ&Xn*+`u!H;3eP##ZMBqq7Lu01+bniMF`ZVnn_3kclG^XYM@eH)voI`R-yRI;1H)5Y#"
    b"0moO2JQW9461u!w_4tyM1x!ETyu`7SlT@q7Hm`KxBFTOPKIk$SIj>T}U`|_nl2AX*&LBr)&3#?xjq=0|skKF<oU&~$Z1O0+e_D)5"
    b"Ekg21VgRXw&{G-=mHl2<=#JWw$_MabK442l8<Y0ZtX{(8{tyfikJfuYo`8CLKX7o#8($ONjZjV*F!m$a$e*80rD07#uh2irvP{0R"
    b"ZJhGCFr_7z4eVt5Pb*`<$LmkT+#s{CsXY3v+j!~+)HCN=q_CJ>j_(^9dJYsn9foHeO{$!!mwk=e)_=}XhcBe9J0?S9>kP<PSf|%("
    b"h(FgvT?f9j>I(!mT+*(&Wb%y4$8b%IKU$XzcxSml_C%)95fCFker)_OHfQcXI%bg&0-sfG_(Y{WwMb|}w`zAU%Cu5cWWZa5XlbB&"
    b"veTkkE^tYFA{L85AT(T#;?+c}RB8f}`dJXNK5<4S6E}or>e?NHpWAWzxP@cwBM1oDH<b2a3bi*CG&10p5O1)TC+aB%2Yq18OfdU("
    b"J0w<G!FQ*^>$FC~O1~Z;I}kmbqEGxD)gY;m;cgPb9)SQC!f8XSbS*`mA+Sh?4OcPWz6bS#{14r2uiQwG^6&f|0z4EG>^AD7S|}_F"
    b"q&jUTbQgpSBl+($N~9}o2PqeR*DQL(fwct|UG?_H3f3P1+K71(b>wLm=-Sd&2A!K=*t|`;NM=687Lds}i^+x8ZFY;a{n%2&13(r>"
    b"_9viKNl}0z%RQ<hRbUHyq_gGI6u<?@%CTqJi)wF0VxFN&fORz!gR3K2ji1^Kl+u|%(gYSfZ4b|EIp_}y@vo5+Z|^1!!>$2qbC;A!"
    b"(%e6SW8PJD?M`Lplaj;h22|uX5?9-admE2%r9owM;hHhOka!lVa~1EKi6=b!6RM<mQ(LxpA-<etMgT)bZ^5I(_Y|M?T2Fyl@Mz1i"
    b"8#ok87eqr6)R8ZuF&c;Whk7to<4RmxM=zLGh5E}oG=g9F(0VB;YI8c}EkI2czUFD=3f>%bMw<@z+U-RbrP2~f=4Q=-o?~Ztsuc6!"
    b"ul^m5e#xF%A*E7KY>JX*MXuiWAqbtPeh4F&XDrkcr3_f$N9+gcP}1cb8lYl>xu(QWnbl@d*<%IdDeZ{N?P10GXOW^svn1`HIGLDE"
    b"z0_g_Iop$!-&dx>0iEgUt7A7<0^uC4I(<+niQtylW*V%bBBi4_y4%;D!(zhBu-qeC$p<TQXo8`c0<BC?By`?;Sk9AR`@A$`6(z~s"
    b"U<QhVuqz-wb*K_486!R#aNDxlNRRRu>qNW1UD=d!NegiF*5F6mE=Wbr%!<1t>Sn(2DmdaI?z}8jvf5b!vgJO)k$1YWC{9?r$?(Y<"
    b"kGn3Mj6FlUC&}gTvD=3;p(qiIEgQqt>7V}n0#Tl9i`GrX42=O&AeD7iz-9JzbpI$2dVsrRy%mcQl$=^@;XIm-!d?{|xLO2*9Bndp"
    b"AlB9*-z_s~=;*mM!bj9T`^I;xhf7QVWStjstYS-l!+y-_&4(&DjyjT2MLH3E0v-r0YMjs532K|;!N&8$6xlVv6`5cfhcova-|(#G"
    b"I6z00QC}lDya?Sj>6xEzx(Cyzy}&@_!EC)wIOZ*tiKiD|<vS*QCql+w=l@*LIdta;60$c_XOR2)?(N8f?I$J$v$c);7+D?zzwE}("
    b"oQtR#Efr%V$M#;_&)9RdLBE2w-atg0AID;+`lfQbPP3$xc%w-@uzALl-WV0`5y59Hn#F+9*9DfxS7$5{?jKa#iNX!g<5u4d!7UGL"
    b"csiDadj86QgjNKJut>sCpJ7NiDsS5<Kp@i7luM0R60JC`H>RAebr0k9`0EHj6k_&2;C6;GU#&lomAM2E*wVue{}rISe4`2=hW*J("
    b"8V*X3-wnDqz@<|hbO^ykJYU>(AM~_?hMMvvYWKvs@!$rkr}c}X{0ZgoC!hp}(hw>tcVvzqlm8)Lc9@fY&WT`zFh)J&Mm6hHMRx}8"
    b"mjT44YkI`QlBa|6h=Yv|;=p`;mSZ?1eR!NbHy<Q_7;Jtal<|H+Unj|g^u#d}#AJiaK*NUVtSLt8%Oaa}S%=R`yz$5s@~$Pm8oXU9"
    b"^Wd3;naKc0JT&~y69mu<MN{tKJLO1myO_cMtg87T3*~5>2pDGS7(J~Y=PoH2;r#{gv9RKkAvQp3X~fk8%d~zU2pTkx$S1&VEZ<NH"
    b"ndrrBk!?McvrroIJenBj*pKB97}d60f_s4D-^KKa5+RGnwjMF}$XklA)i5MLBKwA4kpB5^RM+5gN($go&+}5`gs6MRYxAKwVS2Oc"
    b"kbut`*w6u-Et_H*JI(R~C$r<IKB(3aZzQ+>E}vodKr!JmFO^LuY3NYzq@kyHln)7M-#_#A;^Y(Y#&t=tymiXGZ`cG0+J-i4kicj^"
    b"g`!Nl8!DQ6A`U$A_B*cu*?KSL`NPa`Y?}_!(#d4Bqp^dX%fkii0@&f4%^)^KGugt2!(kQt0^E{#eObuTHq4frBsN-H7D9<8POJ`&"
    b"&&|Bu91LK;P5(r^iS>KtLKYd@6Xf_HK>$pdgq*Q3Ns_uwn+eQe!=X%}bn5HOps$=2H1OX9hn=jNcvXL2tsdR3qf5`_d43>{b`IrZ"
    b"4zcj6D?J#jEF(g_*3j_iB9&>+!m-RyebjVE!2`97xr8*<OO!jCzAb^8lc6UvTX47r4W>_J8sd9b(zJ(;KLa82hPAikv40N?`w?XW"
    b"@M|ux=gE&Q2;(`c3c@7*R9%9!ywDY9eW<aLG$gtKmIqAzx$g-4E-+tC-*NTdFf%+B{@ldW#7%feX1kSSEUt1xMZ=?@$Ex9C9Z#Gw"
    b"*E#|(=1NMQM0nYJOBsm@1X5sF00XRPxycpmnoa=?wM7K7<3<OnZBh@ts*}hGe8*+CxaBxnWkIf?haPy-!hccH{4uj6`Gw9IE1%90"
    b"ihjO0Ch1>HqS~493yq?tP||$BX096T@qWhCtcIPZ1KAMeP;rZ{k2vW=O5232Sn0a0GQq6M66-WzoVD1c=8u6cL$_Ft@{91)d`Z_U"
    b"v4W7-O-}~lHmQWvA7}IMIJ+6pI-CUJjGv~fNL~jDbb$aZMjV~Z3bg58ER2*72HsHV+X=EkGh+KR{U}3KyV87~XweM1X0+(P@mZWR"
    b"96S9-I=djvT;27&D96Z8ayV0ApARh>(-?k87}=%*@T0YeLZEN(o#2rY6u<_dJoJw-rN5X1$WirPlU7b-0F6ahc6rU?(m_Dz|4=II"
    b"2Q5<444Ngc>98K!P46+5-$as|p-gK$U$_rNf%kk=ZYI{GPlsrX2bltg{=1XMHP~4MFTvmC+jPfO!<kn^95g*A4_r*C#Kv5)_&t8a"
    b"XPs2@L3*ttI8B!Qudas==wxUmryo0U7u&gCp;qh3dS^t8=O?fcd;1;4c1>&ln7lCvyZK?K|22eraHwN*EW+-#p=4}r5I!4noXQsW"
    b"ps%EvpsG;Tx}BRnRx=Gop>EvydgTCW(LPR%<>t7glNe`mdGi*U12gh;pTo|o-y#HtiQ8{q=0@wX-*y*ywC(<fEl~j(Cv%{xA?m#r"
    b"=V6e=W(9&IvzZPf&C7WO&DBy{GWSou8radZK3YiOJ1=JEQB$%go`uxa+N-uOy!A$#m;JlyeEY{cO*4Qe<!Un1dSM59$-?3^PSb9o"
    b"b|BD30Zw`bjSC_PLPjcSi_f{C3pRLL#%3)9o)cGob#Cg_d~9w+G70_AZPnO1&Zz2QU0xjL4*!ElXmcE*R^O?N&w`4EbpOTP6U6>a"
    b"{0Hxpvra7h{~k?u8liript6#41|NT9Ln5asS^bALvSiga%j?ceR}1d2OtLx=j#bReG?^PI9i;S(Bf#5k{(8%#71HZ=peZ{>_p}1Y"
    b"Go1zBygJE{5gtw;MqAE@0kfa}K1k+uZg8?(GcLbQ6$?CPUEgtuDU==ZPfm#?QMi7@iM}D|H>Pc={8#MrE~Thl&A_dU7Oe%jT0Sb&"
    b"(sa1OP)vmnt2|d9Dz^Pj#27QUF(UDfz#20#j4LPz{jmnT7Bz{?LB47c-*#&_ocPe%FIh>cqth-M^L`d%V!9$F&tI^K1OAwG#U<d}"
    b"6>O1SONc8gC_ZO@r%7@w!Ao$q&GW~I{Urg3CQSu)fooo!hglOvCMmcZ5IDv0V`V=$D`@?ZWCf$G2O3!<zm{QscXO$=Qc2($nxh^)"
    b"KugmAjgd>J_eWFMir6+Jh<1(YQ3wA+u6cChQyNww2!`LtoVQ%2>Ok*FkAzJd{A`5xHSZhOFOM<QtsnYNMUQ&8ZNAP&f2WP-r|-E#"
    b"nMj1ZBK-VeQ13v!)_AUmkNqhJv{DMx&!d~@fjvj+b3)z?@0gQJr~gU|n?TXFdKbs7e*j!z=>AB+^RPFzTHe3f)Y&sfrRuz`{7GQ}"
    b"GD&091}i&r>>p0j8ott^i(zFkB$yULr^3g6<@gD0!(>}VN~Eiq>|6X<kH!;<7sw^()aH@LF@>S@J@fw5u9o#O*YF0L*PW6p<E%x&"
    b")K$ZUn8$QY>kxzpxBZPMS0mYby^E(T(c~i70DUoW{xuett>yV1nMfS6ajE5`rwt~zZ(cEV?T3g;<vrYm$$XMkXk4LvR@*Ya&WM;{"
    b"SlM%azviV;rubPFq>q8W_uPZUyo|pIGvOgCiDS{W0-D=u*k#FDPLbmQy_ZREipRK6he$-EjnQ`t_wv){ivHh7GvwjBTDM(QHdfAH"
    b"r@rJJ?o{dU>`Hf!ra?Ej8-dw^mIXzq#}veQf`&b>%VZRljye4n6)E~*Ay8h>({)h|2?Go}j)z!8TH5T{4^#npBxfX#52Nd=gd8}p"
    b"#u9EavT8aboHhKW6IUnE1bVf$WLgALm-BXZN4KK1_05>z0`77PiU9;e__eK|1iMV6y<-r4K&%d?n+c?>hH52m2JNSUp018Pmmruc"
    b"Zb#I8c90`UIM=21g@o>10X@!@U=hDyzSS8W+@g~>0<;-Ki&i^lO97D9Rf6|iI5|LmRVX0M&kt!{xsShNGs!6k<uDDw#sOrN)7V5`"
    b"fOPl*X+}mqbQ8TyuX}5htz&)Bt5*;lQ~Vfn)iF5p-u@R_U+6QQ)xYz7Cgc1qJV!BliLgBgo^8<EtI}~7e#VRHs3s`_Hu}D%1p}!l"
    b"cwsTBLdGP<q*>}H+A{nQ;sVDG5sdEFTPVRdZ#t4hA?)2*6|7QhluPKKC%B#{Y>;6%tutHNU+ff>pd9%<WODM&OfB*5fzex5q*K$}"
    b"d7R$te`hWo{~x$KFxMTA%$yonppu^u7II%Z51xlX7V#iB_E$!_X6RlX#FhwgE$&1sUc~6(W_pXJcV$m2K&xFsi!VCgBVC>N-`kMm"
    b"Y6@0SlhuQnj2~iE2t5#{I_h(N45l$pxm^fS+02v}gK}u{)e8Sip5Bw2ARu}5_mYm&t=S!1n@V3odkf!~3L)iX4-^V!X3M~H`@gA4"
    b"3mL7)nEDk8m}pmH3?+jsE{Xrj{2)Ys8Ik5=AZhrQ@+}1N=<or^`L%9Lovhr5jLXwXB(fX4wP4kgfhh&RxsP<Bnpl9xR}+{sB*+`_"
    b"{>itbc@le}Rue_ioD`Iszvr}b=|S%B%sd@%&4`&pn>h1??tW=%SfN$J8E0Hmip>F1D^w4iczj69otn{}q(5Ua&y=s)f;X)a;lS$k"
    b"@`2fO4pm?Z=_E(M^R)JZ#*~|w8*07dd8#HoW9dNIC;bkqr4i$caj@Iu0T>NJ3)q$1Oev<LZGu<X3%^B0&GU3>l(KK0StM?AL>3uW"
    b"XzlxJi?VQm0hKF#5W1a!z9d4Hsu%psMBjrsf5!vl(7lg?iqLb3ShVoOi`6L}KKs+0L!gmRMpF;fYg`_YQ+q0BZFS_ucrc?ohJnl^"
    b"h_KybBU2Z3rIyyiZt<>N>|>O+DJ8U=STv(7AhnBB_z%@;Bp*DRXL`-Ov}MN<J8{SJfYD6eeg;`0!VupfV98uvd=uI$GbjS88N=uz"
    b"8^(dDl1CW<suxD4o$8o1^i!9x0zyWq_RT5`1%rz%mcxZ;niGP08*wMi$JXB6#U~_nlj5tp=RfsaJJ|B=?z7<CEdUqm?q@Bv&2RyJ"
    b"xZAaSYBaC&Q{DQ52OUZ}&rNIAvm)myTHLIP6r2`f?%Il)ePg}d*&r-sGN(V~dLLiZNvhloUFBHX^B?SoSEW(cI|#-LcpcpkU;4_H"
    b"j*9?FS%{elEMZ95WFNo;R1u6M_8us8#_e>Jw#tBYzs4oA^n6&iy70mDgQ&0k6c9g8A4A@ER%Agr=l>EfmkFT9RM72(Tn)%IZwFI$"
    b"wYMy*yGnkd|B-tSm$mXx5GFxwR1~L{Em?=|Zv2c$MXPzgcz>(a|NpDA71oJaRsZ#Jx*kcw2DUQ5Qdpg1p*xf;^W5PK>HR#$c`nj0"
    b"_7i@mzWSMqW%ooM!WqA2C)?>>Ma}7U&1i5W2FUOV1LPQXq(-tBKC!MR88t`AwH;jNP%WnMNM|s!k5${B8oUjMJ-%?8b`GM1upZ~Q"
    b"4rpl8(a8_?Lem<?OPz@dKG?ThcG@2;vM2|JpjC=De~AfBb&<u}yTpOO;yF7|Vi7@73KoxH>r~V(HIiaId7tb0NT#o^gcij*lpFMC"
    b"*`mNdI&~e$QQ|{J9H1&Cybo}S4p~z9W&lok_^e9ZMi096(3j=0I|Df91D%l@?{*iW4#+Vs+K~^ws&0&&z~?1RgH24;7PmO<pM!a9"
    b"+(i-Fk<I!Iwo|O(m!n*(ms+BxE8NB0o$dCAt65C)B`N7DEYY~bVD0fhM&)j<MuEas^wtm4FaIY2539RcPef_-Mb5Q=Z;P~{!)XK-"
    b"S;<9BP0?RCI?A@I*HEwF@81pvN_A2}X}^SCTommS&L<)Z>@j%MomB{^7!?ktt}G$LXX^vxKlMYkG``iBLtF=gFsmq>;AU4asW<^~"
    b"F`lgD)~&6@ueZWL$Z31ST)1u?&RCh$sjn%<4d=4nP}_yjol74KeT+iR?3zj%{Ew(Opz(vUW+PzEEwklfG(s=s+oGEnEB<)Q-XGj="
    b"BK`VWN>3x=FvHBBL{!j%+AJ;Ys+lo20&y%&NpRFFTXpFZh1k_eOO?eiZuT@j?oo@u(!0^;PxTVRVa>&hDahY7B>JtCx7qOS!+F~y"
    b"1<Nbt4DygBI4%QGHhF%?S7nvK7qQj84ZBo>{a^amU6gy7`A&jE&Yd4hv=mRJr(}7#O&zl-ebC%6fIZ69Ab>szZ-wjgrvc$Tegluw"
    b"RyPUPwHrR%LmVVc?s#gPX_*qos?oq3IipKW8FK$?_c)}Bp}~%KE#|t|YOZ(Z2RKwaPoPVHanE3=^SRw|^RH<Kv#AkNw_-HGfS-}m"
    b"rl7TEI7LY5F>eqDPBy-Z*Ej?=tR^5cjJ(+&(r#QnY&g8z1>A%Yki0WBjQ!q#o{`v<Z=iM$>CLAF3K<)E8G`-<`>G@%Pm#0;U|NTC"
    b"#j2pmRK&5G2zy7ZHqntC5PTs(_NM=~ArT7Y1qYcyPraHUX&zYA*>AL*`z)hm;D@si2xSO*cy>)6Z#wN50f#I%YmHM@aiUk0k=kXZ"
    b"KQ`}><p-jdTp{0T8S6gO(ab?X1?dLPf8Ee2ajJ?hy!iaRqR;~l58*u;{9RIaX}b&VJktHtM~s;M(v<<0sE#$x`fUVA!qB=%nyl9f"
    b"@dnFWaDTeETyvkVwfkyjHqAkmVW`X%K4O9t?t{Y{7cSyg+fcw$?a|`bhb6QrClL-?a(wfV&HGNvQpt3_ubVAd$}j9NU;f#LvEHVF"
    b"PWjs~H1PZV*C@EQaxqLwT}xvX!t(XrX3k*TYmUBu&sjRfpW7kb0gxh#XUC*Io9knNoB;K|TEKfWmm_+WcZXEkl5YUk_FRz~yIEC;"
    b"^9Ou)9FGf2F*Ngh#+(xW1w15|@{~AC9tQmZ1!F=gHkBL0-T&|EUXFTbP>(rh0hezT3qC<lAqwrzYoi_<@V#Qm>sw*ILir!H2}IN6"
    b"sFx@uiqQdR;XifqO|G_13U_4Pl`@8Kz<}qF7C`fP*yB-=ffSrLbE8X&$U#C)G5W;QF0$$aQm*FeHdocx<o0WY&47^)Sn|R3!1;H0"
    b"WAWHexXXh#=<fGfKkR2*cIef_)doA4C4ZJS6t^$u8Lh~na&J0cJoEgdLZeEJ0HhBmvLb~=J~_<$Vq=?q3Z)!@2(TvFM*Q5ta!a7S"
    b"f%Ecu;`%GRwb%(D*TR0!FvmmsXQ)<AY78#^`TG~3$?H#<m)*YAOo$8P$>M+wUg3dgD9_2Wq9-p~e42iWFa78`!t{0~v*_^#NO1E<"
    b"4TAEV72P>+uRB+3f019!aC_%-%*;I5I^Ku!3P6ol+p)IrWXvY<sEv=5J!!la4*j!<*(R`-gtNq-4xQ4C!ZPtr=Yqp;9Qw|PhL?B2"
    b"4njA7QmEq(-0H|reDcl{XPsB*bL+beIjr<0`>p8Ej(C+7h%*e!YF?4t+&AP}!W@yPxx<RGEBM5v3$nLp1QIH{bJ>bnjlc{{C{Vgk"
    b"7fwz!P&qEl=_*%Gqi%w#Yr+^{<^?vYHBv?h`2tRthkRtu@#p8qEH=k+eVY4)kMJyjZ32FaX4m@N)L{aA)vFqf!u-5c4E@TRSPrz9"
    b"WG+n1&F?Z8^U^mEA{eJ)l-!S-J~E!4P94Q~b!=yGapZ83wY1P+$PC?u3Y<*Ii-uC6e0I>@W~==f*yxGrs#%Et`LMP^*bOsK=Rab<"
    b"LA?J{wVegXF0YH4tCTDqp#iO}N1auTF@;|y$Db$TARf<92=v@%AUK}Nen>B^S?PT&*=xT_>1^T_tpFPQY%F~@9&h53g$8irY441T"
    b"#O`5lt$7WQl}7}~$J)IO%{t-s$-`!n5X=em;<h&TDUcgplL|n#+f-a<yJihJs>2$b3RE|2YeA!~gNhoL(<|r9J0*tJEmp%vW9XNp"
    b">Yxl*;Rum=nG_houBLV1fVI4rc0-VGS&NG^=2%~6YsDQRZ=9F)niI#NJS@vos2n9%;W<}po6nT9%<yo-U*psIw>s>xRU-Gw%X;6_"
    b"Fou`z{d{o$e1xA=_rm1G-~XRCgSLjWW+Gq8Z&nWR&{tHKukg053FVT|Gt0>qN_j_CO9vlsyVBfmwf%vWYoFoF=Uywq2Xd(MtXMaL"
    b"LD`G%rW+3U&ljvsTSGbA4P{9t=08=)zc$yykxJ%WPNywDIV>isd+nXK^<$CX(AsDtjSmRfFrZ=dJD?lh_-j&1<uM$`efc{!NXm#Q"
    b"#p-Y3*QkCdB;kXpk;j)^gH9?&nN#=k1>Q3$)vusE0n`<mf;?oZ7~0d9rqhZN{f(VqOlwnlfn6C8IK~JmRN>R>E_EvUh~GU<o}<bR"
    b"wWS<c9|N4nKsR;&)%0Y2RSw=?4rh5d*&wLIi{naB*F)-z448Z8!j!L@)LG2k2Xb~0!g9=#aa%b|eELz*ButFeQ<JAeMmi0OtZejE"
    b"S-9{fsej{K0<j?ihC&hTplg7f&GMl_SLy-js$2{2TyJLOMuC%8%8?wCg*-7r2*B>0%8}bYg8RizFcva#`|16vbXKHfoWdN@4fi`}"
    b"IEq>a<N2iz%mF!Vm^~({jHjt1eoX6^AE2CT?V3};!4Dt>v4u7<h!BIrcQt*KtynscWl(?bFo~kY3Y+H;S$z?Kl!Unss5UtrU_aPZ"
    b"9}A0$KM6eQ!8mRo&b!S(;}{+c44wSGetU4kCR$_%8nZ@t)m|sW_vD%ni`aTfHbRO}LuvrVRYNIPIk#w?K&Zl*3IO9Yga5?17~kQ^"
    b"d%);P_rAbD&4VFBy_Wnw<eRi?ZY$;<?^57KBxiM#%Pvwd3#U1oM|)eFuFxXZUVi(>_R5cI6SEXFF(P$g@<Y^{!Jmd-aq;s}ev^`Q"
    b"J*<WA7rlW!ncAl5>%VtAamxQ^^vq;1a5ArB@QcP(Oe%sRxQGWOY=#kjTC?`|65`UKrrUECK~~hz@jNUxtbV6#X_eMtuB3mp-$_8{"
    b"fl9i{0Dj=G<^|hGHc^NDS~>`^2A!M-1}-xP7rON4Ng;1tNk>DlL*lJqfixQ>;cJmwFz{_&$<ywi$HBu861FP1?PsE)2RKO2wSzT="
    b"ZpJ-)?jvuo7zs@w&q(M2VK_2bvO9hb`tka&ujUmQnEu*r=`JzjoMl`8zaRP9Agt5@TWPL%dU@jo&h)FAripkQDKJXv31Jm_L0nnx"
    b"+D<|zACwDF3T5%`XmPh2LFz^(Ww(CotSVUcCHo}T2A_@E>b(6M8u?*Nc1vI;fpc^)6z_y3u2nYp!GpWCTO=4CuKVvO@V}Eb&~e08"
    b"y7m%W>b(T=3l{hsJ9qFe^IzG%6R$d3#GqRROhtY(pq+xM=rw9NU1q>o$v-<awi=m9x`eZe_g966@MC8Wprpeqe;7WvFL|X`fnDHf"
    b"LAZ5XlCNxdaS``9$&c^|YFVjM1j}Wc((9=j#8T9rB)8gpM%tYRx89q6@aNNC>D)M$L32W1V)FMEJ(ywA3!N{Ji!;@B&bhWZm4W?T"
    b"Ko86yH#5ABB$l5|6+B!BbBcGPu*QAq18v{gET7ALOz|jQA+V4Nq9%9D-uIAU3dU)40H};FAPE0wfd0W~8uj)wcd=THQ0Nj*{3wjq"
    b"46<`UsA3TSVqL8%5$<?EI9<(#bttRNm0|9$LQ{2}5ojOCW<yDXXrf*Bay2mKVhFW2`?hb(fBp1;28==+{fa&$#k6a-f>^9pkf(7D"
    b"WfahPwa#s+?@pj@+co_Y?GuAk6F;Z)9aZrIX<@?=Ex3uk=|Rlb5V;p~F1|F1$tv<zvgA4~;<?NadA5wl{A*})DSO;dpKM9RFjY>|"
    b"D&Ox3D`2M$iImfL?gQMOv;R{<eOuM7ICMp}@_rmKuE;w3Hd-op(g&kaH^xs3k>}7PW4YUhh>wQM<lnl13Hf@8(yfbps|uyc$W3JT"
    b"!;*;J23WjvZI^1g4FbvfB7{sSpTp5GH<!YVM`t5W(js|q&yvBS&x}jf5~T>OZeK;P%R$EF`Kh7iuAi9o2ae)`jRowE*F5KW`y!(B"
    b"a(B|YVaI-%V9%H>mCkA+p&&`Fy|}Y!O~1KjnPo^bqA%RQ_xV7x$>{#&8PEbK-vG#@FooRO#h^Cek52$*&<@qJ{&0om@s+L4%lZ{V"
    b"imVdm>B8_aQ?xynnWSVd8L&$AaePJ~kGNc^5|cU^H6>Xi>j&MepzN1$&rg<zG|7#&=8IY}2vkOeFJ85a$YGKw%nDbEn$Ow$)CY;u"
    b"bC3wFNK-uq74wugeG$Yh0M`hBP4Q^GL8s#z@9IV`NRU$5<3iwLTh|`w??s{cdHK$%FPm=YYDtrT-UK*U+eyW))_px-f}IKppnrRA"
    b"<Lg1qckeE~30&CwJHwCN*XbpINHi%ZmH&lJ6%4-ffv&2_?Q5bEj^(&ObVI7fJpP2tM|78&zJoaS*#Zq02ie`A7y}<auT{zb_`|)V"
    b"oNonHbVwmzW7%64jphhYlpjZhK@O6CGPGZ{ThCzmaX)C6L3DfDkQockIWBxtV6$JcpkAD;D`=>?n4VVY^Sg}9di0|kHy5qiQX$0y"
    b"2ca*n!0?ZYGmeCU!e9?Zr_*O^Z`)RA={}evIdr1L+S?Ah<Zj*6o5Amft9uN0naeuKX0dmNlwU^HJ6;!-)#g7i3Sf=?`>@$`moK0L"
    b"a;Xi#m7ezU?=|*(#MCE)4e4?-XUg!&OxPMPIgUY!dfS<LYeQ7u;zG_ZM(1)bTDDTn##c6-3FczIh1-F%>JoZC3=(zmE{K`UM<lH5"
    b"mM}*pF(er^<FP>_THC6rO!{^uSjLaIEO0@$38`$mG`rgcwka>xcw?*2|K(j3sq1Nn^3f$_@y9t6^QQcB=13_T8e>Y<muwwO<+omM"
    b"D>K0d7Rpw&mYmFP4H*|&(}@=9Tc0<~!hdexU>X&~bhyD+S9dE|WEy#65U-COr~g>dKPy=<I~B{y>WW2F2H;UaiJVR~w3ZR);<|@w"
    b"vVG*~O=sgKz??BH16f=z`>-%iST2G9*1!3b5skqLUuMn9W*JxfcS#AGJ*z%p&daE_=}o~5!|9^LWLb*dWdO|_in-FpLKfa<s!y6L"
    b"-iWK?|4}LJYl^g&8D?KVB(=hpvucN-1B>__CJqpv*unwS7plh>xMfv(>7gjbH^Nm3)pjB-#is&=xc(_|vE$2-hb=M&`Uw+S<*!5U"
    b"Y~)U$f$I<jt$|Y5ayT(3w>i&g&soUaf$-Z{8IxCQy8yl%Se`;Hs40n|V?sW>j+o&PnrWldmQ?&_J_`O49LsxQ;M|d7pNoDi968aI"
    b"Q{)CX>!ldifGr~wVe(5-?$f#rc3|&-n`<(jZQwxyf?tJ(7tFmMl2oykdl<DbJhP{B`1hF0i5~p`4-V%KSBGu)l4kBm=m-2NAc3EI"
    b"=HhBxcqd)Y|012n$F5n3Iz)ihm`<oq#Q!htm+e?mG*~8t>2(1+PM9G2>QG-jMo(Rl0M9^n;S+~a9I^?HdprUCaiGQ-sL2o~Ycw=k"
    b"tMfNDw$N2uxv*2+5_dM@P`Ep?ZB<-_Ba(eb&Lyh@y9v8ElICkAOMX;gn@j2d-Z20wVsN42vGPt428!Ry7Yu=M6`Z;yv3PEEBYe~O"
    b"0iuiPo*K(I_b^jR-076@b<X28%2WDX4yzUdHkq0^#^&S0Sx?KHg9VrVZ|S88EmWHg8uUNrxmECPp<+huoPaNvwN?>RFR-kNw(Fgd"
    b"idAKIx%EaB%+L?O{%8P=yVPIT92G4I%xgW|u}6yN#qT*NI#^*Q$9PboYCRyuMhSjNYg6{eO+k7z@e>yX;JJeFsS>@wDjtCL?obBr"
    b"LIS>*3}L78HtW?NuB}m3V*SyNEdHf@D5itLA!UF&Fw3)mM#F65TY6T0Kr!X!iFavZt@O^g2%`k|DjWBhgAe#TD$~@H+OlrHMlE^P"
    b"PQvN%7U$Jq|J?TE8G(V(P;rOALy8yOYq8r(326chj}2~)5r=Jb2@CN@`p2C`)vg7vR$bQQt<lw(zMG5D(hpeGLA47dxygLyX)Q8m"
    b"*JJfMRGrXC=8_^ut8JtgP#g;`_8}QGK>ywD&OREvItVN9ap0Jt#5|$s5`aCI2p;x|U8iHf_%dpP`5Fm9#1BA>npSD*Msunm%|-F1"
    b"Lx9~ZstpqS|Jy_g;v0xnB|HU0v9)Ueb5c@WO9Tx6ftnoeV+Z-Hl6=x+Wdg;g&BYve3b4Xxf3H*ZaISt3+jY{8A9BVp*=&dHSb-~&"
    b"A+ZdK>AeSsTSL=UM^0V$X?mEOSZVY%3-;k^x8x(+K%AAIa4oVRv*kuOVY=j{V}2PDG6rqMJQWGps-pa<HTXP_O7fek+`Kg9tK6=H"
    b"+F?uy8SLta<eg8mxVE^Z6mQ@8rC$-7>f_q0oLxH^dYmriFRc~#=|VrRZ6e`V_RBxfKA27o*p{2-g)2%o{?qO)UD2-duzax<5yKlp"
    b"V5+XKdAdNk(|V;)HosNKVH>o97JsmDV22l+cI2K(=S6U4l^0xa3kpomk3de<(G4YX_;1suNzp9X{}QsBu{-Po`MBDWK|^aD=h+#M"
    b"vfo1mUn!h3eR^?W+~o+eW7n+mYkFc<N5z6CA+qq7yzfP~{_ybVNF2C{CW%ZKjPSi7X9h(qyjUBRtkg9urY<94%7kr>_{v`OAx7)z"
    b">Q$Xr8i=-Q_r$oyHdF!zCaFZkV4}h2TE@rY`^Kw3pz$dyhq9;!vLrfh+Rf3WtW(4m0Ari<j^ArK+Z%9mZ70QKURFVnckT`dtP_OT"
    b"{CH=G6O|XFCce-77tEl$Lm<u&=tiglQa^b*fS!ch;nOViu6_pzw^CL}Ja?ccT6zg%CgA()Qa&%Kj?RlLz`zGe$DgGG<H92-(F$R1"
    b"t(xQx+R(WNY5-)me=(!uoPuZu87Ul$^E)sH<)BAB$wPCC6e3zI4f)-Q!W@gT8$i!`>)j@omPnf#6keP`u1Ju+6mK`lMJ=oIF6<;C"
    b"Q6Y0db05(KE1PnF%jvR9P2^hZu~SiWg~~vs{2t$F6RMyC0)ZGRle7M-48_?W@>q<jW6yzt6MeG)0WA$!3K63q>yK~TY=F4dHnw~R"
    b"{`}%<G8CHJGGvrZhH&LZiSZ_p2dnpWw5zu^TmjbyF$<d=$jAO|&ftAA2uliC&c_+5Lp;7ZHHKxY)3fBvyAZ)o^}-O2tu+eB3@0MA"
    b"RfC2Sz){n=QsKz>BbYj<Q*m^+G(7EbWumZ!*jy_X^qRiP`G16NxOY$yeA7RDSbs&Zsq|^17t?i@(<X;l_)P)tu@Z$$@*kwmLC+;Q"
    b"(R9KSie(fI14aSos)ij25wHN+iahR6*Cf;wAZJoCE!|m^X}89&5HKSY<G9af9o(^5KXN<@C(F<o<r3si;T@;pICqiHFIKXEG|s4>"
    b"FjDIxIfC@z>V0p4AGV)&fKmxFWO#iKd5%+0E3Bv+Wo~-4oAlBpJW&cQuv|vhmsNC@pLw!yy9)WT*p*oRrgSV@E)!hV&pCkwu3!1Y"
    b"Pc{(>xzrv42zo6L-8!Ceea$7HSMjABOhq^GsWs~HZ-RVcX)aGp3A*O@u1VmWM!P(qJgo&BhNNn6Fx-5=&sg7ZWoLcBjY1^=FmWMk"
    b"$x4T5d`CPtss`&$2pzc_<!Bc*p`-b)<Q7edQ`nt-0fa{=o+BmG@69$c^&E+azR}BGs15bZi}U7pyvPT}B!=wO##o4CUmTc0jS^3="
    b"4Lx(g0Tz><)Q`*0pkZ42)PJTx7~b%P!!_e9P^ft?{We)RB>XNyw5WMOm_-s;f%&J!)WK*zV^sir6C_Y&H~Oe6faQS2b|(L2J<Xg<"
    b"D~u|cb=&d~jT&twQSJc%MpEYVp_^_%!IBFw?cgP=#=)QGdK(3#O=_N|4hayb?e7Vg0%|(*h{1Q0bawrC@1x)^^H&+IS<5(0-Qh`{"
    b"8*4rESKx$#TzKFCi4*vjG70It9o!vv%{o#_+Dtnoa4UKzcK-N@jq{GyESQ`onRjZ0(0#2H{I+dZK^q$BsqU;%Uyqd7PkY`jIg2NG"
    b"x`{hmk~By2>9`;l=tG!UFhD<lYbXe$0`qRpj<@)3pI|Oajp>cf4Znknr?O)4!O3D{2Dj-&JS7E)O59L`mvet;N`@5o32BkyUamG>"
    b"?dFU*r)S@j)Ka<9mH9-%*N$kIo&=}Gi8yn^H(2v}tZ_RF(;{UrI?dh!)o|2t6&qUJVP;gnpg8*ltcvkkfHe031{gwJGjMHdW{qYV"
    b"#XZ;vL_&~TXz8{Ts%fS8O%6ONiM*vLw+%47c+%8PILR1q)^DUuVaP&DYprktKVP0C!znv-vg0+i1X`AzwiU>Uo$=7jYq?$m3G<L0"
    b"&u}b@*LX#0bukKr1|`q%csWT)SZ%ZORz~yv=JVX4`Tc8Z2gDkw2Bk|xnopp8@uG1HHJtr*B@w|M0-AETtG65Utnsl(v{RuxJC{*T"
    b"yGkaX3u~55kA{m-;{1JLn?eg(=x`Z8vG1BIB}+eYktXsoGHQHUGtMJ^>gBy5*GUZnWL?-ws$j_Dnmt+I?--nr75hnLE!M?3fZuYV"
    b"o#CM@8T(%ekYzq}gfSX3l^X4h4fe)F@-S~Fv$1sUX(V=l71G%qcV=P+($YklvWRl(in?KPf_tA^q;fXBT12m@X6&RzzvX>s%q6PT"
    b"s75WsPR#KeXn5n~?r`PSd$=f4vGVtZzsre0EP%rmKpzw;y_nWBu02p+nmAnuHBX)!7_We6Fq^>5sJWUI@<SsrvPC@<1Lxp$qN)ZF"
    b">9^<a6K^fRMmIH;+jxVB6KUJmyvuOwUt>S8A>D;vfM*$#i-*>mFoY7mjty3cdkG}ajiM;?5-kchU{9gL9>;N0B+!qn7nH#OFyt;@"
    b"s<)(lbt&xTVbtx#r%Yl>7WdHlAo8{<jrVgi!ED9@^hDfBO6)AVgWWcA<%7H;seiLo46v?^)!fW-X5S}j#5i57$DQs9s%Yakysw_s"
    b"&m?ye)**Jn7=?V~#QtE{2!lDFS2<d7t-I&XYUAZ3fZI;P9_*iY0Gbzr>kAAUM)+sAJr60`8V)k%?vwhKQ}*b+$kaV{X#dy%&U<XR"
    b"jPOm9sKEhA@>ElfpkxQ$bSMqRghb?5j9x|uhHNcv+;|bED?c^kPG+pImIfgRkxpBR;P@r{iDq29RBvt6^j&)VI&3?CM<*Jd$xGS9"
    b"rlBS1n#>Jv#%Qlef^UgAw+YM=YI3vtN;+j9tIv)x0lYQ;uMkdu8E))xxz-ajX~-)*W8!Ff37f`2Rn7VN@sX@uH4){(7v(@)s&QTJ"
    b"Wm|KygMe@;H`LOd(7AsV1$%<YwERo_mPjw*u!w|Si@XJjv(NG7uczIQMERJlkVO;$M(F2H;Vp+onS|jrOyJY!)2K1#N6@7o7SJN%"
    b"=eD)!s{1irBv|0CN4!~-8vc1VLr+VR^`O;oQo{r|f040DYsjl{qB5sc?71PVPj)LBI6D%Am?st;C9yl5when8fYj6sZ+%n!>loo!"
    b"7{YjduTw!(?0cdmCR2yFmIoss4d*tfPmcRnDduYf5$x&ON+GgdW7}zz;c^g=!fSyRzL>WgWwX!vZXi)j7TszqI>s^G{oOjn<nU#0"
    b"cPrIgNQA!jN?`E<;=mL{M&ju(v#+OHAIEs*BxRZ`Cg5m&_&Ek>j!u0#$zaxdS<9i%(pwq*m#?Inh5e^_{hJ@}7cn^C;gyZTWA}kl"
    b"Ya@gLo=9%m+BZ}(s9Thua3GOwQ3^Dn%WI0a#v>KfKp;Q6{MD|j^Yh|ucJdq75lg0hy#P2KxPLZP4_QF9$lA+dUp;`4Lss#Uwo^iY"
    b"3xz7neZYO?eW)JLJIFZT7*<7>>$Mk$-Ey$=Mjqvh){Ocqd;x-iZo?#k$J?9Z(y*%~5Y(M$nEX7v#FJH=aOzO-ZHPeMW63NLZI4?2"
    b"0^kM7%3S9PY1&`li~`6W$$H-DVYma|$|sfb#yp&N?(KqQbE4X{-@c&9@?ny>L*N6E1*b2ej_=0#dmMT$wlw{Mx;pQGua8)HJo^GZ"
    b"c8%kpK82jRDzGam=G3?gnt0HrMb{pFLr^wJqcS}wO$r2&uyR**sx$C>?5RXN(iS4_*&%W0W_J|<?Gyg$p1gKknSfy4@6(YeI}rX~"
    b"RWjMv#%9b2=5<^pw!5$Ay%tm65c(9%SQ@H=q|3zH$d#?#I2Jp+j<w?uOL)5l<6sXYS!n8~b(JKt_9TX7NMFCUSIbkQUj6|({T!C@"
    b"KpjV|*uWcz`V|`b-2{}`S&%w<HWNB_T}5ndb(K}oMK*BgJUnd@uFG4&Rp3>XVc`+EmEVht=v;~{528@+IAVs8r^sps8*+E29EnVb"
    b"=!9$uA-sr%t|=R%E7)U}Yo4BPV8n|E<k(cOZh(Un<I+SXkOSkv&5)627I8rC*MM`L$(eX@zIlJN=0d9L;6^=!jVSMAQYc`WC{hua"
    b"8IkxXG9P!5@S|iaRE_H(2LP$j=5^{B27{b|+-O0!S`>*uJlwuN{o31kO8>8QqzOwnUvC)tjLXnmSnm%2KE<cvw-b=+EQI`@vD){8"
    b"j*u2K(yn00L<jYk{KBMG4%}txk;nKz>?T1%x7pxduW^6kwnD{}*Xn`GXT(^!M=Fqew#R;eV3s?Sw)BllmQCT583v(Y5(Z025`yF&"
    b"@ZXKQ4CcvE%Z}<+z!;acqzEb-gakF;>eMckE(7cLNXH^A0j4C`NbUQw?gk5HYzPb8mZ<u82jfLPoERzmw3#c^#DKnTg^Y*3%`X_i"
    b"xreO_y0T+NVD|qC>+|f}k4%z7sT{(yge+71%kxy|%CXx%%ZLSrW&pi>WbGvhXJlGIQtsCShM8y%I5&DRYHf02MbxTU(xxR6W{Xt7"
    b"iYFAn(c?kt+&J~tUAmhS|8#gTAngRieA8N3o|*I)hkJ^o<U1c6@l5n}tlrn$nB(}CpF;3Q;>C1$jVhWL&WrLQfk!}ZPx|*q-p_~R"
    b"hfMLx3Sw-gy&E^wUQt`!o59;^^g?lyEtq^OXOuw0IT-NVJv(NmE2dkbJp|H@SPbSrfp&BrK-js;*2Eaj<2ODH`qWw%XA8alCO|In"
    b"i}(3~(zI_L9rb7Tg3Gb%AiP31{Y>HT!-pjN(S}UjV&j)WK#{T64E@CWvhf8e84^o)fw9YI#3n76Ox|`_IU}i~@9<XS)m}f)5<4`p"
    b"ubah&05GlvZSsMgxH}8ZU(62DjH$9^*wmVBSSf5qnXE><3e``|xS+T|G=cmnTAw(2gk7jSbd7PPA*oHAYSLmJmN0w4dWp4*LM&ZA"
    b"n2+~f1O-?sp~NQwPsH2X3DpTdqmRDzd7sy377$QP?gLJRgKNWOGgcB4+)uv7N6czIawDWJ<`Y~PhZOw$vpFOTUY<D&i1x89deosD"
    b"xSK2)is1{VXzo3^Y7ti50te4xpI_RYw$50^GJ0yR?D8ps6cXw`SdtQA;%({+9|cbRy2@I3yK1MuA=<ZoS-FN@<`sldsBXIK#uZ8R"
    b"Ub<$fhIN2Po(Dk`jYy97;uG$gt++RMn851|WwdM7dlie86Z5(Wn;l$3L$O*P7&3GIgwgvVQ2|SX#v5VM>=hMr)dWxozAQ?9WYT`E"
    b"F`BXFd{sU<-&YKz<%{lBeNENi4~OMF_TWW2)={CvKb`pcGD!+1WFUL8sUKJ;X4u!@ZvBz7tyL%3&ce?NaKW*+Z|E-yqvBIsTj5tT"
    b"okTCqLnP`25&Q4*x13ta!78Y*QJf@lKQfWN%jlCkfe;B!U|w&4Xhd9vAJJ`}5?76)2x-=teAcEuAQ~G(Lb`VTGz`W?8pL!amLTi&"
    b"e$r0?Xa#sJm2_+2W94p{zfyCd0iCoK?(xnG;(n}_R{Dpp905uvfvUt0pQf&ZYu_f&{DaS3H~>9ttn`?cn*7QQ`-b_<VzZV9jSFDD"
    b"B$1;64j{c?=(Jr6@J3AL({b7WEqV=^jZgtV+x0MgSB0QeG}RFwd4=8nh=wLo@x<s}3(ZzZv4(xk>O6-<y!p}(lviy)mX}i{ll?RX"
    b"C@1dXRq&z46Jy+lb#-hAf1UuOhZB>GX85iO=L28V60cMtceD)(6!=-8scz#$kD<@7bYtYfcODi1V#03=HEZkLaX8_p3bMmZ%2CR&"
    b"ddEuNq>b2^6}{Rdb|-HJqc*YgAwX_K9SC~tGVqWzGT(S&ZmLc9l?z>Nmt8P4WTrG_>eS1fOf871w*#6e4mtQ}qT8Pw5}hj=-T_L9"
    b"s3a>HVBm)Y6+u<8_6KQ~!-PC!3tFF*g(s*Wl)od4{4K-0XfpyKY_UYK)bkc>>c{$4$sCFLlT3i3>%$bShef2qZ=IVU$ts24(GEfO"
    b"hQS1Hf5tl)jPd=h*SR0>-CT$iO$a0_rOblA|HfY?bh$Ayxz?kFjAft%D9IodyeRE8-9A5OGo@fw#UyPgwqX@BUrg)$YzCqD?oCml"
    b"9;MgOqKCj!rTwvnk0+L+s|&{>n1tg`P@)o6p;6vR{zUA^&^m2Ch5u@Q?vtj!KUzf)JCC&~Ew~oYN~0npthYz<Pd&6H$hB>uxHy@T"
    b"R56W~0-IljSqzX+rob&D3;9_$2gT_eyFoU}t|e@ZI)AO7#@C7puCg}CqompG$2@hD4HP_{rwusyCsr$R<||?EVy8|*lj*x#kjhJ&"
    b")_`f}Q<exLR9zSYE6PuB)@{gqegtw!ZS;Ux1y`=HK)q*>4F9?wtN3zAda%$*jV>G^yxy@hG_WDmC)I`nSR2<ydypm*_n4PxS|MF{"
    b"Swi@j978$YmMHEOJumFp)&gI@Ye40h$CU=qtZW%rzT_Z2<O=zqL`G0KY}nzEjRA9vq8af)*?{_bwK1OTLj<+J3q`Pg6k+t@3*u%I"
    b">+lhcO_4C~2^F&rKsD(7MoPIf)02@w4-V+VGF0`}rcTU~d`9Z_Hew{JH0(Y=UAn2vE`%l>HXAy$-hjv%e~d2dLjQNuQuEHmQy{*="
    b"=Y0H%@|`o@dLLVB^nWG2babcMC9>Y(Mgp~E56sfVe?McM7NpOlpRY7c=&uXuzLR}Y{~##baTdJU@xK<gn+efb{OkV_mO-|w&!@9Z"
    b"kA~S<Pt7WYdJiY+)<mYhvhvF*@n>YIRs*VQx1^?_HdCX{kG22J5<6pybzR6&^`V>U2;ZoAPJ-QKXT9I^RcSvTjM3Q}f=`gMEcrj~"
    b"YJ$(W8W_en8P-wm<<;x%S}GIl%o(=|!E`wEhzH6qhPu*YASj-^iYt3u>?Lx#_<Lf_>Do<(YfR98Erh4Jl{@$fN~)(esw6CSmm}*P"
    b"Wb_AEF%%y2<UVO++ha=_93T$x_<+r8*mNPnCJB036s=v^YS$0{ix=#s8VC$|vQ_Up$DhjmJJZ&YjUuxA8}?^JT$j?4-xb2M#>Aq{"
    b"jYcH=reX|z2ZOlj@aw+8(w!V32MUzJwh8U8!RJek9h!?5fhw(&Rz4@)D~9Ovz18hl#qx7UF&=hNmW?Q3n=^@0sci49Uo~-(wgpU>"
    b"U<$E&)9sgb%GX})7G_{0toE5K$sPSW(`~tA(z9=TJjC$LpPt8GlD;ULsd+exHh-i7|9e$lPX_04lPkF3^lH0FH;Q4!rCpDtmGFl0"
    b"Cw*vA3>K|}=8(>SS(;U=8Ays91Asu-Xpg@2mGU+DywDu6ZaZ3-sZP(P5vV=@Up~W;A#fUU9t+F{>Sgw(vxajK1*XDDufO4$b8rh)"
    b"QeT&XGSKFJcS+uR|I|fPAL#DPj^W3&F$PU=*>pwrfUUK7NLZ-MtOcqgg~LD<@cA=KF0?`)U0SID<^H-w=D=(Xr&<>EOP%~oslXV_"
    b"Co$j1i@(Gb_#alS1-PES=nAZV2=I`nq1PT_PL}_JdJq;*;eS~lO#RBug-{PxyG6xd5H>N;Qqvt=swsh$t>U`bd~7Kd<Ajr%iwdlD"
    b"I?bQJSdGR*^-HMSlp@FD{4w@jqRJQ3*wAh&kGH|a*&z7!K(dzzNZj)!y1y`_$zYKvjo@FJ)17pO3wCP>qe5;=VGVJRiWts24X0Ua"
    b"vd18lE|QRy;*Ql)-YmYa_D^@L_=ac$;t|wb9vbS*oHly!#bcTtKlyhTl4Q2!@3<bYPhWs|x8ow3-{xzp`%v2d{ih&Gi`4<NoSC?W"
    b"$J_-BPbx+Vw;leM(ugDjTb-a`u=8}S@M!4BQyH<G-s5R}J!cxpX8Kdf;1VvJ5l-r+7LaC)WyBm+#rQ^^94S|=2Kh1K|IH&!|A$WU"
    b"H$u!rGfMwofTrg>_*ZqKXib+;WdaY>MPbSq?o6$b{odwUcqq&&XEtw0?)m4hbfLwiNFuIj@@7=jdbYy>tm1L>ZUqRUisC}e+4fhp"
    b"=B!b=-l*w2BwHk#wDO@*PNMRsP6OGb>cMj4PS%(Y?mk-Zr2$veW}jvd=#W{}uy@xXs<9_6x)#d3>|$8O()&adK@wNi{VGD;*9rW5"
    b"sqLpWahvQU1<lJ)6Fr@j?S%hy;yDEH(3}MjD(R>cVlI*{pnV?ibdxGf;?%gkw)s#P^FN*=ceQJqQCt1$!Wq~JnB(?@(v&s&eSOWV"
    b"(7sbon)6Mh)d>mbd5Le&{QQ2q>8nX^goTPfx=p&OIME`g;+m^F8@+P)2oWKAe!TlY{Y$128>!aXy&!m6=|186NsJj<-g)D`tE4`)"
    b";5!RHO4YY=C;K=<<a;qx)eb2Y^O1V<ZBT#YmCS_XAtl!>hhv}*4~mk(I?94A?B>hR4;S}ox9o6^6CjLjK32f!3j@8hI!D2IImc)="
    b"Fu*U6{u`E*yJ=?p+z<O{wM<yA99D`j-i#v`)b}H`Ja0eTK#)xgOzx|6CFmuapt-65rT6Epi5}48=l2W6Yf@W#NOVlRD((mYv6Kim"
    b"$pft)ZHTOxPoaBfEc!7co5@52QoADHD)B9nuC9UKz#T3vYZp40M;|kQ)x6&NqOiNmsU@5jbm}2zmjb8$Lb3YEX!Dp?z-}>!=AjxN"
    b"E%D(0eNLSC$+?U*nCYCy_D8rb`}tNjOFBQ}1}G2NeJvdLBh9pWFeUQ&9-r8U2ei!#;Y*SYiu#7N1rgtiZ{TaKmPV}&yC@!th0hDv"
    b"5;dGgcAiH%Pimw=gMkS6!VhR&hqEqk&b3TB;3->Jeg6J;Id{_rKtlefUgoWkQx<r#fts@y>igJHj#3>Wi1tR`)!%HS|HIi1h=2(H"
    b"k#q!?5mq>WG2+`05o9f@7&GaLItjOZ(pAXwg)`mWNAv9BpvVh;lR8q2xBnYE`%Wn`bIbK6cEhJ5p<t1~@S`9Yxzb~T`Qt#HSr}Z`"
    b"U>C>%P70EYS7+Plx@L=-^*LIwn&+`|@t*HNN{;2M2xaQt5PusEioXTKP}uSt*=ugXT!>YP4reYy2il+V<N`wEmBFsZAc!KYsAsy_"
    b"Sph-&zN{QyCw+l{0YH^%pBRkFn}TQ5bb>?dij<Y3$|L65!tHU+zJ8z*HC$^RU>k_aQCJ@;N6GCAuWq1qZQ>Bv6y$+&9{uNFa8=DI"
    b"*RhduEP_&_ZG-Nq;kxV7TG>pVJC3U&zJGf73I|94Fn+o%1!q%Xe;{A!h}l+2;O+8vtJN~fw0lj|%at;I1K~~N<=lU>YP$yA$<z2l"
    b"+p+b-meX5%J_fyU;h%#d?|w!u`lxLo6rzf*V+Pr_h97t0xiY7mcqaq15HKJ1Zv9fw%1)fes<gqB!pk6%vHO(D=mmU6tZCdm^QQxa"
    b"B@BP3x=8W{wuGy%BNApa$PRnYV&`q0Eh!|<aY1sv7uopAEcY&~uEJ0s`{KAc!S|*j{ykP2>nxHHge=vc|7)jt>82T9%^TYHLtBB5"
    b"cbX@CQzYy9bC)XhMV|??3qTcD(nZ~HiR>IcnPNH%<POjBX}A@G;w1+=CuMZ(!@N@PizJtPTn|a&*OZEYI92v1Jd*qftYOu=#t@qL"
    b"g2ib20hkB1SIAnD?-La2BXo!q@@p>DMipR-j*n#&7JL>tl!o#&?4cHnpG;RAiWXKu5CD!yV2q7MHb6qKuel(kvqXaXp5&g+@pvD%"
    b"aBN-dUHAvWVLJCzhL5f1<`9=VdfrupAoHXLr_uEy4m7MjE85p?ELTqvYaIre@-(+e;QZX>bMcG?9d^RnYPgmIZ2mqMMPThU=}okS"
    b"iOotE9U4Mp*xE>U@P{EU{K@*E0HfkyeVHUQrt{@FsgPB-Aj~`I-+<q^uHt!vF}fq`5(_QP{xcST2hy;wWq{xhv41@o1AP4hdxU>F"
    b"k6JCr_b0+vH=FNQ_WQk=j~E1RiE{#;et5B{FJzDkl8%~x2qHXOq<9hQC;<r|TW$fQs^_=`U(pNEYeNw68<#+iom$B`>3+aa0tl@U"
    b"@3mHh7>z^&qXbtjPu9mzm#HBghhHR=Wi-(kwyVTjZXP*jYd!UO00%N&akP9)U=W-FK_i71G#lJ3KT^q|HW&RqDVF4LfySW?-{cCM"
    b"60;p+X!|7`PkTFLj-;bdUM9{QlXAkC${*Jc(CCYWwUeH=^KEp%Q_%JAKp|0#f5_IM0;x#Vtz~LifEXj0bi0%X<$eYchxV%AUBa3Z"
    b"qI$0^s!%XL<j$2-4i1_%xxBwGy}fDz&rYne+y_%d*2w;uNT%?6^^&F7tI85IOLd9%F$}u^S2&CfI{o<gt3FRMi$tnFM7XAfE`_fS"
    b"gfq)osLmR?;Fs{K6db+9@dT|KA;n35jEHI^mi2eZJh4sqlHJIyv5VVvED}n?yA@z?ms>rNV=pKV7X(QLsqoZVlvOQl6Cp2rL~{xH"
    b"Q^;Vh9WLpC=}9Z8*6xd8+gg8;vX%7PUA_em?HvK9fCRt_JX;+cRzQP5e&SrjxL3^_2RbWKMx<<o2mKLo>Wb>lS!@lL4Y=O$Ru&nC"
    b"-yj7J@w!x6H3NL+IJR!+CwdQ2OXKs-d0$y_brciJrVyz~OHs^r;mK_bG`7FQmrEwx%!KI05>``~E!ihT$o4J#l|<`>SgyZk#F(*^"
    b"*NVFF*+yOE=Y70Sjq#?oTe6z9tfjjCdmG}DdcE<C?7l0)N(L}0qSvTHX@5BG@Kl!RpS8pJJPpgKPpWT!zLsZp${}C0`EU-AUno0z"
    b"M8?nzvJ)v#3lSas{Hp^#<S6nGuIlA7Ab_SgzY#GQ6}#4I<D)ug7QW5BO3PED`B5#!aEesk?8;aH9$4IVcnsH{1i!7Z7}{w!4gqQ?"
    b">sti~PxUcQ;r7E+fhERLOdr=D!pOu!s+T*4?`267Q8V|?mhgK>EUJXOE0_cI?kzEkuW$l31VaWitG)g%xYLTmSxX?F>szYgDHxtk"
    b"j+%ITP5M7={_ohc59|u^cwDPvS`$%wh)Ke8!2(1QZ|J8ng!SY#{FtO5DaqRXFzjX8Xo~&+RA?wCa5Cr&EaS3ja<qd(V}^ZZ`y`Zz"
    b"xDVmG&|Hn)^4g{pNH3($F#+J$=#A^;G{~ri4VRrW%c1S2#LG!H4+{As;)<6fsZc?`b{?&^FIt%6j|x#h7Ttoi*asIcESSKk_Hr!-"
    b"K4BxqtXm{-@@*&S+Q_^{*cW0+qX0Mx^6>ODht6rXO@)PV2`T$DJNu0;_oNW3(_b!sg`R)6K_*nfgNuPR?N~yQX`XsWCzwS>KOUT@"
    b"k$Bi<E63i_*w^KMho1z0(Scjs{~045QLWtaW418_$%jrCSR)0$$wUm(d9UBXbmaRFlLqovp%4A>BS1Qxy2e*i_y4}AyBqiHSY6N#"
    b"R{cBREZ=?Sbz2o9gq%qFVy6O94TrTGqQm+fpCrJhoVEj1WZTK*xL`I9+b=&KE+8(QHPrO}ZZpMMvOkyOh0L2u6GcO59oI2k8scxO"
    b"R3Lhv<vN3l_ZNL~9ug(~@~R14*@!@*j7&vnA-$kkgBFjssheX8mNm;rf=LWx_9omx3I8hofMp7HsXm*gN+Z*+KJ{tG=zHM&J+!|d"
    b"0y|~23}LLH%LU+p^TAh3$HakRnU9)@Xe9lG$ib@Idg#B}b<1<tp^c_M@Yv7`41Awlx`G)Qa7iWEZJX69D>j8&n)vqV`bE^)BZrK}"
    b"sqG<M*2ME~Hq~Gfdh)jRZ*WVIz-ul{xt&OmC(y2MR!La4a??U+-QsB0?|*CM1AAUpyRlWKHV@<dU`M6(zW`56-kDZTncq*)v@&xe"
    b"{1WPm8P@){-63|{eBTswC8pkQ=QMdzDj7Yqm1}+M$*ZTkLs-Sg8S@-kJ2aa6^N{2X;68TiFk|jg3(m=?IW5T-j$50Qb$tkyJL@8E"
    b"J!Pwg35TQX*O*n9V7cw*#TPn()zFyS<|w20C}-;Io0s#Do1}7aj*G~?ifhExVfm&O!++OWan4Qq#+gHW0FMV;GrMC9A;{$`+3Ri*"
    b"CST|Y&zY$)P`R3am8lMvU~abgxd54r>`gx&x^lDpWO@1gcR`K=q8TR~LPp4nT}7MUIU2QT{PhP!v;+D?2r?O?XzpfJIHhd>bJB)l"
    b"SaF(%LkqK1)*?U_FVU@XO*$ffO$ap{Z}2nS(uxjFLY&&PhV8t@ny_(zSgiB1AsH5v;nF)WUvUgjD3&RxDV@OL31fHoWG1|s2q(B0"
    b"T5ZHJ=zB@RIBd6YB2$m#aMS&!Iay}RCQ&>p?lqGDTKV7rKzX$5^Di5qHQY%;n>R_p0mgt!Ij_xY)%}naHto7APsGq^U{Jpf_unCP"
    b">E`u+5|2?ihclr(2`e>nzw!&|Pi<Wvd|SHe!)P8${`n8_xXZJPB!4%mf-}sB(Do1qM|4R6ivln9su^bFi$^iNAa138d&+i>r0pM6"
    b"$b&qkU%0u0uqLpyR1OC#`zn1d$W}E<V+^VucEr6u??;VPGhb{{iRtLcBpdUGjB43qUE>IX4}6FTS)uFU`A9}BFeX9R^@^Iz=()Ee"
    b"ov!z1v0%QJxCq)h-9&YE$j}neQsgbdh$9SuJQ&sUl1;1j;ma{L&G9#$vjCeyQ};|Yv$f*vK1jy4zI?V2?`kBD63YRv<{%<Sq&*_T"
    b"{iOSifyEHx@8oC!aq>9PX|gczn^fVLSoeK@L;KIyZoXPmE9R;37~oqQYe=J0m}>t4)1k>y^o{&8OC|O!b<cqWvBGzFBvVc8ds4FP"
    b"a8_ROvHYgce;EF&i?5Pei-s3#3%>)>d+ZcR&L}pyl_ir~?~(QtS81dpLs1;m{2U)|m?%d4SU2I|hRcF|f?GN)qm|0@_ZHaEm%8rq"
    b"?qBG2q(|>S(-&l^XjSzG#oe8$?rgjLSJ!j5_>}q{M3o+3!xvWbe|39Dfyn=_=uHD;{`-|%la}$TYprc59$fHSZLJoAFua8Y^simW"
    b")kBfn355!81QodyY|~I7EBWBt8q74WE~la9+nM4Uq~s5N`G}ART8UDg8|AF_Bk%ws8cLyt*&QwX<EL0Mc15^-rDcfUo_ZK?92ap4"
    b"wi`J197|kjs3th3>ZhnXT#SKO_Km?<$#!#^ukz}M-+jW0mv>o=Q-e<-(Gl?^Og}W59{{Oyq8@^p<?QIJa3ydP^55hYYbb?F05Z3("
    b"`Qwo^_8_z=${n+9Ep9|&L#KI*=GCfCF9^(`G7UNA=n5BicgNGU-DA6tna~%|PAc9ySg;o%SVZnuu$^>b)T{^Y96`9=28-Gl9!D=o"
    b"kqpJEBlbco0I7X3GpFWO@>_4~{8SKHb^h|)I5ga%%oT~3A%D;AI%e)%e&oaa`7H`Ha$Thq5pCZf(RVC~se)Lr3?5{eTd|<Eu6myC"
    b"tgm<mz3KI(8<tTy5dv8ZLDV4IN+j$$s~W{L2v`-i7xQg^vvp(P!2bumaS^P}DkGeiGBR|lKbJR)a(hKtNM*VRyO5@`ooW9QSKh_z"
    b"fG|xe;<XVg?88(&j;gDOgx~eLC95VsdV_VyNEbqTmFBFMMezJB<cx+aqL*HTJ&cj2;1-MB=TDK0!Z3kJ);w^$eq}+~0(WIP4f~|H"
    b"3U~BkvVl;UbhXX^xFQAj`x<9Ht+TnB<J*$f&eI$x!5qs0P1qVvtj*M@)t$Ka(hUfk-Vwv1N7WSN%*rz>ScnqIkLW~I#*(4UaHupO"
    b"dqC2p4!T}L(18tdqTj+;?_sAbaQUbwNCdWyL+(YUg?BLmQ4;oSXgueVT3!(`C9V9T=vdk!%2gOp!W~_Y^0M99eNm%`hi>sRwVoR7"
    b"(lCgxn5Gr|k?`T2J?`LM<=v{M`_+Q&C{H;TG`oTpcm9VVb6w`=MLAJ!30aRBaZW5CqO9NV4LaL?<O`3Ml6HvkiaHMaAqV*PZDQIj"
    b"uENZ-6}DNX*`_x&!prOWOANAjVK9{0hOLiwOheLaxZ^*n0%N4!bvBO2t%#&qgcsT)TiatJfA@L>l6Do201nY96{_-k$%&YS&Qjyd"
    b"VkVi^(#-NE$2vtBpLFPHF${J|sSw@0QfTzQecZi3f_={A;3<cI)O+n#hn*JexUFeXV^I6AvNWKxKG|}5l4)ZPO)B!0X1edEv(+!4"
    b"F@ysLSEDvAzi=9o|KdY_1UVnht(cHoP@!-ioh=$?zY+{cKFT7=`GmQuf{&bqju`x_eFy9Zd`@52@?s%HAlwN+ys#aB693POmLMO#"
    b"fP*wZ;^L>2e}50Q<#{!au!{4ArQrKnz929u>atO)Y?2wb-vK^JO=^=|LaovYL#4~W#eZg(=UC!A#^lv+5mEkVAL{8oTFp;Bo0&$E"
    b"<?6Hqhf%=HNMc-9cRul)qEl;*al8%cZl+M+FO`JNA6o-sN$+X?hnYGzV<D>OApBxj<JkU-?c*i&-4vZYKchchpFXj5!o20fs&LE|"
    b"9AOvC*3-6%zCqb{OM0r8^tj~Vpb8xp9j;stOV9(M**|d8t(-9u1|0R*>}ah_m-VgqOYDN*_VSNT4+sIcU|JhdL$VF?VA;sN%w6p}"
    b"5OqyKP;B<qy|9v^<uV<$F05FwWzSl!KLsa0ZN$U6XvrwuVM(Bpb}H+V!pDN`_tju!;L{{(F#%oY<y@s``J!T(!|5^ClyXaef8=Z8"
    b"COn%o`?Qhh=#k_ZZ=_rpBpaviHxa1cgrJZSqH+b3qu($AT#-<B=a=xkQQC>Nue;kHpc_G14}kb~NRYQ`RRX5iL6R@om#kLB|KCy;"
    b"0eaP&;N#enhq<x<t!*WIY;Xl=H;EF!yl(18tlKYHB>^J2q2qq~4@c6)OB^dENTME@4sVj$F#7T#FzYh6ia$-?Zrw#b$sf!WS52m9"
    b"`0Gg?X!wI!P2;!EE-s_UIJOade5t*hRQi96W{7dY^5oj%w9J3XO)>FdU~6h@eiZTvJ){Rh*qK7hh0pXlskiQ_8pNRUge{FKC|??D"
    b"lapJvA-UV>2Dw&1sz%R?sK>H0M+pQ#8zj?CdXAFJ)*y&-fcIN4iaYs~dSRQ8uxPI%R6^cbnSaGohr(O`P<HgRK1?bhqm`<{hs0^4"
    b"L+XO$ms9aLet9VUwp-d7^EL3^cs?fAPiS=J8q&|lng9R*MIFUF1R;Zq00G{E5`@5j0RR91E2}R46c;-%0{{R300dcD"
)


def gamma_dec(k):
    """Higham Theorem 3.5 constant gamma_k = k*u / (1 - k*u) in 50-digit ROUND_CEILING Decimal."""
    getcontext().rounding = ROUND_CEILING
    ku = Decimal(k) * DEC_U
    if ku >= DEC_1:
        raise RuntimeError("Dimension too large for IEEE-754 gamma bound")
    return ku / (DEC_1 - ku)


def dec_ceil(val):
    getcontext().rounding = ROUND_CEILING
    return Decimal.from_float(float(val))


def dec_fnorm_exact(arr):
    """Exact 50-digit ROUND_CEILING Frobenius norm upper bound from float64 array entries."""
    getcontext().rounding = ROUND_CEILING
    acc = DEC_0
    for v in np.asarray(arr, dtype=np.float64).ravel():
        dv = Decimal.from_float(float(v))
        acc += dv * dv
    return acc.sqrt() if acc > DEC_0 else DEC_0


def dec_fnorm_fast(arr):
    """Higham-certified fast Frobenius norm upper bound using C norm + exact size gamma."""
    getcontext().rounding = ROUND_CEILING
    n_elems = int(arr.size)
    raw = Decimal.from_float(float(np.linalg.norm(arr)))
    g = gamma_dec(n_elems + 1)
    return (raw / ((DEC_1 - g) * (DEC_1 - DEC_U))) + Decimal(n_elems) * DEC_ETA


def verify_lower_bound():
    """Exact 8x8 integer matrix check: (4 H_tri + 3 I_8)^2 = 6 (4 H_tri + 3 I_8) => e_0 >= -3/4."""
    # Swap gates on 3 qubits (i < j): bitmask 4*b0 + 2*b1 + b2
    p = [[0] * 8 for _ in range(8)]
    for (i, j) in ((0, 1), (1, 2), (0, 2)):
        si, sj = 2 - i, 2 - j
        for st in range(8):
            bi = (st >> si) & 1
            bj = (st >> sj) & 1
            sw = st ^ ((bi ^ bj) << si) ^ ((bi ^ bj) << sj)
            p[st][sw] += 2
            p[st][st] -= 1
    for i in range(8):
        p[i][i] += 3
    for i in range(8):
        for j in range(8):
            if p[i][j] != p[j][i]:
                raise RuntimeError("Exact lower-bound projector symmetry check failed")
            dot = sum(p[i][k] * p[k][j] for k in range(8))
            if dot != 6 * p[i][j]:
                raise RuntimeError("Exact lower-bound projector idempotency check failed")
    return "-3/4"


def solve_rational_linear(A_mat, B_mat):
    """Exact rational Gaussian elimination solving A X = B over Fraction."""
    n = len(A_mat)
    m = len(B_mat[0])
    aug = [[Fraction(A_mat[r][c]) for c in range(n)] + [Fraction(B_mat[r][c]) for c in range(m)] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise RuntimeError("Singular linear system in exact Cayley solver")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1, 1) / aug[col][col]
        aug[col] = [v * inv_p for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(n + m)]
    return [row[n:] for row in aug]


def verify_exact_gates(p18_num=P18_NUM, p18_den=P18_DEN):
    """Build exact SO(4) Cayley gates from rationals, verify U^T U = I and det = 1, bound float error."""
    if len(p18_num) != 18 or p18_den <= 0:
        raise RuntimeError("Invalid gate parameter length or denominator")
    getcontext().rounding = ROUND_CEILING
    u_floats = []
    u_deltas = []
    u_fnorms = []
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    for k in range(3):
        pk = [Fraction(int(p18_num[6 * k + idx]), int(p18_den)) for idx in range(6)]
        S = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for idx, (r, c) in enumerate(pairs):
            S[r][c] = pk[idx]
            S[c][r] = -pk[idx]
        A = [[Fraction(1 if i == j else 0) + S[i][j] for j in range(4)] for i in range(4)]
        B = [[Fraction(1 if i == j else 0) - S[i][j] for j in range(4)] for i in range(4)]
        U_rat = solve_rational_linear(A, B)
        # Verify exact U^T U == I_4
        for i in range(4):
            for j in range(4):
                dot = sum(U_rat[r][i] * U_rat[r][j] for r in range(4))
                if dot != Fraction(1 if i == j else 0):
                    raise RuntimeError(f"Gate {k} failed exact orthogonality check")
        # Verify exact 4x4 determinant == +1 via Laplace expansion
        def det_frac(mat):
            sz = len(mat)
            if sz == 1:
                return mat[0][0]
            if sz == 2:
                return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
            tot = Fraction(0)
            for c in range(sz):
                sub = [[mat[r][cc] for cc in range(sz) if cc != c] for r in range(1, sz)]
                tot += (Fraction(1 if c % 2 == 0 else -1)) * mat[0][c] * det_frac(sub)
            return tot
        if det_frac(U_rat) != Fraction(1):
            raise RuntimeError(f"Gate {k} determinant is not +1")

        uf = np.array([[float(U_rat[i][j]) for j in range(4)] for i in range(4)], dtype=np.float64)
        err_sq = DEC_0
        for i in range(4):
            for j in range(4):
                exact_dec = Decimal(U_rat[i][j].numerator) / Decimal(U_rat[i][j].denominator)
                # Bound division error in exact decimal by 2 ulps of 50 digits
                div_ulp = abs(exact_dec) * Decimal("1e-48")
                diff = abs(Decimal.from_float(float(uf[i, j])) - exact_dec) + div_ulp
                err_sq += diff * diff
        du = err_sq.sqrt() if err_sq > DEC_0 else DEC_0
        if du > Decimal("1e-13"):
            raise RuntimeError(f"Gate float64 quantization error unexpectedly large: {du}")
        u_floats.append(uf)
        u_deltas.append(du)
        u_fnorms.append(dec_fnorm_exact(uf))
    return u_floats[0], u_floats[1], u_floats[2], u_deltas, u_fnorms


def make_twisted_ops():
    """Exact float64 h_+, h_- and 50-digit ROUND_CEILING ||h_hat - h_exact||_F bound."""
    getcontext().rounding = ROUND_CEILING
    sx = np.array([[0.0, 0.5], [0.5, 0.0]], dtype=np.float64)
    sz = np.array([[0.5, 0.0], [0.0, -0.5]], dtype=np.float64)
    isy = np.array([[0.0, 0.5], [-0.5, 0.0]], dtype=np.float64)
    base = -0.5 * (np.kron(sx, sx) + np.kron(sz, sz)) - np.kron(isy, isy)
    twist = np.kron(sx, sz) - np.kron(sz, sx)
    s3_f = math.sqrt(3.0) / 2.0
    hp_f = base + s3_f * twist
    hm_f = base - s3_f * twist

    # Exact rational base * 8 and twist * 8 integer matrices
    sx2 = [[0, 1], [1, 0]]
    sz2 = [[1, 0], [0, -1]]
    isy2 = [[0, 1], [-1, 0]]
    def kron2(a, b):
        return [[a[i // 2][j // 2] * b[i % 2][j % 2] for j in range(4)] for i in range(4)]
    kxx = kron2(sx2, sx2)
    kzz = kron2(sz2, sz2)
    kyy = kron2(isy2, isy2)
    kxz = kron2(sx2, sz2)
    kzx = kron2(sz2, sx2)
    s3_exact = DEC_3.sqrt()
    s3_ulp = s3_exact * Decimal("1e-48")
    err_p_sq, err_m_sq = DEC_0, DEC_0
    for i in range(4):
        for j in range(4):
            rat = Decimal(-kxx[i][j] - kzz[i][j] - 2 * kyy[i][j]) / Decimal(8)
            tw = Decimal(kxz[i][j] - kzx[i][j]) / Decimal(8)
            exact_p = rat + tw * s3_exact
            exact_m = rat - tw * s3_exact
            uncert = abs(tw) * s3_ulp
            dp = abs(Decimal.from_float(float(hp_f[i, j])) - exact_p) + uncert
            dm = abs(Decimal.from_float(float(hm_f[i, j])) - exact_m) + uncert
            err_p_sq += dp * dp
            err_m_sq += dm * dm
    return hp_f, hm_f, err_p_sq.sqrt(), err_m_sq.sqrt(), dec_fnorm_exact(hp_f), dec_fnorm_exact(hm_f)


def build_dressed_op(h_f, delta_h, h_fnorm, bond_pair_local, gate_layers, u_floats, u_deltas, u_fnorms, nq):
    """Conjugate 2-qubit operator through L3->L2->L1 gates on nq qubits with certified Decimal Frobenius error."""
    getcontext().rounding = ROUND_CEILING
    dim = 1 << nq
    qa0, qb0 = bond_pair_local
    # Embed h_f onto (qa0, qb0) in nq qubits
    M = np.zeros((dim, dim), dtype=np.float64)
    # Build via Kronecker identity embedding
    M_t = np.eye(dim, dtype=np.float64).reshape((2,) * nq + (dim,))
    M_t = np.tensordot(h_f.reshape(2, 2, 2, 2), M_t, axes=([2, 3], [qa0, qb0]))
    rest = [q for q in range(nq) if q not in (qa0, qb0)]
    perm = [0] * (nq + 1)
    perm[qa0] = 0
    perm[qb0] = 1
    for i, q in enumerate(rest):
        perm[q] = 2 + i
    perm[nq] = nq
    M = np.transpose(M_t, perm).reshape(dim, dim)
    scale_id = DEC_2 ** ((nq - 2) / DEC_2) if (nq - 2) % 2 == 0 else (DEC_2 ** ((nq - 3) // 2)) * DEC_SQRT2_CEIL
    eps_M = delta_h * scale_id
    m_fnorm = h_fnorm * scale_id
    gam4 = gamma_dec(4)
    eta_sub = Decimal(4 * dim) * DEC_ETA

    for layer_idx, gate_pairs in gate_layers:
        u_f = u_floats[layer_idx]
        du = u_deltas[layer_idx]
        un = u_fnorms[layer_idx]
        for (p, q) in gate_pairs:
            # Left multiply: M_perm = u_f.T @ M (acting on bra axes p, q)
            rest_q = [x for x in range(nq) if x != p and x != q]
            bra_axes = [p, q] + rest_q
            inv_bra = [0] * nq
            for idx, ax in enumerate(bra_axes):
                inv_bra[ax] = idx
            M_bra = np.transpose(M.reshape((2,) * (2 * nq)), bra_axes + list(range(nq, 2 * nq))).reshape(4, -1)
            T1_bra = (u_f.T @ M_bra).reshape((2,) * (2 * nq))
            T1 = np.transpose(T1_bra, inv_bra + list(range(nq, 2 * nq))).reshape(dim, dim)
            t1_fnorm = dec_fnorm_fast(T1)
            round_L = gam4 * un * m_fnorm + eta_sub

            # Right multiply: M_new = T1 @ u_f (acting on ket axes nq+p, nq+q)
            ket_axes = [nq + x for x in rest_q] + [nq + p, nq + q]
            inv_ket = [0] * nq
            for idx, ax in enumerate(rest_q):
                inv_ket[ax] = idx
            inv_ket[p] = nq - 2
            inv_ket[q] = nq - 1
            T1_ket = np.transpose(T1.reshape((2,) * (2 * nq)), list(range(nq)) + ket_axes).reshape(-1, 4)
            M_ket = (T1_ket @ u_f).reshape((2,) * (2 * nq))
            M = np.transpose(M_ket, list(range(nq)) + [nq + ix for ix in inv_ket]).reshape(dim, dim)

            round_R = gam4 * t1_fnorm * un + eta_sub
            eps_M = eps_M + du * (DEC_2 + du) * m_fnorm + round_L * (DEC_1 + du) + round_R
            m_fnorm = dec_fnorm_fast(M)
    M = 0.5 * (M + M.T)
    eps_M = eps_M * (DEC_1 + DEC_U) + m_fnorm * DEC_U + eta_sub
    return M, eps_M


def periodic_qr_left(cols, n_pass=8):
    """Canonicalize W-site column MPS via periodic QR with non-negative R diagonals."""
    W = len(cols)
    c = [a.copy() for a in cols]
    for _ in range(n_pass):
        for r in range(W):
            dL, _, dR = c[r].shape
            Q, R = np.linalg.qr(c[r].reshape(dL * 2, dR))
            s = np.where(np.diag(R) >= 0, 1.0, -1.0)
            Q = Q * s[None, :]
            R = s[:, None] * R
            R /= (np.linalg.norm(R) / math.sqrt(dR))
            c[r] = Q.reshape(dL, 2, dR)
            rn = (r + 1) % W
            c[rn] = np.einsum("ij,jsr->isr", R, c[rn])
    return c


def build_inf_mpo_tri(W, h_fx=-0.42, j_edge=0.92):
    sx = np.array([[0.0, 0.5], [0.5, 0.0]])
    sz = np.array([[0.5, 0.0], [0.0, -0.5]])
    isy = np.array([[0.0, 0.5], [-0.5, 0.0]])
    I2 = np.eye(2)
    s3 = math.sqrt(3.0) / 2.0
    ops_src = [sx, sz, isy]
    ops_dst_p = [-0.5 * sx + s3 * sz, -0.5 * sz - s3 * sx, -1.0 * isy]
    ops_dst_m = [-0.5 * sx - s3 * sz, -0.5 * sz + s3 * sx, -1.0 * isy]
    dw = 2 + 3 * W
    trans = []
    for r in range(W):
        t = [(0, 0, I2), (1, 1, I2)]
        if r == 0 or r == W - 1:
            t.append((0, 1, h_fx * sx))
        for a in range(3):
            t.append((0, 2 + a, ops_src[a]))
        for d in range(1, W):
            for a in range(3):
                t.append((2 + 3 * (d - 1) + a, 2 + 3 * d + a, I2))
        if r > 0:
            for a in range(3):
                t.append((2 + a, 1, ops_dst_m[a]))
        if r < W - 1:
            for a in range(3):
                t.append((2 + 3 * (W - 2) + a, 1, ops_dst_m[a]))
        sc = j_edge if (r == 0 or r == W - 1) else 1.0
        for a in range(3):
            t.append((2 + 3 * (W - 1) + a, 1, sc * ops_dst_p[a]))
        trans.append(t)
    by_wl, by_wr, one_site = [], [], []
    for r in range(W):
        d1, d2, id_p, gen = {}, {}, [], {}
        for wl, wr, op in trans[r]:
            d1.setdefault(wl, []).append((wr, op))
            d2.setdefault(wr, []).append((wl, op))
            if op is I2:
                id_p.append((wl, wr))
            else:
                gen.setdefault(wl, []).append((wr, op))
        by_wl.append(d1)
        by_wr.append(d2)
        one_site.append((id_p, list(gen.items())))
    return dw, I2, by_wl, by_wr, one_site


def solve_lanczos_min(matvec, x0, n_lan=14):
    q = x0.ravel().copy()
    nrm0 = np.linalg.norm(q)
    if nrm0 < 1e-15:
        return x0
    q /= nrm0
    Q = [q]
    alphas, betas = [], []
    w = matvec(q)
    a = float(np.dot(q, w))
    w -= a * q
    alphas.append(a)
    for _ in range(1, n_lan):
        b = float(np.linalg.norm(w))
        if b < 1e-12:
            break
        betas.append(b)
        q = w / b
        for prev in Q:
            q -= float(np.dot(prev, q)) * prev
        nrm = float(np.linalg.norm(q))
        if nrm < 1e-12:
            break
        q /= nrm
        Q.append(q)
        w = matvec(q) - b * Q[-2]
        a = float(np.dot(q, w))
        w -= a * q
        alphas.append(a)
    T = np.diag(alphas) + np.diag(betas, 1) + np.diag(betas, -1)
    _, evecs = np.linalg.eigh(T)
    v_opt = sum(evecs[j, 0] * Q[j] for j in range(len(Q)))
    v_opt /= np.linalg.norm(v_opt)
    return v_opt.reshape(x0.shape)


def decode_and_refine_mps():
    raw = lzma.decompress(base64.b85decode(B85_SEED))
    n_meta = (W_STRIP * CHI_BOND + 1) * 4
    raw_q = raw[:-n_meta]
    meta = np.frombuffer(raw[-n_meta:], dtype=np.float32)
    ws = meta[:-1].reshape(W_STRIP, CHI_BOND).astype(np.float64)
    S = float(meta[-1])
    n_elems = W_STRIP * CHI_BOND * 2 * CHI_BOND
    if len(raw_q) == n_elems:
        qi = np.frombuffer(raw_q, dtype=np.int8).reshape(W_STRIP, CHI_BOND, 2, CHI_BOND).astype(np.float64)
    else:
        b_hi = np.frombuffer(raw_q[:n_elems], dtype=np.uint8).astype(np.uint16)
        b_lo = np.frombuffer(raw_q[n_elems:], dtype=np.uint8).astype(np.uint16)
        qi = ((b_hi << 8) | b_lo).astype(np.int16).reshape(W_STRIP, CHI_BOND, 2, CHI_BOND).astype(np.float64)
    cols = []
    for r in range(W_STRIP):
        rn = (r + 1) % W_STRIP
        cols.append(qi[r] / (S * ws[r][:, None, None] * ws[rn][None, None, :]))
    AL = periodic_qr_left(cols, n_pass=6)

    W, chi = W_STRIP, CHI_BOND
    dw, I2, by_wl, by_wr, one_site = build_inf_mpo_tri(W, h_fx=H_FX, j_edge=J_EDGE)

    def upd_L(Ln, Ak, by_wl_r):
        dR = Ak.shape[2]
        A0, A1 = Ak[:, 0, :], Ak[:, 1, :]
        out = np.zeros((dw, dR, dR))
        for wl, lst in by_wl_r.items():
            Lm = Ln[wl]
            if not np.any(Lm):
                continue
            LA0, LA1 = Lm @ A0, Lm @ A1
            if len(lst) == 1 and lst[0][1] is I2:
                out[lst[0][0]] += A0.T @ LA0 + A1.T @ LA1
            else:
                B00, B01, B10, B11 = A0.T @ LA0, A0.T @ LA1, A1.T @ LA0, A1.T @ LA1
                for wr, op in lst:
                    if op[0, 0]: out[wr] += op[0, 0] * B00
                    if op[0, 1]: out[wr] += op[0, 1] * B01
                    if op[1, 0]: out[wr] += op[1, 0] * B10
                    if op[1, 1]: out[wr] += op[1, 1] * B11
        return out

    def upd_R(Rn, Ak, by_wr_r):
        dL = Ak.shape[0]
        A0, A1 = Ak[:, 0, :], Ak[:, 1, :]
        out = np.zeros((dw, dL, dL))
        for wr, lst in by_wr_r.items():
            Rm = Rn[wr]
            if not np.any(Rm):
                continue
            AR0, AR1 = A0 @ Rm, A1 @ Rm
            if len(lst) == 1 and lst[0][1] is I2:
                out[lst[0][0]] += AR0 @ A0.T + AR1 @ A1.T
            else:
                B00, B01, B10, B11 = AR0 @ A0.T, AR0 @ A1.T, AR1 @ A0.T, AR1 @ A1.T
                for wl, op in lst:
                    if op[0, 0]: out[wl] += op[0, 0] * B00
                    if op[0, 1]: out[wl] += op[0, 1] * B01
                    if op[1, 0]: out[wl] += op[1, 0] * B10
                    if op[1, 1]: out[wl] += op[1, 1] * B11
        return out

    R_fp = np.eye(chi) / chi
    for _ in range(40):
        X = R_fp
        for r in range(W - 1, -1, -1):
            Ar = AL[r]
            X = Ar[:, 0, :] @ X @ Ar[:, 0, :].T + Ar[:, 1, :] @ X @ Ar[:, 1, :].T
        X = 0.5 * (X + X.T)
        R_fp = X / np.trace(X)
    ev, evec = np.linalg.eigh(R_fp)
    C0 = evec @ np.diag(np.sqrt(np.maximum(ev, 1e-10))) @ evec.T
    AR = [a.copy() for a in AL]
    AR[W - 1] = np.einsum("lsr,rk->lsk", AR[W - 1], C0)
    for _ in range(4):
        for r in range(W - 1, -1, -1):
            dL, _, dR = AR[r].shape
            Q, R = np.linalg.qr(AR[r].reshape(dL, 2 * dR).T)
            s = np.where(np.diag(R) >= 0, 1.0, -1.0)
            Q = Q * s[None, :]
            R = s[:, None] * R
            R /= (np.linalg.norm(R) / math.sqrt(dL))
            AR[r] = Q.T.reshape(Q.shape[1], 2, dR)
            rp = (r - 1) % W
            AR[rp] = np.einsum("lsr,kr->lsk", AR[rp], R)
    C0_mat = C0.copy()
    for _ in range(25):
        X = C0_mat
        for r in range(W):
            X = AL[r][:, 0, :].T @ X @ AR[r][:, 0, :] + AL[r][:, 1, :].T @ X @ AR[r][:, 1, :]
        C0_mat = X / np.linalg.norm(X)
    C = [None] * W
    C[0] = C0_mat
    for r in range(W - 1):
        C[r + 1] = AL[r][:, 0, :].T @ C[r] @ AR[r][:, 0, :] + AL[r][:, 1, :].T @ C[r] @ AR[r][:, 1, :]
        C[r + 1] /= np.linalg.norm(C[r + 1])

    def apply_1s_H(X, Lm_arr, Rm_arr, r):
        dL, _, dR = X.shape
        X0, X1 = X[:, 0, :], X[:, 1, :]
        Y0 = np.zeros((dL, dR))
        Y1 = np.zeros((dL, dR))
        id_p, gen = one_site[r]
        for wl, wr in id_p:
            Lw, RwT = Lm_arr[wl], Rm_arr[wr].T
            if np.any(Lw) and np.any(RwT):
                Y0 += (Lw @ X0) @ RwT
                Y1 += (Lw @ X1) @ RwT
        for wl, lst in gen:
            Lw = Lm_arr[wl]
            if not np.any(Lw):
                continue
            LX0, LX1 = Lw @ X0, Lw @ X1
            for wr, op in lst:
                RwT = Rm_arr[wr].T
                if not np.any(RwT):
                    continue
                if op[0, 0]: Y0 += (op[0, 0] * LX0) @ RwT
                if op[0, 1]: Y0 += (op[0, 1] * LX1) @ RwT
                if op[1, 0]: Y1 += (op[1, 0] * LX0) @ RwT
                if op[1, 1]: Y1 += (op[1, 1] * LX1) @ RwT
        out = np.empty_like(X)
        out[:, 0, :] = Y0
        out[:, 1, :] = Y1
        return out

    def apply_0s_H(X, Lm_arr, Rm_arr):
        Y = np.zeros_like(X)
        for w in range(dw):
            Lw, RwT = Lm_arr[w], Rm_arr[w].T
            if np.any(Lw) and np.any(RwT):
                Y += (Lw @ X) @ RwT
        return Y

    for _ in range(N_PV_ITERS):
        rho_R = C[0] @ C[0].T
        rho_R = 0.5 * (rho_R + rho_R.T)
        rho_R /= np.trace(rho_R)
        for _ in range(18):
            X = rho_R
            for r in range(W - 1, -1, -1):
                X = AL[r][:, 0, :] @ X @ AL[r][:, 0, :].T + AL[r][:, 1, :] @ X @ AL[r][:, 1, :].T
            rho_R = 0.5 * (X + X.T)
            rho_R /= np.trace(rho_R)
        rho_L = C[0].T @ C[0]
        rho_L = 0.5 * (rho_L + rho_L.T)
        rho_L /= np.trace(rho_L)
        for _ in range(18):
            X = rho_L
            for r in range(W):
                X = AR[r][:, 0, :].T @ X @ AR[r][:, 0, :] + AR[r][:, 1, :].T @ X @ AR[r][:, 1, :]
            rho_L = 0.5 * (X + X.T)
            rho_L /= np.trace(rho_L)

        L_inf = np.zeros((dw, chi, chi))
        L_inf[0] = np.eye(chi)
        for k in range(30):
            Ln = L_inf
            for r in range(W):
                Ln = upd_L(Ln, AL[r], by_wl[r])
            eL = float(np.trace(Ln[1] @ rho_R))
            Ln[1] -= eL * np.eye(chi)
            Ln[0] = np.eye(chi)
            if k > 8 and np.linalg.norm(Ln[1] - L_inf[1]) < 1e-7 * np.linalg.norm(Ln[1]):
                L_inf = Ln
                break
            L_inf = Ln
        R_inf = np.zeros((dw, chi, chi))
        R_inf[1] = np.eye(chi)
        for k in range(30):
            Rn = R_inf
            for r in range(W - 1, -1, -1):
                Rn = upd_R(Rn, AR[r], by_wr[r])
            eR = float(np.trace(Rn[0] @ rho_L))
            Rn[0] -= eR * np.eye(chi)
            Rn[1] = np.eye(chi)
            if k > 8 and np.linalg.norm(Rn[0] - R_inf[0]) < 1e-7 * np.linalg.norm(Rn[0]):
                R_inf = Rn
                break
            R_inf = Rn
        L_envs = [L_inf]
        for r in range(W - 1):
            L_envs.append(upd_L(L_envs[-1], AL[r], by_wl[r]))
        R_envs = [None] * (W + 1)
        R_envs[W] = R_inf
        for r in range(W - 1, 0, -1):
            R_envs[r] = upd_R(R_envs[r + 1], AR[r], by_wr[r])

        AC_new, C_new = [], []
        for r in range(W):
            AC0 = np.einsum("lsr,rk->lsk", AL[r], C[(r + 1) % W])
            AC_r = solve_lanczos_min(lambda v: apply_1s_H(v.reshape(chi, 2, chi), L_envs[r], R_envs[r + 1], r).ravel(), AC0, 14)
            C_r = solve_lanczos_min(lambda v: apply_0s_H(v.reshape(chi, chi), L_envs[r], R_envs[r] if r > 0 else R_inf).ravel(), C[r], 14)
            if np.sum(AC_r * AC0) < 0:
                AC_r = -AC_r
            if np.sum(C_r * C[r]) < 0:
                C_r = -C_r
            AC_new.append(AC_r)
            C_new.append(C_r)

        AL_next, AR_next = [], []
        for r in range(W):
            rn = (r + 1) % W
            Ua, _, Vta = np.linalg.svd(AC_new[r].reshape(2 * chi, chi), full_matrices=False)
            Uc, _, Vtc = np.linalg.svd(C_new[rn], full_matrices=False)
            AL_next.append(((Ua @ Vta) @ (Uc @ Vtc).T).reshape(chi, 2, chi))
            Ub, _, Vtb = np.linalg.svd(C_new[r], full_matrices=False)
            Ud, _, Vtd = np.linalg.svd(AC_new[r].reshape(chi, 2 * chi), full_matrices=False)
            AR_next.append(((Ub @ Vtb).T @ (Ud @ Vtd)).reshape(chi, 2, chi))
        AL = periodic_qr_left(AL_next, n_pass=3)
        AR = AR_next
        C = C_new
    return periodic_qr_left(AL, n_pass=8)


def certify_kraus_norms(A_list):
    """Weyl-Higham certification of Kraus norms lambda_max(G_r) <= mu_r and site norm upper bounds."""
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    gam_chi = gamma_dec(chi)
    eta_col = Decimal(chi * chi) * DEC_ETA
    I_chi = np.eye(chi, dtype=np.float64)
    mu_r_decs = []
    a_sq_decs = []
    a_s_decs = []
    mu_col = DEC_1
    for r in range(W):
        A0, A1 = A_list[r][:, 0, :], A_list[r][:, 1, :]
        a0 = dec_fnorm_exact(A0)
        a1 = dec_fnorm_exact(A1)
        a_sq = a0 * a0 + a1 * a1
        # G_hat = fl(A0^T A0 + A1^T A1)
        P0 = A0.T @ A0
        P1 = A1.T @ A1
        G_hat = P0 + P1
        dg = gam_chi * a_sq + Decimal(2) * eta_col
        dg = dg + DEC_U * (dec_fnorm_fast(P0) + dec_fnorm_fast(P1)) + eta_col
        diff_G = dec_fnorm_exact(G_hat - I_chi) + DEC_U * dec_fnorm_fast(G_hat) + eta_col
        mu_r = DEC_1 + diff_G + dg
        mu_r_decs.append(mu_r)
        a_sq_decs.append(a_sq)
        a_s_decs.append((a0, a1))
        mu_col *= mu_r
    if mu_col > DEC_1 + Decimal("1e-8"):
        raise RuntimeError(f"Column Kraus norm too large: {mu_col}")
    return mu_r_decs, a_sq_decs, a_s_decs, mu_col


def step_push_L(L_mat, eps_L, Ar, a_sq, mu_r, gam_chi, eta_mat, fast_norm=True):
    """Exact certified forward transfer step L -> sum_s A_s^T L A_s in spectral norm."""
    getcontext().rounding = ROUND_CEILING
    A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
    m_fn = dec_fnorm_fast(L_mat) if fast_norm else dec_fnorm_exact(L_mat)
    P0 = A0.T @ L_mat
    P1 = A1.T @ L_mat
    Q0 = P0 @ A0
    Q1 = P1 @ A1
    raw = Q0 + Q1
    # Rounding of fl(A^T L A): left + right + sum + sym
    rnd = gam_chi * a_sq * m_fn * (DEC_2 + gam_chi) + Decimal(4) * eta_mat
    raw_fn = dec_fnorm_fast(raw)
    rnd = rnd + DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + eta_mat
    sym = 0.5 * (raw + raw.T)
    rnd = rnd + DEC_U * raw_fn + eta_mat
    eps_next = mu_r * eps_L + rnd
    return sym, eps_next


def step_push_R(R_mat, eps_R, Ar, a_sq, mu_r, gam_chi, eta_mat, sqrt_chi_dec, fast_norm=True):
    """Exact certified backward transfer step R -> sum_s A_s R A_s^T in nuclear norm."""
    getcontext().rounding = ROUND_CEILING
    A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
    m_fn = dec_fnorm_fast(R_mat) if fast_norm else dec_fnorm_exact(R_mat)
    P0 = A0 @ R_mat
    P1 = A1 @ R_mat
    Q0 = P0 @ A0.T
    Q1 = P1 @ A1.T
    raw = Q0 + Q1
    rnd_F = gam_chi * a_sq * m_fn * (DEC_2 + gam_chi) + Decimal(4) * eta_mat
    raw_fn = dec_fnorm_fast(raw)
    rnd_F = rnd_F + DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + eta_mat
    sym = 0.5 * (raw + raw.T)
    rnd_F = rnd_F + DEC_U * raw_fn + eta_mat
    eps_next = mu_r * eps_R + sqrt_chi_dec * rnd_F
    return sym, eps_next


def rescale_pow2(M, eps):
    """Exact power-of-2 exponent shift keeping Tr(M) in [0.5, 1.0) with ZERO mantissa rounding error."""
    getcontext().rounding = ROUND_CEILING
    tr = float(np.trace(M))
    if not (math.isfinite(tr) and tr > 0.0):
        raise RuntimeError(f"Non-positive environment trace during rescale: {tr}")
    _, exp_k = math.frexp(tr)
    if exp_k == 0:
        return M, eps
    fac_f = math.ldexp(1.0, -exp_k)
    fac_d = DEC_2 ** (-exp_k)
    return M * fac_f, eps * fac_d


def certified_sym_norms(M, chi):
    """Backward-certified spectral ||M||_2 and nuclear ||M||_1 bounds via explicit Hoffman-Wielandt residual."""
    getcontext().rounding = ROUND_CEILING
    I_chi = np.eye(chi, dtype=np.float64)
    gam_chi = gamma_dec(chi)
    eta_mat = Decimal(chi * chi) * DEC_ETA
    ev, V = np.linalg.eigh(M)
    v_fn = dec_fnorm_fast(V)
    lam_fn = dec_fnorm_fast(ev)
    VtV = V.T @ V
    orth = (
        dec_fnorm_fast(VtV - I_chi)
        + gam_chi * v_fn * v_fn
        + DEC_U * dec_fnorm_fast(VtV)
        + DEC_2 * eta_mat
    )
    if orth >= Decimal("0.1"):
        raise RuntimeError(f"Eigenvector matrix not nearly orthogonal: orth={orth}")
    V_ev = V * ev[None, :]
    rec = V_ev @ V.T
    fl_rec = gam_chi * dec_fnorm_fast(V_ev) * v_fn + DEC_U * lam_fn * v_fn + DEC_2 * eta_mat
    delta_F = (
        dec_fnorm_fast(M - rec)
        + DEC_U * dec_fnorm_fast(M)
        + fl_rec
        + orth * (DEC_2 + orth) * lam_fn
        + eta_mat
    )
    n2 = max(abs(dec_ceil(ev[0])), abs(dec_ceil(ev[-1]))) + delta_F
    acc = DEC_0
    for v in ev:
        acc += abs(Decimal.from_float(float(v)))
    n1 = acc + Decimal(chi).sqrt() * delta_F
    return n2, n1


def compute_bulk_references(A_list):
    """Construct float64 bulk reference pair (L_ref, R_ref >= 0) with backward-certified ||L_ref||_2, ||R_ref||_1."""
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    R_tmp = np.eye(chi, dtype=np.float64) / chi
    for _ in range(90):
        X = R_tmp
        for r in range(W - 1, -1, -1):
            Ar = A_list[r]
            X = Ar[:, 0, :] @ X @ Ar[:, 0, :].T + Ar[:, 1, :] @ X @ Ar[:, 1, :].T
        X = 0.5 * (X + X.T)
        R_tmp = X / np.trace(X)
    ev_r, U_r = np.linalg.eigh(R_tmp)
    ev_clip = np.maximum(ev_r, 0.0)
    ev_clip /= np.sum(ev_clip)
    R_ref = (U_r * ev_clip[None, :]) @ U_r.T
    R_ref = 0.5 * (R_ref + R_ref.T)
    fn_R = dec_fnorm_exact(R_ref)
    _, norm1_R = certified_sym_norms(R_ref, chi)

    L_ref = np.eye(chi, dtype=np.float64)
    for _ in range(45):
        X = L_ref
        for r in range(W):
            Ar = A_list[r]
            X = Ar[:, 0, :].T @ X @ Ar[:, 0, :] + Ar[:, 1, :].T @ X @ Ar[:, 1, :]
        X = 0.5 * (X + X.T)
        L_ref = X / (np.trace(X) / chi)
    tr_lr = float(np.trace(L_ref @ R_ref))
    if not (math.isfinite(tr_lr) and tr_lr > 0.0):
        raise RuntimeError(f"Bulk reference overlap non-positive: {tr_lr}")
    L_ref = 0.5 * (L_ref / tr_lr + (L_ref / tr_lr).T)
    fn_L = dec_fnorm_exact(L_ref)
    norm2_L, _ = certified_sym_norms(L_ref, chi)
    return L_ref, R_ref, norm2_L, norm1_R, fn_L, fn_R


def certified_trace_inner(L_mat, R_mat, fn_L, fn_R, chi):
    """Lower and upper Decimal bounds on Tr(L_mat @ R_mat) plus rounding error."""
    getcontext().rounding = ROUND_CEILING
    tr_raw = Decimal.from_float(float(np.sum(L_mat * R_mat)))
    delta = gamma_dec(chi * chi + 1) * fn_L * fn_R + Decimal(chi * chi) * DEC_ETA
    return tr_raw - delta, tr_raw + delta, delta


def certified_spectral_norm_sym(M, eps_M, chi):
    """Exact Decimal upper bound on ||M_exact||_2 via Hoffman-Wielandt residual check."""
    getcontext().rounding = ROUND_CEILING
    n2, _ = certified_sym_norms(M, chi)
    return n2 + eps_M


def certified_nuclear_norm_sym(M, eps_M_1norm, chi, sqrt_chi):
    """Exact Decimal upper bound on ||M_exact||_1 via Hoffman-Wielandt residual check."""
    getcontext().rounding = ROUND_CEILING
    _, n1 = certified_sym_norms(M, chi)
    return n1 + eps_M_1norm


def certified_rdm_mitm(L_hat, R_hat, eps_L, eps_R, norm2_L, norm1_R,
                       col_start, col_end, site_list, A_list, mu_r_decs, a_sq_decs, mu_col_dec):
    """
    Certified Meet-in-the-Middle contraction for local k-qubit RDM across columns [col_start, col_end).
    Returns (rho_hat, eps_rho_1norm, z_hat_dec, eps_z_dec, raw_err_F).
    """
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    m_cols = col_end - col_start
    gam_chi = gamma_dec(chi)
    gam_2 = gamma_dec(2)
    eta_mat = Decimal(chi * chi) * DEC_ETA
    pos_list = sorted([((c - col_start) * W + r, idx) for idx, (c, r) in enumerate(site_list)])
    k = len(site_list)
    kL = (k + 1) // 2
    lo_sp = pos_list[kL - 1][0] + 1
    hi_sp = pos_list[kL][0] if kL < k else m_cols * W
    split_pos = min(hi_sp, max(lo_sp, (m_cols * W) // 2))
    left_set = {p for p, _ in pos_list[:kL]}
    right_set = {p for p, _ in pos_list[kL:]}

    TL = L_hat.reshape(1, 1, chi, chi)
    eps_TL = DEC_0
    for pos in range(split_pos):
        r = pos % W
        Ar = A_list[r]
        A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
        m = TL.shape[0]
        n_blk = m * m
        tl_fn = dec_fnorm_fast(TL)
        if pos in left_set:
            T_out = np.empty((m, 2, m, 2, chi, chi), dtype=np.float64)
            # Track per-branch matmul rounding across 4*(m^2) blocks
            rnd_blk = gam_chi * a_sq_decs[r] * tl_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            for s, As in ((0, A0), (1, A1)):
                for t, At in ((0, A0), (1, A1)):
                    P = np.matmul(As.T, TL)
                    T_out[:, s, :, t] = np.matmul(P, At)
            TL = T_out.reshape(m * 2, m * 2, chi, chi)
            eps_TL = DEC_2 * mu_r_decs[r] * eps_TL + DEC_2 * rnd_blk
        else:
            TL_b = TL.reshape(n_blk, chi, chi)
            P0 = np.matmul(A0.T, TL_b)
            P1 = np.matmul(A1.T, TL_b)
            Q0 = np.matmul(P0, A0)
            Q1 = np.matmul(P1, A1)
            raw = Q0 + Q1
            rnd = gam_chi * a_sq_decs[r] * tl_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            rnd += DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + Decimal(n_blk) * eta_mat
            TL = raw.reshape(m, m, chi, chi)
            eps_TL = DEC_SQRT2_CEIL * mu_r_decs[r] * eps_TL + rnd

    TR = R_hat.reshape(1, 1, chi, chi)
    eps_TR = DEC_0
    for pos in range(m_cols * W - 1, split_pos - 1, -1):
        r = pos % W
        Ar = A_list[r]
        A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
        m = TR.shape[0]
        n_blk = m * m
        tr_fn = dec_fnorm_fast(TR)
        if pos in right_set:
            T_out = np.empty((2, m, 2, m, chi, chi), dtype=np.float64)
            rnd_blk = gam_chi * a_sq_decs[r] * tr_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            for s, As in ((0, A0), (1, A1)):
                for t, At in ((0, A0), (1, A1)):
                    P = np.matmul(As, TR)
                    T_out[s, :, t, :] = np.matmul(P, At.T)
            TR = T_out.reshape(2 * m, 2 * m, chi, chi)
            eps_TR = DEC_2 * mu_r_decs[r] * eps_TR + DEC_2 * rnd_blk
        else:
            TR_b = TR.reshape(n_blk, chi, chi)
            P0 = np.matmul(A0, TR_b)
            P1 = np.matmul(A1, TR_b)
            Q0 = np.matmul(P0, A0.T)
            Q1 = np.matmul(P1, A1.T)
            raw = Q0 + Q1
            rnd = gam_chi * a_sq_decs[r] * tr_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            rnd += DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + Decimal(n_blk) * eta_mat
            TR = raw.reshape(m, m, chi, chi)
            eps_TR = DEC_SQRT2_CEIL * mu_r_decs[r] * eps_TR + rnd

    tl_fn_f = dec_fnorm_fast(TL)
    tr_fn_f = dec_fnorm_fast(TR)
    dim_rho = 1 << k
    F_hat = np.einsum("abij,cdij->acbd", TL, TR).reshape(dim_rho, dim_rho)
    order_seen = [idx for _, idx in pos_list]
    inv_perm = [0] * k
    for cur, tgt in enumerate(order_seen):
        inv_perm[tgt] = cur
    F_hat = np.transpose(F_hat.reshape((2,) * k + (2,) * k), inv_perm + [k + p for p in inv_perm]).reshape(dim_rho, dim_rho)

    # Trace-norm bound on unnormalized matrix F_hat - F_exact:
    # 1. Internal MITM rounding: ||F_hat - F(L_hat, R_hat)||_1 <= sqrt(2^k) * ||F_hat - F(L_hat, R_hat)||_F
    sqrt_dim_k = Decimal(dim_rho).sqrt()
    rnd_stitch = gamma_dec(chi * chi) * tl_fn_f * tr_fn_f + Decimal(dim_rho * dim_rho) * eta_mat
    err_F_mitm_F = eps_TL * tr_fn_f + (tl_fn_f + eps_TL) * eps_TR + rnd_stitch
    err_env_1 = (mu_col_dec ** m_cols) * (eps_L * norm1_R + (norm2_L + eps_L) * eps_R)
    delta_unnorm_1 = sqrt_dim_k * err_F_mitm_F + err_env_1

    z_hat_f = float(np.trace(F_hat))
    z_hat_d = Decimal.from_float(z_hat_f)
    rnd_z = gamma_dec(dim_rho) * Decimal.from_float(abs(z_hat_f)) + Decimal(dim_rho) * DEC_ETA
    delta_Z = delta_unnorm_1 + rnd_z
    z_lo = z_hat_d - delta_Z
    if z_lo <= DEC_0:
        raise RuntimeError(f"Unnormalized partition denominator not strictly positive: z_hat={z_hat_d}, dZ={delta_Z}")
    rho_hat = F_hat / z_hat_f
    rho_hat = 0.5 * (rho_hat + rho_hat.T)
    _, rho_1norm_ub = certified_sym_norms(rho_hat, dim_rho)
    norm_div_err = DEC_U * rho_1norm_ub + Decimal(dim_rho * dim_rho) * DEC_ETA
    sym_rho_err = DEC_U * rho_1norm_ub + Decimal(dim_rho * dim_rho) * DEC_ETA
    eps_rho_1 = (delta_unnorm_1 + delta_Z * rho_1norm_ub) / z_lo + norm_div_err + sym_rho_err
    return rho_hat, eps_rho_1, z_hat_d, delta_unnorm_1, sqrt_dim_k * err_F_mitm_F, rho_1norm_ub


def active_cone_and_op(bond_type, c, W, L, hp_f, hm_f, dh_p, dh_m, hn_p, hn_m, u_floats, u_deltas, u_fnorms):
    """
    Determine exact causal cone (top-strip and bot-strip local sites + dressed operator)
    for ANY bond at column c in [0, L-1].
    Note: L1 acts on (a_k, b_k) for k in 1..L-2; L2 on (b_k, a_{k+1}) for k in 1..L-3; L3 on (a_k, b_k) for k in 1..L-2.
    All seam-crossing tile bonds between col L-1 and col 0' have NO active gates.
    """
    # Tag physical sites globally as ("T", c, r) [strip below seam] or ("B", c, r) [strip above seam].
    # Seam couples a_k = ("T", k, W-1) and b_k = ("B", k, 0).
    if bond_type == "V":
        r = c[1]; c0 = c[0]
        if r == 0:
            target = [("B", c0, 0), ("B", c0, 1)]
        else:
            target = [("T", c0, r), ("T", c0, r + 1)]
        op_f, dh, hn = hm_f, dh_m, hn_m
    elif bond_type == "SV":
        c0 = c[0]
        target = [("T", c0, W - 1), ("B", c0, 0)]
        op_f, dh, hn = hm_f, dh_m, hn_m
    elif bond_type == "H":
        c0, r = c
        if r == 0:
            target = [("B", c0, 0), ("B", c0 + 1, 0)]
        else:
            target = [("T", c0, r), ("T", c0 + 1, r)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    elif bond_type == "D":
        c0, r = c
        if r == 0:
            target = [("B", c0 + 1, 0), ("B", c0, 1)]
        else:
            target = [("T", c0 + 1, r), ("T", c0, r + 1)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    elif bond_type == "SD":
        c0 = c[0]
        target = [("T", c0 + 1, W - 1), ("B", c0, 0)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    else:
        raise RuntimeError(f"Unknown bond_type: {bond_type}")

    active = set(target)
    g3 = []
    for k in range(1, L - 1):
        pair = (("T", k, W - 1), ("B", k, 0))
        if active.intersection(pair):
            g3.append(pair)
    for pair in g3:
        active.update(pair)
    g2 = []
    for k in range(1, L - 2):
        pair = (("B", k, 0), ("T", k + 1, W - 1))
        if active.intersection(pair):
            g2.append(pair)
    for pair in g2:
        active.update(pair)
    g1 = []
    for k in range(1, L - 1):
        pair = (("T", k, W - 1), ("B", k, 0))
        if active.intersection(pair):
            g1.append(pair)
    for pair in g1:
        active.update(pair)

    top_sites = sorted([(s[1], s[2]) for s in active if s[0] == "T"])
    bot_sites = sorted([(s[1], s[2]) for s in active if s[0] == "B"])
    ordered = [("T", col, row) for (col, row) in top_sites] + [("B", col, row) for (col, row) in bot_sites]
    idx_map = {s: i for i, s in enumerate(ordered)}
    nq = len(ordered)
    gate_layers = (
        (2, tuple((idx_map[p], idx_map[q]) for p, q in g3)),
        (1, tuple((idx_map[p], idx_map[q]) for p, q in g2)),
        (0, tuple((idx_map[p], idx_map[q]) for p, q in g1)),
    )
    key_t = (bond_type, nq, idx_map[target[0]], idx_map[target[1]], gate_layers)
    return top_sites, bot_sites, target, idx_map, gate_layers, op_f, dh, hn, nq, key_t


def kron_bond_eval(rho_top, eps_top, rho_bot, eps_bot, O_f, eps_O, op_exact_norm=Decimal("0.75")):
    """Certified upper bound on Tr(O_exact (rho_top kron rho_bot))."""
    getcontext().rounding = ROUND_CEILING
    if rho_top is not None and rho_bot is not None:
        rho_full = np.kron(rho_top, rho_bot)
        nt, nb = rho_top.shape[0], rho_bot.shape[0]
        r1t = Decimal(nt).sqrt() * dec_fnorm_fast(rho_top)
        r1b = Decimal(nb).sqrt() * dec_fnorm_fast(rho_bot)
        rnd_kron = gamma_dec(2) * r1t * r1b + Decimal(nt * nb) * DEC_ETA
        eps_rho = eps_top * (r1b + eps_bot) + r1t * eps_bot + rnd_kron
    elif rho_top is not None:
        rho_full = rho_top
        eps_rho = eps_top
    else:
        rho_full = rho_bot
        eps_rho = eps_bot
    dim = rho_full.shape[0]
    val_f = float(np.sum(O_f * rho_full))
    val_d = Decimal.from_float(val_f)
    o_fn = dec_fnorm_fast(O_f)
    r_fn = dec_fnorm_fast(rho_full)
    rnd_tr = gamma_dec(dim * dim + 1) * o_fn * r_fn + Decimal(dim * dim) * DEC_ETA
    tot_err = op_exact_norm * eps_rho + eps_O * (Decimal(dim).sqrt() * r_fn + eps_rho) + rnd_tr
    return val_f, val_d + tot_err


def certify_strip(A_list, L=L_STRIP, K_L=K_LEFT, K_R=K_RIGHT, j_L=J_LEFT, j_R=J_RIGHT,
                  p18_num=P18_NUM, p18_den=P18_DEN, return_bonds=False):
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    sqrt_chi = Decimal(chi).sqrt()
    gam_chi = gamma_dec(chi)
    eta_mat = Decimal(chi * chi) * DEC_ETA

    u1, u2, u3, u_deltas, u_fnorms = verify_exact_gates(p18_num, p18_den)
    u_floats = (u1, u2, u3)
    hp_f, hm_f, dh_p, dh_m, hn_p, hn_m = make_twisted_ops()
    mu_r_decs, a_sq_decs, _, mu_col = certify_kraus_norms(A_list)
    L_ref, R_ref, norm2_Lref, norm1_Rref, fn_Lref, fn_Rref = compute_bulk_references(A_list)

    bdy_keep_L = min(L, K_L + 4)
    bdy_keep_R = max(0, L - K_R - 4)
    # Single streaming backward sweep R[L] -> R[0]
    R_cur = np.zeros((chi, chi), dtype=np.float64)
    R_cur[j_R, j_R] = 1.0
    eps_R_cur = DEC_0
    R_bdy = {}
    d_R = [None] * (L + 1)
    R_bdy[L] = (R_cur.copy(), eps_R_cur, DEC_1, DEC_1)

    for c in range(L - 1, -1, -1):
        for r in range(W - 1, -1, -1):
            R_cur, eps_R_cur = step_push_R(R_cur, eps_R_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat, sqrt_chi)
        R_cur, eps_R_cur = rescale_pow2(R_cur, eps_R_cur)
        if c <= bdy_keep_L or c >= bdy_keep_R or c == L // 2:
            R_bdy[c] = (R_cur.copy(), eps_R_cur, dec_fnorm_fast(R_cur), certified_nuclear_norm_sym(R_cur, eps_R_cur, chi, sqrt_chi))
        if K_L <= c <= L - K_R + 4:
            beta_hat = float(np.sum(L_ref * R_cur))
            if not (math.isfinite(beta_hat) and beta_hat > 0.0):
                raise RuntimeError(f"Non-positive bulk R overlap beta at c={c}: {beta_hat}")
            beta_d = Decimal.from_float(beta_hat)
            R_til = R_cur / beta_hat
            eps_R_til = eps_R_cur / beta_d + sqrt_chi * (DEC_U * dec_fnorm_fast(R_til) + eta_mat)
            diff_R = R_til - R_ref
            rnd_sub_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
            diff_R = 0.5 * (diff_R + diff_R.T)
            rnd_sym_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
            d_R[c] = sqrt_chi * (dec_fnorm_fast(diff_R) + rnd_sub_r + rnd_sym_r) + eps_R_til

    # Single streaming forward sweep L[0] -> L[L]
    L_cur = np.zeros((chi, chi), dtype=np.float64)
    L_cur[j_L, j_L] = 1.0
    eps_L_cur = DEC_0
    L_bdy = {}
    d_L = [None] * (L + 1)
    L_bdy[0] = (L_cur.copy(), eps_L_cur, DEC_1, DEC_1)

    for c in range(L):
        for r in range(W):
            L_cur, eps_L_cur = step_push_L(L_cur, eps_L_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat)
        L_cur, eps_L_cur = rescale_pow2(L_cur, eps_L_cur)
        c1 = c + 1
        if c1 <= bdy_keep_L or c1 >= bdy_keep_R:
            L_bdy[c1] = (L_cur.copy(), eps_L_cur, dec_fnorm_fast(L_cur), certified_spectral_norm_sym(L_cur, eps_L_cur, chi))
        if c1 == L // 2:
            n2L_mid = L_bdy[c1][3] if c1 in L_bdy else certified_spectral_norm_sym(L_cur, eps_L_cur, chi)
            z_lo_m, _, _ = certified_trace_inner(L_cur, R_bdy[c1][0], dec_fnorm_fast(L_cur), R_bdy[c1][2], chi)
            z_lo_m -= eps_L_cur * R_bdy[c1][3] + n2L_mid * R_bdy[c1][1]
            if z_lo_m <= DEC_0:
                raise RuntimeError(f"Midpoint partition function Z_lo <= 0: {z_lo_m}")
        if K_L - 4 <= c1 <= L - K_R:
            alpha_hat = float(np.sum(L_cur * R_ref))
            if not (math.isfinite(alpha_hat) and alpha_hat > 0.0):
                raise RuntimeError(f"Non-positive bulk L overlap alpha at c={c1}: {alpha_hat}")
            alpha_d = Decimal.from_float(alpha_hat)
            L_til = L_cur / alpha_hat
            eps_L_til = eps_L_cur / alpha_d + DEC_U * dec_fnorm_fast(L_til) + eta_mat
            diff_L = L_til - L_ref
            rnd_sub_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
            diff_L = 0.5 * (diff_L + diff_L.T)
            rnd_sym_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
            d_L[c1] = dec_fnorm_fast(diff_L) + rnd_sub_l + rnd_sym_l + eps_L_til

    tot_hi = DEC_0
    tot_f = 0.0
    bonds_out = []

    rdm_cache = {}
    op_cache = {}

    def get_single_strip_rdm(c_start, c_end, site_list):
        key = (c_start, c_end, tuple(site_list))
        cached = rdm_cache.get(key)
        if cached is not None:
            return cached
        Lm, eL, _, n2L = L_bdy[c_start]
        Rm, eR, _, n1R = R_bdy[c_end]
        rho, e_rho, _, _, _, _ = certified_rdm_mitm(
            Lm, Rm, eL, eR, n2L, n1R, c_start, c_end, site_list, A_list, mu_r_decs, a_sq_decs, mu_col
        )
        rdm_cache[key] = (rho, e_rho)
        return rho, e_rho

    def eval_bdy_bond(btype, arg):
        top_sites, bot_sites, target, idx_map, gate_layers, op_f, dh, hn, nq, op_key = active_cone_and_op(
            btype, arg, W, L, hp_f, hm_f, dh_p, dh_m, hn_p, hn_m, u_floats, u_deltas, u_fnorms
        )
        op_val = op_cache.get(op_key)
        if op_val is None:
            op_val = build_dressed_op(
                op_f, dh, hn, (idx_map[target[0]], idx_map[target[1]]), gate_layers, u_floats, u_deltas, u_fnorms, nq
            )
            op_cache[op_key] = op_val
        O_f, eps_O = op_val
        rho_t, eps_t = (None, DEC_0)
        if top_sites:
            cs, ce = min(s[0] for s in top_sites), max(s[0] for s in top_sites) + 1
            rho_t, eps_t = get_single_strip_rdm(cs, ce, top_sites)
        rho_b, eps_b = (None, DEC_0)
        if bot_sites:
            cs, ce = min(s[0] for s in bot_sites), max(s[0] for s in bot_sites) + 1
            rho_b, eps_b = get_single_strip_rdm(cs, ce, bot_sites)
        vf, vd = kron_bond_eval(rho_t, eps_t, rho_b, eps_b, O_f, eps_O)
        return vf, vd

    # 1. Boundary columns left (0..K_L-1) and right (L-K_R..L-1)
    # Note: for c == L-1, H, D, SD cross to tile+1 col 0 (no active gates, product of 1-site RDMs!)
    bdy_cols = list(range(0, min(K_L, L))) + [c for c in range(max(K_L, L - K_R), L)]
    for c in bdy_cols:
        for r in range(W - 1):
            vf, vd = eval_bdy_bond("V", (c, r))
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("V", c, r, vf, vd))
        vf, vd = eval_bdy_bond("SV", (c,))
        tot_f += vf; tot_hi += vd
        if return_bonds: bonds_out.append(("SV", c, W - 1, vf, vd))

        if c < L - 1:
            for r in range(W):
                vf, vd = eval_bdy_bond("H", (c, r))
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("H", c, r, vf, vd))
            for r in range(W - 1):
                vf, vd = eval_bdy_bond("D", (c, r))
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("D", c, r, vf, vd))
            vf, vd = eval_bdy_bond("SD", (c,))
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("SD", c, W - 1, vf, vd))
        else:
            # Crossing bonds between col L-1 (tile x) and col 0 (tile x+1): 0 active gates!
            for r in range(W):
                rL, eL_1 = get_single_strip_rdm(L - 1, L, [(L - 1, r)])
                rR, eR_1 = get_single_strip_rdm(0, 1, [(0, r)])
                vf, vd = kron_bond_eval(rL, eL_1, rR, eR_1, hp_f, dh_p)
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("HX", L - 1, r, vf, vd))
            for r in range(W - 1):
                r0, e0_1 = get_single_strip_rdm(0, 1, [(0, r)])
                r1, e1_1 = get_single_strip_rdm(L - 1, L, [(L - 1, r + 1)])
                vf, vd = kron_bond_eval(r0, e0_1, r1, e1_1, hp_f, dh_p)
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("DX", L - 1, r, vf, vd))
            r0, e0_1 = get_single_strip_rdm(0, 1, [(0, W - 1)])
            r1, e1_1 = get_single_strip_rdm(L - 1, L, [(L - 1, 0)])
            vf, vd = kron_bond_eval(r0, e0_1, r1, e1_1, hp_f, dh_p)
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("SDX", L - 1, W - 1, vf, vd))

    # 2. Bulk columns c in [K_L, L - K_R - 1] evaluated at bulk reference (L_ref, R_ref) + certified d_L/d_R shift
    bulk_cols = list(range(K_L, L - K_R))
    if bulk_cols:
        # Build canonical bulk operators (local cell c0..c0+3 mapped to 0..3)
        def ref_rdm(m_cols, sites):
            rho, e_mitm_1, z_hat_d, delta_u_ref, mitm_1, r_1ub = certified_rdm_mitm(
                L_ref, R_ref, DEC_0, DEC_0, norm2_Lref, norm1_Rref, 0, m_cols, sites, A_list, mu_r_decs, a_sq_decs, mu_col
            )
            dim_r = 1 << len(sites)
            rnd_z = gamma_dec(dim_r) * z_hat_d + Decimal(dim_r) * DEC_ETA
            rnd_d = DEC_U * r_1ub * Decimal(2) + Decimal(2 * dim_r * dim_r) * DEC_ETA
            return rho, mitm_1, z_hat_d, r_1ub, rnd_z, rnd_d, (mu_col ** m_cols)

        def bulk_col_shift(info_t, info_b, dL_1, dR_1, dL_2=None, dR_2=None):
            # Convert per-column boundary distance (dL, dR) on single strip(s) into ||rho_exact - rho_ref||_1
            def one_strip_err(info, dl, dr):
                rho, mitm_1, z_hat_d, r_1ub, rnd_z, rnd_d, mc = info
                d_env = mc * (dl * norm1_Rref + (norm2_Lref + dl) * dr)
                d_un = mitm_1 + d_env
                dZ = d_un + rnd_z
                zlo = z_hat_d - dZ
                if zlo <= DEC_0:
                    raise RuntimeError("Bulk column partition check failed")
                return rho, r_1ub, (d_un + dZ * r_1ub) / zlo + rnd_d
            rt, r1t, et = one_strip_err(info_t, dL_1, dR_1)
            if info_b is None:
                return et
            dl_b = dL_1 if dL_2 is None else dL_2
            dr_b = dR_1 if dR_2 is None else dR_2
            rb, r1b, eb = one_strip_err(info_b, dl_b, dr_b)
            return et * (r1b + eb) + r1t * eb + gamma_dec(2) * r1t * r1b + Decimal(rt.shape[0] * rb.shape[0]) * DEC_ETA

        # Precompute reference single-strip RDMs & dressed bulk operators
        # For bulk col c: window for seam 8q is (c-1..c+2) -> m=4 starting at c-1
        r_top4 = ref_rdm(4, [(0, W - 1), (1, W - 1), (2, W - 1), (3, W - 1)])
        r_bot4 = ref_rdm(4, [(0, 0), (1, 0), (2, 0), (3, 0)])
        U8_gl = [
            (2, [(1, 5), (2, 6)]),
            (1, [(4, 1), (5, 2), (6, 3)]),
            (0, [(0, 4), (1, 5), (2, 6), (3, 7)]),
        ]
        # Build sum H8 = sv(1,5) + sd(2,5) + h(1,2) + bh(5,6)? Wait: BH(5,6) is b_1-b_2 which belongs to strip ABOVE!
        # DO NOT DOUBLE-COUNT row 0 horizontal bonds!
        # Row-0 horizontal bonds (c, 0)-(c+1, 0) live INSIDE strip 0 ("H", r=0)!!
        # Wait: let's check BOTH top-row and bot-row horizontal!
        # In the cell for strip 0: row r=0 is ("T", c, 0) [which IS the bottom row of strip 0 = b_c of LOWER seam!],
        # and row r=W-1 is ("T", c, W-1) [top row of strip 0 = a_c of UPPER seam!].
        # Wait: in our two-strip model, strip 0 has:
        #   - interior rows r=1..W-2 (untouched!)
        #   - row r=W-1: a_c of UPPER seam -> touched by gates on UPPER seam! So H(c, W-1) IS dressed by U8!
        #   - row r=0: b'_c of LOWER seam -> touched by gates on LOWER seam! Wait: in LOWER seam, row 0 IS identically situated as row 0 of strip 1! So H(c, 0) IS dressed by U8 on (5, 6)!
        # WAIT: BOTH H(c, W-1) and H(c, 0) belong to strip 0 (once each)!
        # H8 = SV(1,5) + SD(2,5) + H_top(1,2) + H_bot(5,6) sums:
        #   SV at upper seam of strip 0 -> 1 per col
        #   SD at upper seam of strip 0 -> 1 per col
        #   H(r=W-1) of strip 0 -> 1 per col
        #   H(r=0) of strip 0 -> 1 per col!! Total = 4 bonds per column — ZERO double counting!
        # Wait: verify! In lower seam, strip 0's r=0 is paired with strip -1's r=W-1; by translation invariance of the periodic tiling, the RDM of (b1, b2) at upper seam equals the RDM of ((c,0), (c+1,0)) at lower seam!
        O_sv, e_sv = build_dressed_op(hm_f, dh_m, hn_m, (1, 5), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_sd, e_sd = build_dressed_op(hp_f, dh_p, hn_p, (2, 5), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_ht, e_ht = build_dressed_op(hp_f, dh_p, hn_p, (1, 2), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_hb, e_hb = build_dressed_op(hp_f, dh_p, hn_p, (5, 6), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O8_sum = O_sv + O_sd + O_ht + O_hb
        e8_sum = e_sv + e_sd + e_ht + e_hb + Decimal(4) * DEC_U * dec_fnorm_fast(O8_sum) + Decimal(4 * 64) * DEC_ETA
        norm_H8 = Decimal("3.0") # 4 operators each of exact norm 3/4

        # Top-interior (r=W-2 <-> W-1) shifted by m=3 around c-1..c+1:
        r_t3_tv = ref_rdm(3, [(1, W - 2), (0, W - 1), (1, W - 1), (2, W - 1)])
        r_t3_td = ref_rdm(3, [(2, W - 2), (0, W - 1), (1, W - 1), (2, W - 1)])
        r_b3 = ref_rdm(3, [(0, 0), (1, 0), (2, 0)])
        U7t_gl = [(2, [(2, 5)]), (1, [(4, 2), (5, 3)]), (0, [(1, 4), (2, 5), (3, 6)])]
        O_tv, e_tv = build_dressed_op(hm_f, dh_m, hn_m, (0, 2), U7t_gl, u_floats, u_deltas, u_fnorms, 7)
        O_td, e_td = build_dressed_op(hp_f, dh_p, hn_p, (0, 2), U7t_gl, u_floats, u_deltas, u_fnorms, 7)

        # Bot-interior (r=0 <-> r=1): if W == 2, row 1 IS W-1, which IS touched by gates!
        # Check W >= 3 vs W == 2: in our submission W=8 >= 3, so r=1 and r=W-2 are distinct interior rows!
        if W < 3:
            raise RuntimeError("Bulk fast-path requires W >= 3 (use K_L + K_R == L for W=2)")
        r_t3 = ref_rdm(3, [(0, W - 1), (1, W - 1), (2, W - 1)])
        r_b3_bv = ref_rdm(3, [(0, 0), (1, 0), (2, 0), (1, 1)])
        r_b3_bd = ref_rdm(3, [(0, 0), (1, 0), (2, 0), (0, 1)]) # note: col shifted by +1 so bond (c+1,0)-(c,1) is q4->q6 in (c..c+2)!
        U7b_gl = [(2, [(1, 4)]), (1, [(3, 1), (4, 2)]), (0, [(0, 3), (1, 4), (2, 5)])]
        O_bv, e_bv = build_dressed_op(hm_f, dh_m, hn_m, (4, 6), U7b_gl, u_floats, u_deltas, u_fnorms, 7)
        O_bd, e_bd = build_dressed_op(hp_f, dh_p, hn_p, (4, 6), U7b_gl, u_floats, u_deltas, u_fnorms, 7)

        # Untouched interior bonds: H for r in 1..W-2, V and D for r in 1..W-3
        unch_specs = []
        for r in range(1, W - 1):
            info_u = ref_rdm(2, [(0, r), (1, r)])
            unch_specs.append((2, hp_f, dh_p, info_u, 0))
        for r in range(1, W - 2):
            info_v = ref_rdm(1, [(0, r), (0, r + 1)])
            unch_specs.append((1, hm_f, dh_m, info_v, 0))
            info_d = ref_rdm(2, [(1, r), (0, r + 1)])
            unch_specs.append((2, hp_f, dh_p, info_d, 0))

        # Evaluate float expectation & base operator error once on bulk reference RDMs
        rho8_ref = np.kron(r_top4[0], r_bot4[0])
        val8_f = float(np.sum(O8_sum * rho8_ref))
        dim8 = rho8_ref.shape[0]
        fn_r8 = dec_fnorm_fast(rho8_ref)
        rnd8_tr = gamma_dec(dim8 * dim8 + 1) * dec_fnorm_fast(O8_sum) * fn_r8 + Decimal(dim8 * dim8) * DEC_ETA
        base8_d = Decimal.from_float(val8_f) + e8_sum * (Decimal(dim8).sqrt() * fn_r8) + rnd8_tr

        rho_tv = np.kron(r_t3_tv[0], r_b3[0])
        rho_td = np.kron(r_t3_td[0], r_b3[0])
        rho_bv = np.kron(r_t3[0], r_b3_bv[0])
        rho_bd = np.kron(r_t3[0], r_b3_bd[0])

        def ref_base_7(rho7, O7, e7):
            vf = float(np.sum(O7 * rho7))
            fnr = dec_fnorm_fast(rho7)
            rt = gamma_dec(128 * 128 + 1) * dec_fnorm_fast(O7) * fnr + Decimal(128 * 128) * DEC_ETA
            sq128 = Decimal(128).sqrt()
            return vf, Decimal.from_float(vf) + e7 * sq128 * fnr + rt

        v_tv, b_tv = ref_base_7(rho_tv, O_tv, e_tv)
        v_td, b_td = ref_base_7(rho_td, O_td, e_td)
        v_bv, b_bv = ref_base_7(rho_bv, O_bv, e_bv)
        v_bd, b_bd = ref_base_7(rho_bd, O_bd, e_bd)

        unch_bases = []
        for m_u, op_u, dh_u, inf_u, off_u in unch_specs:
            rho_u = inf_u[0]
            vf = float(np.sum(op_u * rho_u))
            fnr = dec_fnorm_fast(rho_u)
            rt = gamma_dec(17) * dec_fnorm_fast(op_u) * fnr + Decimal(16) * DEC_ETA
            bd = Decimal.from_float(vf) + dh_u * DEC_2 * fnr + rt
            unch_bases.append((m_u, inf_u, vf, bd))

        n_bulk = len(bulk_cols)
        tot_f += n_bulk * (val8_f + v_tv + v_td + v_bv + v_bd + sum(x[2] for x in unch_bases))
        op_3q = Decimal("0.75")
        for c in bulk_cols:
            # 8q seam bonds cover cols [c-1, c+3) -> d_L[c-1], d_R[c+3]
            err8 = bulk_col_shift(r_top4, r_bot4, d_L[c - 1], d_R[c + 3])
            tot_hi += base8_d + (norm_H8 + e8_sum) * err8

            # Top interior tv & td: cols [c-1, c+2)
            etv = bulk_col_shift(r_t3_tv, r_b3, d_L[c - 1], d_R[c + 2])
            etd = bulk_col_shift(r_t3_td, r_b3, d_L[c - 1], d_R[c + 2])
            tot_hi += b_tv + (op_3q + e_tv) * etv + b_td + (op_3q + e_td) * etd

            # Bot interior bv: cols [c-1, c+2); bd: bond (c+1, 0)-(c, 1) has lower strip gates around c+1 so [c, c+3)!
            ebv = bulk_col_shift(r_t3, r_b3_bv, d_L[c - 1], d_R[c + 2])
            ebd = bulk_col_shift(r_t3, r_b3_bd, d_L[c], d_R[c + 3])
            tot_hi += b_bv + (op_3q + e_bv) * ebv + b_bd + (op_3q + e_bd) * ebd

            # Untouched interior
            for m_u, inf_u, _, bd_u in unch_bases:
                eu = bulk_col_shift(inf_u, None, d_L[c], d_R[c + m_u])
                tot_hi += bd_u + op_3q * eu

    denom_sites = Decimal(W * L)
    e_hi_dec = tot_hi / denom_sites
    return {
        "e_float": tot_f / (W * L),
        "e_hi_dec": e_hi_dec,
        "mu_col": mu_col,
        "bonds": bonds_out,
    }


def main():
    getcontext().rounding = ROUND_CEILING
    lo_str = verify_lower_bound()
    A_list = decode_and_refine_mps()
    res = certify_strip(A_list)
    e_hi = res["e_hi_dec"]
    # Format tight outward 8-decimal ceiling string (exact Fraction/Decimal representation accepted by physics_claim.py)
    hi_quant = e_hi.quantize(Decimal("0.00000001"), rounding=ROUND_CEILING)
    if hi_quant < e_hi:
        raise RuntimeError("Outward rounding direction violation")
    print(f"float_energy={res['e_float']:.10f} exact_hi={e_hi}")
    print(json.dumps({"interval": [lo_str, str(hi_quant)]}))


if __name__ == "__main__":
    main()
