"""Standalone integer-verified triangular Heisenberg lower bound."""
import os
for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
              "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS",
              "GOTO_NUM_THREADS", "OMP_THREAD_LIMIT"):
    os.environ[_name] = "1"
os.environ["OMP_DYNAMIC"] = "FALSE"
import sys
sys.dont_write_bytecode = True
import base64
import itertools
import json
import math
import resource
import time
import zlib
from collections import defaultdict
from fractions import Fraction

import numpy as np

N = 19
LOWER = "-0.574371"
LABELS = ((0, 1), (0, -1), (1, 0), (2, 0), (3, 1), (3, -1))
I64 = 1 << 63
F53 = 1 << 53
PAYLOAD = (
    b'c-m}QXOrT(w*4(!14TGgNw($ihz^)wg9F%vSC5QM#^lUze{%QqO!u7IA5NW-Y)Lz<y_U@5Kga2QefZD+{4f3k|G@wI'
    b'zkeWtkReI(|Ni+HqJtrxV;IQ5k0JOmL^CXnIQsJ``X7Xc5D6#<Nbc7VkB1l*F)T&#zt$r0P>N*{#c}knq2MWsXYe5V'
    b'YjrMoh$bnHfnQ6(U`Gy+G~V;qdmlp-1$gGyYw%<7KO^8DCK!M$&vCyG0KvxzNSfonUZVp0I2KaB4h}wS!Ou`E{mVS~'
    b'Pw)^)W4BOWBmC#$6r!jvAABs%AjBa0%Xtuf9Ev0%%YALg1_%E$5;*;z|0O@Sph))jF#<C_9ZLd^A-|dM4_+o1$LHbT'
    b'_u((6lMvB=><h-ZPtUVF&wZajpLS3PyNUjB9QwmP1_AJUXZmB~-~|X62qF2~U;q3s_3;8e4?|PmhJPOj=f-bW{x%Cz'
    b'fI-~vqzaDnaZZv$_?*mdPyaT6!kNjD)b9if-uO%eh?5MU9~OLg2p~Xx8~wEoiQUO_KPNsNftNuDd^7mdLpT!<py_W%'
    b'r9M~UA&(>Z!-UTqqX5Zr^!FL=GuLU3MI80JZ2tLQ{#Oq2JcWzuhY3Ljb3DzE;M?%m4m2(ziurNWkLOA9%c-Bk{O9wC'
    b'<-Th3>pUO(20>=IA7S7>otlC)4}M4a^F-{Y`*5AJe^UI*eLu#TKVIeW@Xtj3^u^EdkM%#xiemxC{Kky0b#S`iI{luF'
    b'U(W-U1Pt@jHt=a1pdt7TEWe#ckrYJyxA9+2N|6xHFh7p;;R^^T9#Y>-gW$_a-)Dk1AcYI_v#M|%l7G#7RR7--pOM2r'
    b'1%Jl#^GrO0tBU>^pCED^!*jpUg8W^CDGW(0P5&s`&kXoJ9&F2e;uB<9hX1}X`~t4P8^3b(bLZa{&<yuIRljlx2af;l'
    b'y|0u0HT>(KxM<lwxe9*+LyDvU%l(Br9}~FR08RZUw~x%=anh6Di|RAMND!nj`(x+Nbr2+37W_!D54@moG5khv{?EoV'
    b'z`#cTNTgpt$dkX2^K0YJpdpB>ocysf_u)7SBkGUPe^vqwA^jt>KevS}Ls36NA1sd(<(GSY@A~0?p8kf*pSylk2!~Va'
    b'PZRuuw2;S03-}*E9!#)+VgUFy{OM1~QMh%(Z%F>-1|E_>z=ip0kTed>UndP>k8>I^+>e8P<|yECjem!VUqJhF;`4=%'
    b'<OLk{r<VR$kor0C`2zV-1swct+3!OBKJg1@sm~(7XC;4>S+D`-LxB925J72tAO%7s0zdafpS8jNslGoM@niV&@lWD{'
    b'0g9x5o+l{1e~o`tD~BrseXmve^M%x(iQh%}S=|&z{_fU+DeT9AaADy3`@RtPwGhSe{P$vl@Rw;g_!Rqni?6-^HSuc;'
    b'z_8q3JAB08&&1c`A2GuQ|7~&bI15P*{AKZ{s{#7qBKFg#45CQ#uXR2Q`+I`@948t6i%9)>f%)u!f6Z{e>I`uJ{wRZA'
    b'Y=8|~)VDJD$`%^4MH2o*(og<LgC9)r%eL?1<Oe=|Bpqgs3}k-*<|pNYnCkLB@QnWCEes33kAERAN8>tUe-NF|5HlPm'
    b'9N$|e{RO2AV(1^^{O5_jVHE$To+#`i44OYo_@G!MCSTvV<5zQM1O5(wZ1CY!d?J=(zq7<I?8U+4Aom>;esw^M;{2bm'
    b'eG=5q#QQNr{x+Kmh$Z=xKTw}U@%O~n^Ph=<`8&n_(I~&SPGL5PzG;;|{=lt>r+%#TDP?euQ2_phRKL>l&%`e)KIt(_'
    b'LG*q6SNi>H{F86sPC@>W6@O4Z^<(0f4b%sZ=lS2s%6w-iH2lW1!S4=_a}sgn&lf)X8ja~L_?CXZ!0pF4^V>3#!PyGF'
    b'um6i!&{z%pWaXdXq;TJ-=$~Bble!|v(Bxk{?n8`xpZKmtXzUB>r>5aPoX7I;ccD;!@*XSY-x)*y>A+YMGQXI}XE_8L'
    b'fAIdG15@xv3+8`u6c&-xk7oO^GoUer0Dna1@1{y)6%Brn)Xx&-d4}fx5`-VD<Inh4oP!hL2F6g|#oZ@nunhAR8~7bE'
    b'FfFIiuLko~>7N}K0gnB_X+By4fZvMq4+Tp7m_WZz!v~V@N5lSloP$5%;){+mSTX%L=9d=0ZQ;9E|Lsr?b1(KsrF~Hd'
    b'iUSPzfu7VSIP-t7>bu1Zritt~xcCeuWGNO>)X$wif=^=R^g}Uy-2-soj~@RN{J$FH_nFTZKF}ht;qNPgUp(Ub4FB6W'
    b'nq;Zpl8O6+^Fg~{`9JqAzmLk`Vy6D$@Lx!Rl_GZ4-+cYIko+<GCC-Bt*iR0MeF^^3;(urjiAx{Re=F>7^aeYZr2n<}'
    b'FKxpkmZATW^MBT+f8TEWk?4O!4$f@E^3=bU{(2jCCHUjc;pgI*ypt^Z@72G~P0`=v+qcz!kt!@J*uS;Z54->M0Qr#+'
    b'>=(`bLDjyT#{7EuuW9lJ7N)Rjrr5ug=%1~>Pk(!x{M8#-oO0;D>`i`V<o9X%x7plR*Fyk{|G%#<{siU6{FiqA;+42O'
    b'Sjcey<>X&)f1m&2;J^DJgY$v^*W~ZpkpDjYWmZ5`*#DLeUsU+-Y3jS6OEI`RaLm8#`ZY~46pxsH)z>fCM`ATafq%XG'
    b'JDfCtBm@3k1;0-AWBR*GKO%xj7KHyI-`}n|{(j(d@n7|aO$O}0g8daO$RM8oTiyPN7Ni-#lmBwrm&dVKhv2WvgKzcm'
    b'_cZgl_%E{{P9*rRD~unS=C23X-!ku0+3*1Tm+Jg2-#+I5@1Ornrkm}0z8N03`~Un8!{WBZG4wzG@#p95@$jGjdHiR|'
    b'_b<cq6!iV!9{%Tl{v))^DD6u3n*dx+uB_DTJ=rogtE({TO(V>fDu;p9SkUY(t6j)_?p<-1v7DX}(QsIqB!@I;lG_;w'
    b'Sq%{!2xF-h+&hUfr8rFw=p*vH-XhV7ZC_acz`6veZf6WYdd;cF+R<<&3QADejRxwvla9Jgy=nLpkJiw&a6!}twlce0'
    b'x3vdMG8q*vwy7B*o$Ldv*(RXFJ?gqUiJyQRsSVI{*@5_^^BF0;9!(@C9&s}F+M0j^Sq39-E&TDH(+0+ErdOYZT4L^^'
    b'x>Aym0QWBU0dTi3aEJ><0AzoFl5%v3CSx7}%Tl_`h?GrKiaP_rA^Qh^m?dZwO<$jY8IU%btlISK=D2%gB<zXMrwiCh'
    b'z%HbQoj3wFXOTd@g+>4zS3PpQ@?@k8x_5OwduM<hx)bVp?*;$t6$JCuPR~N@rRW;d=o&_9vOrbT-5it$*z$O@kUU<<'
    b'@|Nmf>uCTg)eU<KpGg#-=JHU_WmbYdeC3qk!eO<FQ&FK~uR8|2=@>wb$Ky?2cMF2yYEWHwdm<{2EOS)evKf3_Jq`5{'
    b'`S^&FddY-ISJK`VkS`7?=+%?NG<VC1D<*Qg(^}2=Na8}3j#iA8;5oHzGnFXx;OI%tY3N!<AZKd?pr)rBaZn~MD6-B#'
    b'>?9uBXdxS7T_gXpfYS0rcbXos0EW7A0EUf=E3pX&>Mbt;0DV{@BZA4{`ZnH?xvZK{w}M;E9<%8Y+^vlj21p)J+K_bt'
    b'weR$n{e7dc)WuF%OXr(CF@M?>sEQ$lz%w%>v9F8>r6nRAK&39zkAwqE>SU9f+1kdrQO60wx3jL8<w@ykUOXg;6p4(!'
    b'*Cs<lEh4V(Y8(fzYXfT)?YL!UQNhXIers9ZHGq6|j{u^C>=a+=6JF2Agx;H71h5w&;~HC`?slp(P0p0}d2kPPTgoIH'
    b'H<2`iHDE0?3TLr!s7J5;Ha><v!SSFVc)VjJ^>W;dsdTcd!^v<`SZx&^`CEQA!wJ_tQYxRHgQKZEac$+FNP09!^^6yN'
    b'-(&Iv8<>ozk=$D8sIklp1#5RqE89f+0!>h$t<x&Ef{xgJ1AxvfPC_sck7oNyWhNmXJMp*%iSi(gE8tu~?y1qjF~5eH'
    b'u^7AH@SN9m$#+LmX7_yIM|eZ%8}ivs?-UtW@r9&ple#gXZ9YqeoS0gaq^xqkWeYdJ<gNvOC0K@QMyLfGy&(_aXnclx'
    b'eVDNGV`4;ZH^~j$!GvMlqP{7NvgB4DxAP-Firt1=JUV@75b{&?$<2Tn=^g#F^AAU`sOdbesQ>))1L#r#(%Az;&n|%1'
    b'AwX@Kn&1S;o>67swJ>Tl?qc%1KHP~2n}q&$%>l6RBv;CdHz1#cJFpHDj@*m~`TMP&i)oe7m;+DumH~%@MnO}OBLLRZ'
    b'4R6<kI(R(CU7T9%08C$U9@NU48LHB^J)kWoOud9{bZc}%dt8R&1K>6T$BlJyQapj)x@QUdjbd9jf#d<9yJA}C)Ra+3'
    b'<s4~e*Tu(ybqB@GzUC1(jTyE|H5}q?j2XHmtp>;Ye%R-%ygaHiBbiR7Uw~ZK(l{iRLMF6B)LoL~nHjVCh}qwTjw>d`'
    b'9O&qN90>K{j9l+v64!~;!I<olNBbOU0+3s#kfbUka2L@AHlaI**ZRH#f<JXLbqmTE>QP+1L)}j*3W8QFIYH7=Ip7q2'
    b'S^x-Q45Ps@ujcN#jL;`CEVC<aamkG@18_JMhot}H(_DGBIL__tbU<#W!qgv*33uOa=1AE~nz>aow(7XbrFE%C{q9I`'
    b'II;}rT91SC2(v)3J^84}dkX@PNjm^7&v<hvsQ{*S_>_I7FQvn+B|t*Q(z25cMq=Pw!YGrKaO$7(c{e}n!Amw@!hq4O'
    b'F3iV+La}09#C2DfYUKVZsR<Ak0h@V>?Cp5T1L}UQ0&0AkQHz-!!bx+vx$>dFpAJs}R|if9Z^+R)q{mAK#l3wR*u<;|'
    b'j=k#ufWvSMm~>_#?BLiE^zKz6k9!TDYE0vU18(Y0#M}KI>ODM0h`pg!;lpccFtguqcW%q=xId5M=XMfoUn5nZ7II}f'
    b'eQ+BXIv7N5FAeNno?X<mT#J#DYayYfW7Y=AjCTPtF<TggZNH4qhaN~yiLKz_{Yo>ZgxkpFTsz+nD=13P$zZ)$V9OA^'
    b'ZpF#ru@FgDOciOmRb5)ZBF;@vz7e>6Z{rMkW|v!1s}dYX%>Yi2(WnOX*Q%o8rkw;zHxjB^r-lWNq4pc<*SilIJJAgK'
    b'W+8}719Q@{uC7B;Rp_M(05`yWBz(C{hk_Y9CNU2B1&m-P2z$NAWVvW7gz(H~a5I@v`+9VnzMyIhS9h7oF~Eu>JyHp6'
    b'-=BHf*J?$1Ze^;l5AScVY?2m^Z~3*_(DsvK+Dz5%dzu7|*J|iW<a;k_a&#2b)_axUSG9Ta6+Z`<Tvj)=LqzOXN~#+@'
    b'b8&H7s@{wn!HffB+6QMw?5$_uf~Xog?i85{i1*)jTwwbeXv`!V7hUuW%CiuTQ6Zl4hbs5L?|Kp5zE9&Jek)4gaHUFi'
    b'`V>7u-xm+CGf!`{MVul6fTYzEoAtq|OPBG1{vaI;kPcv=Q%1$w5EL5^0f(=;BRf6L2KPAz1Ar0&pe89+Xl^HIa7g#|'
    b'aNn#b(!#UUx+K)<aGbiIffAcZQssQgsk=#`f*VUCDh=l4Hyo5aOdN<+Lp~?edwW=<#&OYKMKDQdhViM*n7Y+wZFeFM'
    b'>T0Ys$E=iI_*C|BnQoZeTSv=xk|KAB^9g%8m!_4Pe82$9v_YJ3Lds0e>A3BTqPUGMTj1~*t+C5Hbr84S2@LC<&i&RH'
    b'>bOliEV*7I89RXKctlrFF&4_2s~EGVpsPkxs?>W(7H@mUHQXrGRxYvu_$+n6EV38}9@i<V+tu|=ZZaARD&&Jf?}8cv'
    b')(`_-L$R`|U!o%zl7WelP3P>)xgQ0WqClDU`t|VrQE>))g#$xr{UYX~%R%uzxGUDu4)>pq(ly4W)?b(=nNG)XzK3~0'
    b's_v+aJz>y^l&Gm8=3Q9YL~M%FfnbplC0i}Akm)<HUdu2uD>JM2PR|YQQuz&F;R~XoDg(|o%_PRrflg(TRu1Qm&;{@&'
    b'ssNno2lYi?!We2R6bLna3_{C&=5%Zy7!Zlv7{D#7m>5ppNeg=P1?t`nugu#;_t2M&%E;qH!J$iilq}x{@UkeSg?>b='
    b'qv(THLCuIBsY+?@;dt!M;x2Bjw2C2P*8JpF<oXcHEC-v!fJrV6?y?_BQqWmc(>nJ$9AQL@w?U(LE7IP?tpO_5SOR{5'
    b'X?BxT%i!onMJkgWX`*=>qM-W}r5;xa`9o2$b_{jEy~L`|Fb2IJNLki!&oOh`?mM($$W!$(-J!nNQ<4`rqBq7-!xXVB'
    b'0xEr<BdJojk=q&?x$->i2VAd!8|Zr!Fv~SA?Rof|?y!=&UN0=R-5531(_k7$C1+WLx^Z0vz`;T5a@k>Cmzf25kO22d'
    b'2m>OJrgizEFPZIno5s+SdJ6s=qq}8k9OmPN8m|6r9*!Q#6e^NDmMABAjVgVE1uTMl+^(07Ht-Hzt(_wF*g3hY8<U6`'
    b'X4i)^xg%p|S9P3tK+6uO@(NGuF(%~#p_vteQ$h8pnlo=E-f)4n$P?aIxCsWo4iGAp!wI}(QMoEa)pZJ`L#3fZL0yk{'
    b'^4@F9z^$xJoLA8S><l)M!j!zQ7}V@8<~(Z!?(|3o7gl`xL2c@aldqx}e~i=0ar(rdHM}FqOx4Ksa!_*SDCpzEb@>!O'
    b'%yQ~_RQ3Q#cD1ERpC5pwt50}@T<{UPuAgqqR>DyTm2-JnsK7z8fX^!zDz0=EeYZ2pl?A<WO4e43b|1C2?oG>Xa*Nrm'
    b'`^Z42LQzQKlRJl$(E^zv{#1{KN-?-dzUQ#nPU0SxDPpry`!`lL177x4AMkM73H>^~r}Acftoqqg*B_(J5+4mrrF^+r'
    b'1k`5J7j$P>#esr7aP&@HOxx}uoC0^OiXO)sX2V1X3p-tdx|`kx0l+?Ix)02T<5ld4oD5hk9tR|SAqC^fXu#T{0~$-k'
    b'm0PTw4AoE47Be2qv%(HlXPEw?F}XhN7o>JFRV2Mn3vgfK%}Dve;s{<;!6+inPwFWZ`thhhE7H6?yB*>!Tr=?vvNoXm'
    b'A<3{lYIHI8Sk!25y;5ep9geY`l!W}rS{JdygpcEv$-*J5;D+3dYkGFILeFC7iZxSs9jt=UXy28|O_g`4Dpw`Q^-Gil'
    b'A1hT188HX%Vby`4#t#9~RHW-h4>$@|Pw;ldAf3;h1-(360KY*}?u-nNQ3*87Am$dJMhnaUmvbLb^Tr0Nr`L3LTaW^('
    b'+1z9SCv?>-=u<g(*d)18d&AkyW{crVj;C&7w-Y7iTU$)|R%PfmBLi1Cl_aWvOcwA76tqLJWo~w_w&U22>l_z5V1&kH'
    b'#QLKUzrpJBh~1c~A2GXV4^ZOT+hCW}n~Ga0U^(m_8~8wC3DE92q@_cI=bvUv89awnmm^<Q6?fa&2Di3pN~=sKXH=?<'
    b'Pl8Y2NCPN##B}R~xNdiZ6*F}W;gFF_0J0R;AK7Lsuw2Aci6jBrNH*MoB*t+?c~K!Idncr<y&j;#u{=NuUzT+CottId'
    b'9&SKR45t7ugj6E(9E){wY_a1#wFfP_v5%|^r3>sVrw_ql@mb8Y#RF~|PQm9y#l4E&R|SK9;GWWZWZ3Kqyemc8_Q+7V'
    b'$CC|rlZS?~ieQjg=P)9%SaO5SJxIqi{yz-|3UmVAyf}!(W*Z^1bZ&c-ne}ofrAh^>9LvO7NsW=u!d}NpT~A|oE~j;4'
    b'm)yEjnmf{pHa_5j$fyAs8sfA#<2~pEW_xA<sOwp_Zsh03JeDwR6_kxr6Ae1Wn0mPh6>!|9XKv+KoGQaprG)VrQ$U6-'
    b'M#%MXpwM0nnv~d1H?LxJdj%DHTSAhc;dXc1LL5dZ<_#r(1z@7P!U(*x+|pb#gFv-bUe&O$?<*Y)f)eEoP4P@_Dq*6%'
    b'W#}tD<a(jy^hX;Uj;$4j=BP*#XeR)ziCH>}1{@YRs?OfdYPvqD=Vutl9Y9s7n<ZtO<<2YIZ@2<NVT?ZAv>>jh4{Y?~'
    b'kOf7au(5|o`kt4w09w~Y7-vL(87Rz@>i2~|<c<6yZ&;^f2$3gA4I>0|!{iOwXyW-3s9QKfRM%_>R<2=!`_!~SlRidd'
    b'g?T0F%JrPYLYgkR4!O-qm9<~J6Gv)*->8M9%pTf+ro&TpQ)ey|y<iSlFHFjqye&@w(itdW95(8<*7n>Q!X(5F+Y3zS'
    b'NX%`v^pXv2E}dF!(>SV|OXTg1;?*qFyWx^DY#c_QXi|?r_lrTr1hDw>g#PwSlUrjv!sIOx2KHd3sK;h&;f<+tSPet2'
    b'8{A&`-i(SRV88JU;n&{CxGnOFR`k-n<LY%7*KFOx?&4YS-I~{vwWB{s0w-=?-D0beAlKUkmOSZO71?UI4D8e-tmXzO'
    b'9Ed$rW_V7-ZOVV%)$o3cnT1$rH)(nL6ryi+?z~w+0vCGPfnz5ha$DVY$%sXaoDexJXTz2gFJkicNMZ7(^srJ_Z$4p1'
    b'rqC}Cf*J`OVp{q(#T*C~ZCoeC7&K%pkNs9nL%$!IQ)XutHR7e?R&d&s=(=^WRbTRTClJ9Any#BE*SPfj`~4Bt0F8#C'
    b'`h3d;G}%85b<->rp~*($OQ(d9b3EQ=0k0e%-FH%bsawA9K|jqzL8seL;30M#%av970$A!?1eZs+06J#VccU}E|3ThR'
    b'>$=CFzI-=9$G6@)B4RzTS^Yd5*Q5dHD46jKVy`KCI}JB(Y>&$eSFhF{R_<7TYzfDmNCp;8ig^_pY2!|AhPQ{XuO1q~'
    b'eS}K&V@5}Kw;T6g<gF}SPku%RJCu%I*;~GCyOOcUFw0|;1~8KikJoiQMxIL>8pLhKR|>1jlmw4Cj?s8^M9M&08MiaH'
    b'#bsSVxXb9kUGw2XaGCYgR!px^&$uqbY^fq)5R5fxMOVz@PE;BgylU5OunG~dq!kn6-90F?;{lp<voGizM;Zp#N=jUN'
    b'$^+{0o}yL5A`)|Ph#UU(#<8JExCSo0=olPMt3JnB);Q2V9gyqrq(2n+9S^AXL_L)T2Xd3VY9S`IdV^!5_{P|1&Spfa'
    b'`VMZr>!_$~ER?OamvyP_vcRt{y20h5sOIHj0xvpp@ga@<CwbGgUJhLPrtMC<%ML~jXa?ejarclds=G_#GH(wjYj;Ut'
    b'dT}5O65~u_SdfIv3<H%E!cDfDb|*WJ4H|wPl$B98{PqK%@{9(L6Wf{Hma>PWrbT^p06{l<xM3Y`Wx;eV6WoHE%a6<L'
    b'b=F_RL33J305&$lZZeaYtZ4K_DYPvvQ@@!ZIM_v&ALQ-hGT*IQN(Hl~;-uzv?Frz{;y}wQ_0j#l&TpZ^7x#jG-=#ot'
    b'9w{RuOkAnDxyDqs_SnOxRe<CL*jIJCEaSMr=|tW%8g|WFnkV4}x+9J5+_2IBWKGb!iy1g~`G8&|amNE04wJWa-Hj3$'
    b'ea!N52|Cg>foHP~0F!oF%XIc(;IdjhU@vdnmRFiIsFvdxZX!F(7@!eIfha~K++wi2PGdSczR7Z%th=(m2?sbWL*p$h'
    b'u{fL@+?E~q3fxrBdq?tEku2wKbnXr-NuqcK@_F*EDUVm*Pu9;}sLxUxEq!Sgye+B6&}7;eAnU^5&R9Lyn2}m9m2R8a'
    b'9`nkL|3TiY<82YfB)Ll?sWuwmhIKuW{YIDs7SSHfZE(th%&=x*J{Btp4l^+|^~hCbcktG6xu8<uL>5>ha~hZx!#w(p'
    b'kmjLDfOR_%FI=B^(KP%Zl0u(_bzHT#Y7O1TCos=y4<Kl^wbYwS0+re^-<$OB5>D3T$(?NErz^gyc$ZG^Mfy+ejp5<U'
    b'2js0zvfK8#VGlY9;DR+4rR@qJUt)~`hr7I@@)~!;LcwNWD<QP7`siU<oYMPYJ-^Niz0@IAcXNOg8lh(gr-0Ky&C6*G'
    b'Y~ql`T#jRqq<CW_iJOdIvHb$-7*ouZrnfyPhOETUqP0Mk`G!wK=S^nVx-6hh5F^|)U$_E>Ru%wa%`2l;A7PO(kK!h0'
    b'C)c^$yyJ>FEsu-jfHhlsbH>J`fHzspFIY=-`@t>U(%;-NDL1;7c-PKcc{VKc+L%4xLpY_fuDJIr1R1)gaCSOigqHU3'
    b'g{-_X5+1Wok6nl5DbD*zF0w|YENq!zf^#P438o6K07g_+%fHNMa8WYz7u_k^+fLEmkSU|L?%(^7fKK_~6gf?(bkfu?'
    b'L*hb#sa0&2aR&D*j06?G6P)*IB!cr?2RZSb^|yR(N#)hW61Tup4uE2I5PWAqWWH3y+PltAm%4;)mQN+DQv4b&XG`VD'
    b'W9LW&ne%iuOi!oM?@|Oaq)rI{p_~{O`h%w%o%H>AX^Wt1xSff59EbK;#iv!@%O-tf!u|rVW-H(-wLmCrb&@^De6+8$'
    b'DJeau8*rTGPpI-3r19qTOz350Y}R$3F|vlLevmgnU-^KY0(J%Ma&XJ;;hyKm7azBIbIR6_G;|jQB$XC=OCq!y7Uskm'
    b'Ri|=}3>}EnM_LH2jFzvQ%9&HWdb$O-=aIMIOu8Dibe{MuIo}g@WveIX2W=JPWX8D7_EqS-(!mX`Bmu=a^wQe#UI<vM'
    b'?^e#^fV?f3;Nd^yjr#hS3ix&nF(X}V0vYo&%)6f__9255u*2by;Lp!vz^_1jK095?INjbS(ig-r&i_jlW6xU?IwyO3'
    b'zcW3D+??42xxI81P-c9GS=Bn2n{Jb1V5h+@xUijr3vUFn7iYeFj^<rVfpHM)WU4XfoZD)Mi)Gn|vW*G51x{<&?=}M='
    b'`XKXBfe1bp`IwaLFqTbICaO~U!}lJmn=2+an`mEK(V^kBC4CTRynJK}I>meedrBvRyMsKr>Aa?b-s$eKmTo~*8Q3v4'
    b'TCtD86$EaP-THNwrKl!oY#)kGbn<qq5;+e5U2k9LMnWuLMRZ>Z*6#TLi+W80&3-2f4dE@Jz0&7qM7oSo9276`Q3x-j'
    b'%q{CfXR$~Ee!4w-TfHL)jcFyFX+JPt7H7Ml{0&-5=liNk^iNqTySNP1LNrzdC;|l6Qk!So8hTiE2pJhVf`BDPI+g=8'
    b'C^e}3_*GnvN5yts((Zj6b}Jq<*^MTu#0s;aa8(*D-V(WkM@(iWFzmK0y%DsFopHM#k8W%ke+Kl&#1O-$)Lf{Xg_ofl'
    b'55DT%$e!FCezZLT9x6jzUOCN`)b|dGw5kJEd$t8zrDSE_T1J%ND7_XMh*7*v;x-t{PM`F+zR!_^o$r$yrqXW3oAC4d'
    b'3;v^vfQ%=aCd&;S+-j;9K(4MX?tLv;*}R9N53M>sTk#W?!utprIROX+v)IGQTHn|MF1Z&5N?r1#(pW;$qH;E3E_OpY'
    b'?=;j<yW|CTIej#lXDgs{erv&(u`@XKA^~KrFu2y$1T@CwY9J;lEP=SpA+c?;*vf_E4TWSBr%xphlrC{xKB_joZ`<-4'
    b'v+-SKH;E^YIK9n2?rw>ukT>V=0M(+P%pKDhSjGz~L*0v@_jJO5lv5k%4@wyTX6&V=@TZ=?T3+&?sF-D(a5vJ~l*M>Q'
    b'ZHldEE_?BV0}<{}F7tw}SJZ$`kpT9bs=8^dMp!_Rdn7f0?<yzkZ)t%<Oy|4xDlCm~RY18yRmz_3R&ui{M&0Yg&f;p5'
    b'GKA#ZZ>N}{MyI7BXsQDrP{Ul$50?%oARn1~=y+e)JvlE+h1@nwRZ3+$`1OOa+;N5hxW(xz3|1t<z(-eb4z2m%W5`}h'
    b'hY~|1S)DO-N{uL*>e?Z=NM8XCjPn5AYwKn273-DIz>-|4E+&JovE^BKc-BBsNM8K0+<FUoZMFxep)|!J2&MJ#&{{fM'
    b'XV(De`Odi#84?AfFy9DHevdn-Rq6#FI2Y<A)3<Sg2y13|-F1L>zhFOCyLs%`zku%ZV`_$)S>8}PV6M^ZKVm03nhFeP'
    b'q0IUsaogxxcIC@y5wOn;G}f0aPRn~m%eJG3fXKz&U5xNSS)VkJ$yYOgl$LR5z<~=c1zK}Thwhxr6Pe`w&LT{Qo5B<?'
    b'71c1fF5bcKII#NX^+O0fLO2gs-E8nNW(SJNbP3EB16&`=*h#SNp^(tOk8$@BZ5NkyQzNe+It6l4<Cdd+1_H}A7-b}1'
    b'he#=Bdq}M?N`=z<J77N!G2GunZ8C3YH!R-MSe?0>iW=&L(?&?Em$ke+OyRh^eS8*-rtl^eur|6#vi2C^u6a-o0KF&%'
    b'huC9~65@6N{co<*mvJko%0tZ?`VqI@EMxFm?Gog!8UtAWt8-7@*u@pAIc2O{(sv_Nc{a(-ZdExP`?g=B!>cRQ7kq8T'
    b'oHjR11)ufVZL`T+_Pjn+^E=tXG2MkoHkukEBhqG6KX+FH=1>#Cwfz8xOJoSRFsrT8^P^?lLg7WwVnvcDzZl?b`giCo'
    b'aZ@hK&jPTV;LbBsv`JVTkKxl+=zF%COoK+!32KZ9xOl2c9^>cEuJzI(pjO4;mjWpr8PEKbjD%;Gk83F)U)pPRD>i1}'
    b'Xv1nCxUOn0cC&EOR!T_CM!UFJSoz~_@7%f-grFgmn5x-z$ULj+bLU>7z^Mz<m}HK~;1Vnucsx%*bzbs^6SoPeXevQf'
    b's*5@sW;z~jt-FF?h0Qb8Rg0q$j-Q$z-*i#*P40zpJ2pU)ZBC4MCAGtz%mgrIVcw|Us=}O@ja{Y2g~a5A8@Z;y5g0$}'
    b'6)b3~IMTB+?sIdei+kE56MEmvLju_LGWdv_L{(FZK;4tDH^w{zR5#YZ6%gsLsuEtR>v{KuQdKG`=)+S~U5^@mt<nvj'
    b'L8Dq}0Xw7Az^U2tU3u$lN>YrlU1Qs^m!r+0)3Bd85>PSUSz3(+hh<=Tu_?x4osSzmAx&1u;M2EU6YmpW(5(w5nJ9MB'
    b'(uH*x#YzhtsD!#DH+*^;^shP2T~iLevgJIvKivks^rg|exD)WV*0L9kl{r4HNaV5A5+SKX_n>JJ1j=j<!4C%fnO5;q'
    b'!x_I1ji9AJH2mB+AgF7M$uMC-<F&WoGt*w-`snJx7u7T-3r_HptnLO_%hxGjAlh=iIMWu_P>$57A4-vZGjelx=|;@+'
    b'CplMEUX!S#Ki(^>&aSbYbUef{A!(+eYn!I4jB71my;~0eiP{oQGQ|Q$;=>!mV$oBduj{SUD4%=K-#KS0mq@9A>F?@L'
    b'pUfqm3CAwj)G3y(R)BQe&)>&UyWNUF^2Cj_<Zuhco5X%JykvbXB#>lE*}r6d!A_@V+AB07q17{TTH|sl&!+ORIXs%-'
    b'36O59r8`yYQ~mvj6#ZG;AlmaJ9U_je7}#GLD_z~TUT1N=Sk5Dnc%r7?lriBdk!rIx4N=shRx2D~<C)774KZFRG2T!G'
    b')B~-d9^SPq<_xjCeyJT$bBa$jo#?BKJ~?LH2I3AA@%5bW>S&>R%N;s7^ZoJ+ggTq2AHzH635@Jg)5#tK@r*bxql6q?'
    b'S4&%B{yugsG>Ep;id9O{ji)4CmQT1|!Y=R6sm%G+I{WYOd}%qwW6g7qwRV&V*H<US(4Z74Z$xhLR4LLD`4cg?xFqLl'
    b'MR$|n6{Lo8q}I+1?tGc=Bq({W7mllVy0z|}bOxM>c3enq!WdU>MJKG6vx?h&CzooN6&heF9V;P+_5^p*%=tjw>*qPA'
    b'^cQ4t&G+eMwcr3I%h($_G}bJT({A2Y8JF~83o3$pDx-Tox4jT@BWr=ux#8btSvW)MQoc_fj}46J3&G3joA+Y7#D1Q)'
    b'LsZBQkLX%v<a+zkeL9dpc?&ScRGP>7l5d6m)O)TmS+qPF<s5wZ^G!Cz3=7G4F*z@GYS;0qo72zf+sJH!VNH>r&H0M&'
    b'Ta>^b8fA3J$+7v$?3(l;Rz=by(K6Y1eD5|>yAqN|0_7gr@S+rtI+5BXy2;EWAY_d9c%i{Y<JMs9*cQ<=QUEZ|{WM#6'
    b'P4B|B{v0#6_Aa}%m)*XUO(%ErIYAT)lhC`WS38P%zeO_dQlc@{Q8~*Q>b7c#&5i02+B%7%WF%%+;lPYX$WW-9pcAR$'
    b'`F@|5A=FKALYTC=+a<2VC>)Vjvl2@wqusNY%F;D9-MT;g%MDzbSy`5L_lq=uBg`?6qqxS!g($ALJ=f?I2UB>NZgXN*'
    b'Cs9$3=lOb-3>DQ>-94-Gk;{<V2t%tUYf|)-u=!xpS<^NO+t(7wDbg`&4^lua-=O3s9d0Sl;c4b@Ms!=Y3l|++o?t{}'
    b'Zjkrabd!5D&1w-f9i74eHc<d!mLDZHGbxh>KbpZ?$$RhFc(?83_RHo9)-O?tOCAbB``#x0LV^#@6MpcyA=Ed!?m{6;'
    b'Jtf0(3v$0<JI$?PG+pZ)65%6}f2#So;!1;Y%mPD#TG8QJmr(mxTNlQ9%mCz2yqy|L;<{Oc5u!3N+D{gYwo>9$n;0(g'
    b'U769R5fpqWwQ!rm6y}}UWR=(?S^>&*LSr(jzUAdusuw2y2{j^_N4IHN@1ip16liCce4QlfciB%GFd_PRbA;R?*&_QE'
    b'BY>*itBD~OoyU8x?A0gp7<aDpkNY82AxTY}jzUqIZHf$W>oY_=`$TNvNhI`na<MN|kGcV`rS$C{@|Lgq98=|87#FrT'
    b'Q;xFyB4$PPb-BM7p73f8_bO3hchDLn>yvWTb?aQoEK2-(=4pf`9&_5Vw%U;x-9rt<@#fVgl6%?`oqF96N#<%4el~Wb'
    b'Q{MGp+|EMYozxpuwAXeumRKI*p+ch0tI@azl>BOuz&zHUU7$KmLeQSBmS!)Hn`?NuN4T9W)niMg9a2&&?k=8vpnSVQ'
    b'N>03UrG`qfRV?-=A>$UVkfu{VjWy{IFA95Su@yo_?}`=kC8=&3g{d&SRtL=dl@6Df)ubgCc5(s?`9|A;deP%HP9moc'
    b'3hiM=-&C&BG%AJM<un~#cHFx{86L9^U7r1kSGI=vdTYWOsM4R-{M2|_OdI{usdevk53q5`<m-}KjP1rL>SPdulovL('
    b'`;r>D6=gC-kQY>@#xgvl_FLkZ5AA9te+>PL&6nV-(?~<BaPhG>!$j&ms&&wwD=ylE>+a@kkLdw%Ij%WN3M<^@F+ZUi'
    b'c_t0+vv;+<y;OH@Mx0xqk%&6VF#MQ?#-0B09#1ZHRBZN(Y`BU{r{XB7T07atNXTXiTAoXWPCZD4pg9a5$b{8?6w2&9'
    b'<UTa}Y0|t;GRu&%TMjl!syMJ4y~Fv~l*#Qzk6T5M?~0*auTEV(YJ%cqe(o4bHZweQOD(7$ZHXG+#qnP2%)_a9aXIrR'
    b'!a&-Ez_xKbHM<#yDP4|2i;zk6a!S&T>FwU(8+<Dbc!-4H7gS^5`%H<yWX6pWp{O0@Aqnn|8|PWHZRaAO(n{vt-sDIu'
    b'9mP7i12xnlY;B9NaFx!>{81*BPyEgwDERXWt1Z`6uW2LQ%sIyHE|(c%K*zAD^{ZU+!$Y9#&s%fXT$RJiBxszI6A+Ow'
    b'6-ckklAFtw8Ia7}OTJ%jMb>${850gBDo9zo?Vr2#n+LmRWOysx!rgLyop`dt=fhLZYc=lVtfBQ}E<+Xyt{)zUR+CwX'
    b'wo98?#<SV&w&#rdtC;A<tLN2nS*@!=Ix!;Mr@W6{<x%T~RjaqtY|vqeaBn2qi&32kufpw`F@R-$R^MQWdse_`WnTx^'
    b's`oe=>FgsrC=Y3^2VBK8nUUtnv+UqjX6Rnc-1CLrHAI_^LGMd(2er<ltTGm2Bq)U>51eM*na{;fLp|KdxvqTZ6Xqxx'
    b'$Gvi2<lHJTf~bE?WIBoRs0uIPSz2*f`-<Fl&0%H`)1%tbL$c$SMg)wSfINp+9Eqx}sXy!O@=jym#eg1fnVMR4TeJ4_'
    b'(t8N?_$7OsK3dM=90TDfH&}ZKbHQZ`_1AP&+oj;1k5Wm@oosgj<BJ-%hndNu*dY`0IXZR@OfpS6+u?3iJTbXDeY*Gr'
    b'NN8n4P4-5he=8K2G}@)F>@8#?VaoLtlru>DcK_N(Lvo?c_3hF;EAr#kDyniXtBb7_rN)g+ZBM-8a`QHw!)?o9_S7uQ'
    b'b}y(-#7+beT|BSeWN1x`CdJ1lht5%c68FeD={_E-Lq_P+{vvcz2C^%q7N>`DSvD5;OKTd<-_6SM)a~)0d1fhQzv*2z'
    b'+;p*8XTAN6?XNph`MeVB$|=-~ii^<Nl!Y88rgzgCMP9gTBQadtuhxB(?2*mw4R9-~G~t8>pKc}IofL`6#;NWc>uSTJ'
    b'GB#BW=NBxqlIC+^6D|~2xP1V|er+5@%C3uRYSM$p)1)XQ=WR*$bJ3mld_C9orJ8$_M5!>F)QW|%FzC~LH|7u>t-@iE'
    b'U5QR`p1V$t%F<cQcx0-V{rjBvXZKOlruuiU4=#W`3d4;bCD|C2^@%==7d2)mg2bLUQU?77^&0gwwf;avK+q#2S1L2C'
    b'Tk2dWq08kdaa+DZtzprjm34bfwU)_LQ56=A7`sO|w}zrgcv;j-s56$cGlFtOv6k%&>T-Cxbk#|mV;C=g0m=8K0QVW|'
    b'VWjr7?M1VBPZ)<3!mSOR&=hOUvFG<Xi&=8_+zGux{RE99Ow^NYK=S3nuH*U3bz5+zy}i0=-=w;-?9Ir2yYe7pwUX2c'
    b'LS&=sLffbmEgAwWM|);Eo~vJ=L53M|1d?vInKaVsdt=SArtygF+w)Ats+PA7bO*E&nKi>gr!UFqO)UsJ{jS*lD0Jo*'
    b'CpsrF=~v4RwQ5(zJ)1S5VLa!X;>(_J?*3@j(?!}9EN#skT&p>viwU)7k&p5o0_8B7LuX-RHCT@_R2J-xOI_T(OvW}d'
    b'>WLV|MRu`#2)k;Ylydfp8EZveTaUN%5qqDBA^5zds`rfUC9x3{@AUZl(2c%}XDkREE?rLS5!M;S5M^994J{)?>dIC|'
    b'IZ->tJ1n=~3}u4m4oboEJK$(x;Y&olv>Gm7+?sd9<Y{Wi#kr7;q+CVsK0&7%+PiP2ZEBTia|s&GYb+S`c2;;cntfMH'
    b'mMY4~*!WH*Mz_N5edY*OsuKfpY%v1R6jrX;3bp0A_ZVbW$zmBiOYxYd=dO1WJx@CneP~YlFnBYlsY_VNq^X&xRWvw{'
    b'5;`=V;VBEIug3PAy|+8$wl&F#w}<+y7aNl|Aj;vPe#(t%QsoUHI3C|BG@A9Tw>6*hS-y5Yphqn!$RrzlB#mtqN^K^@'
    b'@^pS6OWM>G1f#V&;H>Bqbt9}4vHF_Exw<<`z{@30pnYXs=FS()m?HZ^iT36iHALtEfqa@(N^qTC6V37K(0RSw$!gu{'
    b'ZED@;eXfjGB-K^v@XV5@DVMr2jR+CzHAtts+3V(M6-#EMs+4C;|C}hgy>@=Zh)TmswyGU1Lu(JS5ox(02G%Afb)!cz'
    b'Ig3W_Nw=N_?dIdmo9)X&7`!&QJ8=lnp4Yz;YUJ@su;Tr|B00G(h2vO%GQIFJf@RO8n}=#Bvbi22UfB^cN5vhtBf{?1'
    b'1?u|LI2ppkXMw}l#&Ov^!$xzOxP}%ck{2oayureioS-6QgmaUawgJz{xJ@SNIRjZMA;qk2c|yq&g6&pL+MHY5V-}O@'
    b's61g!mI9K(RyYH=4UnRj^?Rm9ty5zN6My>u?;q))efM20cl`b(*OkpWMJHLE93RPLIQb+tIjU8Cowtn~t@xQ@T{#fq'
    b'QQd=$36AsUmb_281<ZZygfOw!RLv?MQLVgzgA*sLJ;7N?n=&|ft!1~=7V4&A+rZ92I=sIL*F>T#unW%JMg%`64K@s4'
    b'oRXV!JjqSKePUgT%TnFTK02l9Ar<AaucjwhgQhxDxAbcv$TJG_$|XhK=G=v3oOil>ZCB%S^YqxE{bFm?)}Z(no)6sg'
    b'tdphlAyno)N{YW&t~-M6p)p-Ry=`{olWS|qtlTt5A><u_cd<iM_s-v$*4wL~_=?}C?|LVpx%*rMO(tr)s9^r?rg8Nx'
    b'8>Q*8wl-6!rQIr>(a@Q>&0KC)g!`2S#9Vs8SD?SH&df=wDr_s)q%eM_sw(l?@Q|r<9gr`V<8C#6Ae_eYs(@*!u}v~i'
    b'E4pq!5ij)`bulxnPB<r<;OZMCK0&=++Q%k<iS3Eb&GPf^Eg=&5!<oM5@fXU4J&E2HTQ`uOh4}->&K@Al6`zzZNxcX`'
    b'sR~KR;b=WWkPY1b^HyP=+#Zo6E=q#gh@V6TRUR@g_QR+~;EhZBUgM^^*LS8>pBIK!v2mpQS8FF8_n}<*{f28eRDIYB'
    b'Q_fl+_7-l;Q}*8e(tO@)O=ZZ_Rt08t`>|;f6>pooFXIK=Oa|-uA``FHg8r|!uZvlHKAm8>e#lStxWd5(`8Z~J*7*g='
    b'`8(lGa48r$P%hukV=&K{mBY=~K)+@+)Et-VI%ck%l@)andQ^5^xpml?l3uP465M{AD}&D1JUi>Da2NZHYqXwl;+b`R'
    b'n&~bZE(%eV-DFH>F10<cgy^DrXun<D|F;A9mfv}1JdX^-NjYK6Tj$}+t+BZ-xsIesax)n^qiz?n^@%?|yIVC^0YKj8'
    b'W?{8;th*+gwklomdhNd$mt5bb7<0NJ1Mbso86=C)FJB*MEsS!8S7{`#SK)H3HS6Z1wWJILW;0?uyCS*L&$t@OZ{1B_'
    b'L-%{9QY0Hqc8+;X#|UmPVZ_?z&RV6KZ4gJsCe*kaJ)m0KwzcIEn#@=@p4M5M<TLlMn~<kkwwf+sVT{_x*ABRYyFm6t'
    b';$^P)b`AIcfiCsp<s-aI^a7h^v^~k2B?7=_A?t6K?+3Z%Cb;a6sa&-)G3)V$e@F@XP|hiHjO5l~lU*zi=VWq0I++EP'
    b'PVbYO>;b+|>si{6k;8angi1|pOxwN#x4aF<hmUfo+HJ&g2f1^3T$bkxZnDx9ux!YFkfC<f+_iJ#C7aUg$CkvnlutAd'
    b'dnvmRTE~4S=>Vl0u7XCFm#jm`Jdy`O>Vl$}Z~7zDE#X8C<@_z&POJ1$TI%t9Px1<S-h!?AfYhaxdo5;2nRZoMB}@)='
    b't8@D_ErL^AYoeKKJi`0<t{`0-J$vcERkKobqJ2_NM8$jR#HAb4scVSM=kDdo)pQ^FyH|HzYi_PX$ajspT-!g?bvm-5'
    b'yAfL#F?m?A%H-6YdJd+kUZ<|1<&=s#m5Z<lX|~@0)L}`j^I;_e?NEIf{8UxbmxXKnemh;S!H?Q_V0qUv?*IH*6dp`t'
    b'7OrzqW!Q~|1=A*rk*ITS<JsE`8snA<7MD?8CdaXh(92fqJ@3#aqUou91>7+!8Vv=_kX&51gvT&m0jRnc_jY_15^ED!'
    b'E{_u{!{kpjQRM8_N||)6tXm0>Cqkoq&8b^EKX)^hH-htI<^j$XI-ylrZ-U+^qV-PAN|js8mK-#s`c=wY!ZK2bmPDy@'
    b'awlG*Q60tDa3T#lyRq9cGY8GE923PBV}3Y9{*9TWBb_xHWglqSFz0l+NSJ&$6W27~HdS{j__twXXx-s%Uf9&^EJv2i'
    b'WA0tEb0Jpb@7A7Q$J@!(J!5C95xcr)-n(M6rl^@Dc1>aBMm<brL(GA{KzXVGwm6H`D7Dik5RrBp@iRXI7r|OB^_;rT'
    b'Ro5}6Tv}&Wz`G8oJcypJ!Eg8+wkJo|vs+isXs=l_&T>b9k=|E|U_RToO80CpwA$rxI~EbElAG?ipTX={ABLz-L>b8g'
    b'l@L<t8(e!X4<DDv%ruA5S;IujTcO|A>oaRyV~D#YPyn2)eS6y?x+tD~UTJPMS%cH?Bs0@#wF|~?m1=Z|#O08LR|z;f'
    b'rPY#}JMFaDr!U7x?;Rr78`UelXOUf#?u`HR|KGp!pmj5rB#(RfFlSnc_I?I3{d9P-31zR*=p1yE*@+xnr!&%*I!`vX'
    b'boEx5G8A`Btm7m<xyGSz5ozGi$)gyu$rOptuf{7b_AtsOPYW$oh_X!YUKK-$+j)j{;7IV^js4M~k1Z=lvTanX3ny1h'
    b'^wXC`lqSIazD@}mweqQKY;<IV0^Jt|-Qj6>-=zFw%hyfz9$wIk$0?l&*9&NloZ*#GFDh5-$WZJ6(hg?~={C$22VHjP'
    b'whiNkg`}{yK&AAmOQXXJ&d=sso<~y^b#p7EN7JL*1^jNam9%v>M&$ad!HUF1UN679XcpHym@J11U1@q`kHaDfYIcSN'
    b'r_gL`wUC+baTRt`d{^M}G|?*7HB76+mbU0XB|%jSvxQHrTO-U<Vk5(m20UEPW}|qk0xY&8PQ8X7k5y_%;k{a+UGja-'
    b'2xdwVZf)Cxi>==tvyD*Zk@flGzUzrnosO~0xI)+6M3yyRm(H5PW1MZzw~LxjUeSfYs<UN{E*-{)ApXvYQYt+cI%Cz>'
    b'H{3`EO*$-<ii_KRIh5u#Z*klSH9GQadNZoXwTHzL3!b62?{4iuyoBldHX@R7lluQQ-mC{*<oO<cEj}Vq3<-;XMo?Kq'
    b'Wl>O3^um=Lk;MgEU;E#gZ}OSnOr9GrTDrUFsycN}cZWi|2n-IR-We;=;7#GWH?}}7cXlV9V-AANM&AB$?Yokq6+&iO'
    b'Z*@3Gk3ZdKtmOORB`2!cj>x?;tY2r>;EB`cxlC1@xW&CUB#?`Oc95gY{~+YvD~}d)>59LRcGc%P3_yL5uKJVg+pD0_'
    b'bd#&AcV6F`Jrwwad-#SbYYV#q_4`2hDKueDj}`<S9X+Ap89V2`Rc&@2>>?5-*xPw%t?jmQu|DK}^O=vv^R4ypN{z9$'
    b'#X+;wTD`gszlic*s7O)ZcIb<|`$`Ud;~|ERhu&ybu?f<&pa*)mqlK!9`;4KaZvEx~FR;s%uIqq-Hj8f(Tq>UNZhy{5'
    b'es5mbh2BJwg;0Ey#`>JR0%C%m26s2b|Ju92(%bdpOO*(woLj4nDDwxPCaos!2ID?sT<pQwV<Gp^H1s1==*IVcJ(Txz'
    b'x0+MwzIM%BcDvI*XLMeIF*o`cj!Fh2^#on{YU`D4Vw1|>D%XRnTvHfD_-L?O{|5>FJ`^Zl*@cWC!*myJ;C_pUNW6~v'
    b't9q0q`{99|1(U#FZp$04I*XG2Wj-JAJDUt!r|N({PsEs<zl*phpH~y(>@`!}Ul`C(-e`;2IlgjBqx+z4Y__0&(f!uA'
    b'<58A+D!K@xYcd&FGAOL@5&62T2TC&+r67(U6!1%Yf%n0rKjyU}xZ&NSvXM*A6q`)Pjn-s`q7{ALjcCAPd2<jPN7I!h'
    b'A`{ANgq9(5=@gk!;pUE7@_A`7%RRx#YVm#|n6mYx)5ZQ#x3jSJb(|#ch&qh!B=+Q;=Lhts%1)Sy%6J*(`s&cOk_usP'
    b'Sp1wu9$E@m>bXz_1mh!@*zY$ReZ`_BLOfk*M}`{_qTom=3Hsl-ekN73+1juY&j{A$7O9aeL(`&o96rTa&T~#n`~4XC'
    b'Y2kxC9xQ}6cJ*GxI?pSZfV1T>qChMiweRpjy{R`-AD#(|!b*=ByCn?yte(v^>Ft}SE5aqQz0B~wSHD5l;7$4qoti#o'
    b'dXlPV`TWIC=QH^s1aT6_;&Jl2#3G>5?yc}{#0d@u==I<=raVC!?Hr9CzbfGWicnF%%h5$R_&%!^`=U}kCiP4(ed?VI'
    b'u<U)SHI~;h=**Gns;W39GYE(B5Yb;6FqSH~AG{l{ow+%Es=~;vv@h+!;a6;qr`QkAb&4<uujNQj_VOc$p3lz4&k@pI'
    b'R&lId(*!z&ufvkyBqM$s?+55&<rsuK_l{x>f#yWNb7y~0MebIe+C@s``VW8%=_4UZ#SQTFl+ed+J9!gr@t1=<^>}mV'
    b'd9X?^U?Sm%mn$qMr!p;<``>GJ*R@u%ziQcEpKkz=hS+@bbV=gMwY%%%`w4u)kXBh94k-)95rNJ|Q+IxBPX)g+!mf6J'
    b'ph4@1tb5r*-mLpW!gj756eY#A!;|Ae!f91ByPdq>(c{j3?>fA<7=|^>H={)#L*0h?Q&tzKHN9H_qKyDe=X%FTj_*mW'
    b'dDa)+Uza>oRMT1w*XF+<qt$hciu9m9aa(Ir^!KeZJ`PIaNf|IXYF%q9bz%r(_YeRxieV;<xJ7<7OKt6zxNHn$q}u{>'
    b's?L>G9#41Bzo3Bn_f3IJcJ^KHT<Pvs;qE9uz;hc~DeB}!yTR8`Pi<*!`rQUhd;Vsq7&)@<U~7){GKR-wbTkioht0mi'
    b'Pkk_NKKY-7)jP|E>!2A|xh@+Gi;G~a0V7U&7Ry(K8%vwVa=5L%*CUO5i;mEJ3V4QNu{G84o6WhmgtacA^NZ_b5#7X1'
    b'+8T65Iq?}&*4N*Zh6LUn;M?L&GT&vdTH%q4Te3R0CNhP`Xd~?+E$*na^K6_d7k0;pdnK*W%hm3%R9%|7Q`NkAe_Too'
    b'Zx9c@e{0{R#X>R4&&&CtTqbG5&$u6JxFR00`Cu71ea-Ui`zIclUX&C&?#K_2Q;ZOA{YQ4x?|ROi<%trOqT(4FV>BnA'
    b'piB-LkJs3o9!^Zu_U#y0HL#`HSk4A03dYj<Qe_+$P)47!Uk0Bt#01U$GVfl%kE!h;Iid8S(4>Xt`1MS>Q>JYTgtcPJ'
    b'8mD8uO=VeLT2#&;!(<yCmbEz@(&RfH9?#Hy54)*)O3H`x{p&r=33Y!iZ|E@GrKffGE?>4kqDckW0pIqP2bnQT3DEfZ'
    b'S`k+dUGGuyrTKb-lH>Ccct@vxGcVuA(w9Hh@O5owZc)5~jN&MQeY-S{^EtOj!S_*LIi@<)VlXpnS+d$Rz$rFz>zy9H'
    b'J%POuGhQj9PU1zAOHf`^jbOI&?}@}g<5A!7BO5QzjaNsjxm?mVY`=2^2_n>=?5~nGK7;2II>aa^Rqc`X_)qZuUB^~('
    b'4XKm;Nm{gKl}*bp9=1Cu(Wk-<XrxGSV)W<?p}`!*(&k~Viz}1I-A~&U=N_drQuBaVoy}jLLJ7MQ5~s$|_4duM^YT~g'
    b'sXbS+_FnbWH`%EVbfnL^#<1f(a%Z{cp_df3=@iKKrz??&X1$oXlT^#r9Ea-l>QzbRn8if;dg<(^Zc^DIe09Zi!)ROo'
    b'J{JD-QpT&kQ#YC75tYv}TDn{~L=QUt)<)mtSRWk+0QPuUUCg+s{y1i1Cd%RYe25qgB<k;kh&j6Bg$`WeNe~dKlmbyr'
    b'=xo7u?>yFC@?TFcsBH_3v}^CVOG<IvA4H#=+TH!;T&-U}NpDB4R>k~0%GKI@u=bB9XjmSU9iyQ=3-Kvw@(+G`>U+p$'
    b'NSg8+VQ+b%n#AGg7>e`6jW;k=6|!@+_H|jZB4hFF1#2$_@D@S+dsOJ3KPs&Ozl8Bqo1#|E-RrN^O)Xc4r<|UswJTwL'
    b'LA3>Qw}JGUGw2~J&-&37tyCtut}KS&fK3*YT5o=&z|Y40+N!alI>NeE2E;PAuD^^GE2eCAytF<go^D27I|)~#oS$Gd'
    b'$}rYt;JS6n$buk)aw2r^RG+Q4(Sd1kR83rRi!GcJgH?S|rHee&#r_wm#gj3^B;BRN@4#<3zb=Rom>{DsFzKYDvuJVg'
    b'q0%WiQXy=J$Ntb^M`-nFn^#fU8RuB;p5SN@1aY&~F1jjavb!dC#*|z)|M$fU>fh(Fthy<G_94@M&K+%2J~V3`CvVy9'
    b'%&Ld_W+SbOa^8^Jqqf~qUN^&oK5E1XfwV^zVP@TR_#F4`;SlsIJ0aiJy5daP-e*;5n#J;T`~Wn;7^Z@=oK;Wv47nrD'
    b'3zo`h#$08Z?H<mlx8>l9&u)Q)+VuJ(sek!Fuvoc9l`g$G8B_`sML({uOO@AZd%cWQeFdRr<Jfjp_K@9RZg?M;UaKS1'
    b'^UlMcq(%C3jaasUiQWBytz`DgUf|yP_rLDYT=)a|Bi<c)^-gZ-Le|QY^QOU?-GLKz(c3tv5v@vHh41DGC>0%A3WWKr'
    b'^$2#5!3LG-Aw#|V<(h{HTxJ!(nq0=7iMpjzTrRzhC#HliXqa+wy99m*#-;FpXgYcDS}YRbxAi!Y-tC&ELG{+!ZAS1b'
    b'N7DBM8=!JiDFmz^-8mJP6FHxedC~*!Ye|}j4|d+ii|3B$aj*)d1{cF$sD5Oy3G@*Fa^|_QPNElK@%z1b$UfiG9_V0G'
    b'qZ8i8E2#Ds8vfw>TvnIgtkJ65Eulxhguc^)ONs_|gpCNCG#T>|<}pjMo#`NN>pI;fLH;0qQ99Y!lgd?UM_VzM$jq5`'
    b')nk=dKd>XtQU`ZYEJh_@Po>M2ech*0LJhZH;AFp%)nY+votR5r?`s?QKr~q(A*J-@s69j0<90CUhcgOjP00XgKK$kz'
    b'J1j~}VPCw`w#_<er&K`QUBeJW=`)${zSCH*CFl6Z8Q1;bwyhS;;J&5z-P2;xVE2n^QtF3e1foj2hPXFQx;cZ0S<rug'
    b'M`r%D2Lk_f8n;J!cI-yK+cvzk$NhrVYcvr0_+xwC4oK+gp7p6PMwJ72CBwSkR<x?yvas%z8myaJEa;2%b(@t2p*tSv'
    b'Y5hs;j~i<gsThp+oXuR%9YdL0Q>+V6^UgO=pQkZ>Yor=t@FT|xf|29afK@&JHfF(lzT}M^bXR`}sdy3mI=Oxc9bYaA'
    b'Q+LZKW(Os<vc-FQMT~Q5RHCZ&Te&ejlm`2bzl5@&)~xo0%7y1Tz0tTDH|M3mULc^FK1hWrBOKKqF{(1ZT=^c;pBjw?'
    b'|3vxK`#n|8o02(Lvz`7M<8Xe^<F8ZJ0h;nuZ~l}jbT~}I6L#!k&*$5oYS5`Pa<2K^MLJwgIXP3U(Gk09Q`H{1RMO#~'
    b'FA}{<eN$%g&+KIL;GX-|({}T26zpc@<^jlSZ8BK3G5_2dPM5l<=qIDJA67fiaYu%<IGFa*Zmn`=_l;o1sW&kIt4?%T'
    b'Y-U7F3)(<NUId!Fe5JnJSh?fNXA+O0geL&i?WCkPS{&&Q!Pc%S{H&B7Cw+^Sut-Js?)GM`^6vNc##@#VmR_E=>4ZUN'
    b'jbE}+^9pn(0czI^he#VjVgxZdPF!|==D(EpO^6slj;d<I>K;$>TiiEJrrSX(pR1~5@$oyimG6h91{W5p1jv+k38T59'
    b'O4s!Ng6y9|ucj9-?8CrmedofbradET0H5HuUgGbK4z|4l?E4OnI{P~jkJ(G~u}O3fkn+%NmDjWSkjlx!>PbE)@Y8YL'
    b'TL-#IQ}exRyFH=|1$WAU<y}O4yeS5V^myF02_f~%d@{r6fitxM7k)0+KiO~X8-}{s-+d1&uD!jz?`ql73~_+IF6;Z&'
    b'{Rn@7#Kx9fgMc!s@s$syncMuvm0pam`Siwft(kQx58cI%Xu@o!iU0~ux}h7FLw6txXb(*B=9|uyRrmJkdiG|!B=Fbk'
    b'-r{c$njMt~a#mY_3<m|sGj-pwV?FFv^ScWY1~t586M~mzbj?z@hLYK1;>edrM7PKWIXr+AbQHr6c)QEB=y<-8i@^<T'
    b'FdMpAArlMG0Uzch?X}tSr}G1FXGa=~7bc18jd+3a1b&N@!)eBS_<&|FN@}fjLbvZ)Wj_S;A+&Fl=R0&$oG$3PMIO5c'
    b'sB?IaqnFuyYKJ*o8PAKZ`_|`V#vm2~Kn*G_95peh*9yvJ??#dyE!BINIy%`7&K$d`m72b#WzF@X{RU)cK7IH}F?pzu'
    b'(|}2j_sgv@#H-o7U#%LX-s*x`R|7JeFtMz5DT-s&DIQC>SFvuD9wbPll~gag7hBzLLx-LgwcBtFb&u%e3D6FPUY+sv'
    b'c>wF@*5gZ-4)gV<JJI4b3byLyOY5cA^Ej4jCMA`JN|~WChriQjgwm@0>g*?|)@)E4stg#qy0e50?_u}q^NE&{P1&f@'
    b'L}wz`8_B@H)B5LoWGgQU_4et4H*M>ec(+e7JH9*nkDDjE5*eI{qcgZJcNgOl`j?Q!9_NNuY?dJo^KG3z5i7FY_foR`'
    b'=@V)%zfiUC#~J3Ur<s7wc5*Pex)w}&x$Fkhi&a~QZyr(FwLUlBl-qj_Y;yPQR9aPw^iJf3#DzbnzRCRY&1xe9rjU{Q'
    b'{_6ZrTDGtb-rb!@b4-=zLee<7NEuvaFx?I?^l7>3t+~S0@9Y%xmyg<Ot^lta6!N3S9Nlgg7u60^)uYcX3W;s8w-(BW'
    b'tq%ZQMJd-Z!vd9Y`X!dEW`Qj>8#dl*jK6}ab+_|%rohgO=6Rx$;CFpdzF*#?1rY3uiimJN`^-8RIF{U#wCvzzkL<oh'
    b's8r5Xs{O^isv?sKSR+AGr&y-O70tKiQ@ijXll_`vad-^)X~(z^f}al6IcRf>QY&aYMg>qNx1|SAH*WVr&Znc%AUK5#'
    b'Hm_aCGNdi0mD@?7$CaX1w$O29FTT1PsJ4j^<)D-*jhh{6OTx`|r+0@bG?X$<NKTSmY&<#*v`RIZ%=8C^Hb(8quM9$O'
    b'8*hA`n=yuE*=K>}e7Ck90NdFP46Q+Nt~^V+MF><EAj|K!)He@1eq{}PgSb3_(QNhw7ic}{cw+4Bmu8(9rO5lb9qaB;'
    b'=$gB4_s!Mq$$8zilh0^#dX=`O0*LeW0Zhe{9;EE#ACUcXvOpiDGv{BN;~joiux9O1eUz9snE-nn!jc9<>U63Mhr(!>'
    b'=!enb$Ij}~_=Kse4p-7&Nt<(qOBID`qw0KtH~E63;P-K>CO#B?!yQ{6KabqX3x^b|^HJQfR$)Ur<1uY?&0h23MD(JF'
    b'+{4{!B26*vHoT?}4(~np4xCoR1r8bRLj6?tNO(>vTXO#sw8lzGpz=LDp>D1&0H0hx?1L!ljwAhGe#PF)#X5EBhnDax'
    b'hQej!(%c;{>SPzLY15A$$?KZ}fbp==o*~d)NNHm-B|v_!+>B|fziu2$F=V_CJ+a8HM#;PxG^AA99>ZWp8$8ZA^7xRX'
    b'!RcHqWT+A9?el0%W7UIqlbo>!mc}{!R5zv@2&b-PlBeT&H_8Kq>=gwfIHS>dnuvi9>%4NT?&D51cpyn$B4GMTv!4z1'
    b')8F^obUPy7o)SM6F*q1Oj4)9wq8&#EoopR|M=PMj8Pc1#=CF)T7^Y56nDHANSzF#Om}Pze7hLyr7|US%B^_~4D_VW2'
    b')e_J=8nkX-Hp^HJD{fYCf9Cyqd*d?Uz(>MXeWak5QbgJVD_m&!5h8k6_}$^pxGd+l@|Ii9?w3lh!XoT;>;J?h*<wzq'
    b'9dz=_Vch5!20hf-+F`ivth)P2ECZ}MRh!pz01}j0{AyQqlf1*l=m4(}-Xf_-$jH-T%bxg9*@UlcDYKV9NLGZV*5^V('
    b'D$N9UZ!I3Zi!yJ^(SL&X?@a{!^c9YW8rmz(fu?|8vs7J>We`mI40%2)j2lT)gK7B+nI)z_ey26AEoK<ub9a*}5w$8E'
    b'>C_UHN@sJVz!fq)(-quZ9rG~XW@Ch2cfvS?#okAs4X0-Tu_+d~RENrbsG|IYY3+_<wYivWR%!*>5yKZK=BKrmoCF+s'
    b'4tMN}v*WbDzhG5dD??yjo^e#!yU#zVE-t1-l?1?hdrY_ue}wBr6s^~?k@t}4Wnh8>=T+<|{>|q*h2013bSI|YQC0ie'
    b'g4Tqf!T6UXPWvz$wx$DPp*5Ga$MoGSez?x;Z`gVn$;t>E?T*=M&>#P5aD~V{cZJyuRcYVhFEL}k<<Bj;eY=NTo7~ap'
    b'l39-Ps`y1InKsjI|Lt{D<{FbfL>v;+<8>*ckzy&k91T3*SwQG(PWi?MWU5kCn~xl?@m%wPS#*d2IpImahEs<f2|pi~'
    b'W;Z5Qen!TNbJh^Rz%y4+WVG6H4===tt1cuHcu$nx$9E}qwKQ?@xQRCVMl$T`+VP=oo#852Z-d23_QP4V+PO4q$f-f$'
    b'Dr{GJJ145O58f>DO3I}(t`en+Pq(&DvbO`w8@pWaey(dau+W%y5ie%Gdp5MPIRMuyd;m@^Y<2ONdrvi;wLCJ{BCOH6'
    b't=R7q3*YI)b!t6U+ueM(_b@ajBp(wndsggdr?!WiCH8ZEp*(4&W1;7%)*4<_VbI2wVJPB)&T0`FN}n939qzB_CI7vD'
    b'Yt_~V?di{FvhfR=I&Q)JEx$JzDY4gn-~sM=m2mFjI&=wh)cSPVkGQs{7R8$`)el7~-oUtCvySCi+lS=k<j_5rribU4'
    b'UZ9{BlapJH`+fPOqN2h%-mBU9MjsztDR`Z&4_WvG%C@<<Q(G!LL)8m|heZFpJ?4<0(;M#asK>WiTM?vcN^F_MZVs9|'
    b'ybO^_S_~oR{qUat3GCM2voC7}Nncj(Y}_PXZ))zBPj!hU;?Z_{9>?uprRd*53oQ+8tZ~e;+CyM^^>6>GHK%Wk8N6>T'
    b'sZL_yXaWkyZ8P{$L%x|zV2e-mtAii(-zqhF)~8{u*J34Y)^o*N4(kZ|c5rkL`r18<X&|l69-_t*o34<SyNrE(4_;_*'
    b'v2I(j#_V}9DabuEe7*kThQC3CY2=e|)T&VAbLxou?bhKhiM*)|tK}dTyBXHQ?=_jeD-$BxLa(w~m}Kw%jb@W{bF2Cl'
    b'|Ngnw=q&e4V7}jcHZA#mf1R>M{wRpvz<XYeb2Ie92bFim9+Q!S&ZUZ69qDm9tA<}rS3<_E^!nAK9nJ0)8;cQCQnZgm'
    b'R)=dWJ}Tq#N6oq~v>Q!@)qFcPN<eazWN}wJrYw)rZ+csg4oR>Zr}-n>D_BK-yfib|tgMMDeqLdDd3-eOL(9HMowUpd'
    b'eD|Oe)D231l4;iauFGpSbO1)kZgq~ag}W_$*Mp@4BN1wD%e=J=f%WdPSZ^TNzxpz~BCuC?fK^siY!}zh9e?hE#4_a)'
    b'5{CKJxBTqR$uWKYC1NKl<y{{Qch<f)>9r7ke5TPY*#5^4fA-Wm#%{cYo0a2A7ST(SvC}LxVzVFIytNW$H&Jhc+>lIG'
    b'$J)HPDRCor2bG@3<BHAFSI+{c9k>IUkkYNcY9;%<lAmJ7yVo21j`sVTZe@r{Wp04JDJu>L)xFT)&Z}2ym*JYXrX_L<'
    b'9df7|ezxmeo(!a@do+HMk(?V8$Y#OgwC1n_cuoZrT1n#MB;01xk-0J72nK_%J@1fe$d}?zIW$LbNsnx(tA#AOwnBN_'
    b'oQYHAi<HW@AN*_&CB62%s}RDO%Y(Y1Z&TBJ4;G!v`{*0LTsgrf+7uYFHr~vC-kSv#{+!)L(CItDDk@r9gP?SJnull@'
    b'pQyp2qFLF?a5MQ8pKq4`F>6MXS@zea0e#tN*mlfZfoGS;3{rT{K-<)_AzZj*y(zO0dJjv@&9=aYaO<7@g8uud&MKVV'
    b'$^2ojFCJ=eCw03EuMM3mtM&L)P3*bUR}i&^?HPZDMR|a4CMV{vThG{J)JqmDNj&FgexO%De_t;xFgmDK1NX4q)JNv<'
    b'H52b0X_=VkQlDu)ftjXYb>_A@HEaGMs5Q##CVcbxb$8nDjjG^C<#t=pr!V>qnX#LD)Ir`P%h`Jg7AKu)w2vQ#vy+|K'
    b'S9o~a-ScqiP6|uH5LOXR==iIGjt0cZ#OipQ^5f#zYb(oXRU7U_32_%$+gkFY_hkc0Pa5x^xstoG^4IZkZoQJOyJ{Hy'
    b'(d<RmJsL!(QMLwNXFJ0$Ei>wKV^<t>BvT)_2C2>P1LWSer99w#j&3u((-hUG?E|&w){}aM69<jCuFtJK>Tu9Mk^g6-'
    b'gBi(exAU5^Z-}h4fZbNu`gFN8aucF>anSlEh-VO1%RTIa61$&=PlsW{tO@H06d#QY7v^TSZdJ<^P>s<=Nej<ev9Yza'
    b'*6ae+q0l@MgYW18AtJx8-ARYTp1<_w6=-@$Tp<pS*0B$?8~e_)Ey|%RTDz{hyE4WTdx=%MyV%07YIIwTXGJUCLk4b}'
    b'G0ku0F|uvxo3#Rk9cZ|nfs9<9?LFB9_<&~g0Uhs<&|_s8V^+33FL^5r)sE~kKyIztrMkc97l`aq6PN|8X*Skc7*rQW'
    b'vyojV`rviNxTXb7m)NK}sfP3;8EEB^S1swJ<UQfyOkPUei*|y*L+%}Kyj0mrcBzA(#upT4+t=ky(R%vrC$#j@gS|HM'
    b';;s#_mn_uB&F1HPfX_9&I7fN?EBp3gGy+;rV-nY{+g=aUCdG#-LwfwEd;613pL(O8lHZ#?alk&CxOv|)k77?OugkzW'
    b'6r6obG`PA!sT$QDf6wXx>=)za8sfI!Br#5parem~Crkq0Rg-#Bl_SyQGJBNLXY44n8k6I5+y3kX*)*07&{scw66@Eq'
    b'ptXG`&4r1F_pqps-pA$Q^gUIJm`ytz19lkT?sNk3PEd>o%0~z+Pb$9x1{vFE|8WnKL5|6bBNY_KiE3SzYcSp28p3&e'
    b'7%F{n(mywDLrj;=UU}m0cIV@6x=Jz;IV-=aTRh=io>R!zQk;fks>!&7=qWkY(8^}iwmR3wb-C!Rdpus&i0h>qmJXv-'
    b'CH+mR<sEUp;RP<cEsdkd9A6E|x6AHm5dhcG^PkB7qdp^%U1d+IF4M!Fd@3I{`%Tjqd2i6e;K>OpDdp<sG~G<G&Mmb%'
    b'=0!d>_9n+j*ALkp)KjsGC9fo>@7kG}5HGvDM&7Q@4sAldjb>5=ugg$lvvcKWQ48x6dX>2A!?V(Q=5a$e_44zZ<mHih'
    b'NqisAo)`wd6||@1vIU`#F_M$vA=LC?JNHJQsX-A#Jf=R`u77^ieptFo{x6g&ZTbPgm2j;w*(&S}EPR85%b$)3ddIBD'
    b'{o3&E?mC(l2E*xS)bq%0D{nV+t7%caW(Ho&@4BbZc=_~r(69UAoKT;49$M=yN_3uO^5!(<Mx^$s(Nb32pxVw&acy&!'
    b'B28cjZV=)`M7FD}HLi=5M?^CH$87#%-(_gIgrtgk^N%|NZ?Acy+OO%y`b=7X|Ko<gDNrXWcLSsje)GkJ^NO(Hv}?R#'
    b'y|2RL_}=ti@u?cw5;b{@acRI0L^{4e61$ivMkbeOf760iQ^zvA2?O47fBt+fPt(R|Mx;QQw#tfD%cDju!_vSf8<knd'
    b'f!Dh;yjd~vm+gP=<!~F9Y8R9RpZO{pW5muKd9_W;bDj-$WAmUo6sr&mzaOQ<KQJWlTCDfgd;bNz_J_)6$lPDek0=Li'
    b'K~byCNBw9N%RFBpGW6mq0ba;aWqG5@^~UsGx;^9m9Ky{LBFn$(Qt#G@V4F;KlZ34ay`nx{Qh5JX()xES@tvqS-njdN'
    b'@p;rLH}I0S;2ntj>U@l^W~J`RaXW{3({6#;b_ldKC#-cCsqo!8wjL3(j1JiI{#p>1A;OND{dKirK_6<;?Ggpn)c^Ja'
    b'@oz<7j#B=82V_otE9H+m?95w_S2(%#-s*Sn8S`>BWlk@dvI`|yPZs;y)P|&LC*fES>QRH8@=}g*wroAU>HYB|s&b^N'
    b'F1Y6<@zA<1p`p6YAKf*<&Lrd6zXy8T_iuw)sd*DHzCBJS18-Nw+P$b?CR~p*U+<W`o_6^)ty6kLB4Img|HtaTqX*iR'
    b'Bb>J>r@T9s0uji2`H^wZLrL)JNLRxcW!zD-+kM`Kfo!+R<XZpoN$U)kP1@3NbI~<xyW7=D04==7A>HVtgl_Jja8ufS'
    b'@u>T%s-4!dBX7d0J}+p!PJ7aM)7DGBU>Tgre0w^h!JN9jxbJ*J4aY;twz{JPsHUKuRdr5o-0T0C{fBQt7q;UWe0#*b'
    b'Y+bK(?Z!>Kwm2)vpEAc>H%6-u*DGsm*Y!T&u-CZY7Sw|3^29kwrTb3eDxFEsA9LFDDe#~&<-Xea_<W%K;&pFC+vws<'
    b'U-eOKiFXWbcP?+YWgvZ!y^Y{Z(^@p3lI#95Els20(y@cikNywEOvLw^Dm+1+Z`^CAst{7|*JDytKt6zlNRNXBETPY$'
    b'(x{L-ayDA(Tkf;}`q$@b4ExYJ7pi_eeGV7(!_?(#oG2jW<PjHOQgm)f{|tPF1y6skdwYv-)8;$a9_YxaHzn+{YHhDI'
    b'``tA)q-hH^bKQ65FE2(I`yr%_xi{j2E#kb<mlsJD2z@TqW!;$B|E%jDHe-nVv2VXSUh*b^@Ma8HV}5faV^N!|puEQ|'
    b'^9c4s_i+mjG4;IVc3Yy5s$rb=$~BccFopHF3*5Gi5%HEj+l^g0l+Koawknli|9U)@zErnsBl!t>p+1?;H&?Xk9YSVm'
    b'^nqq?T|ieOva`+6cr&l!c5M;}to(>XU+-J8?Og2AYBE`Gl%v_V^P?e~+vjYVpU_JIw^3*+-QCU_geRMYQFeC~0=3>C'
    b'=BfAlE$H;uMg@@g=6%e)U|RjQ*Vn4QTh%19!&F5tz*kG@(>eQ>^sF(L67!jym-ZB%@WtxJu|mhXRp@)5RZwwbOXeCU'
    b'=g%k)Z^KIMGO|h?fEzzcPcJ}9jQ7vF{;8EY^GYa9#2xNAo5<Jg@z(#bmsn`iG`Ow3NWzt;FLIH*#2=%8Q$TEx3;gWS'
    b'P?q8nXpDE)M%w}b=4XS=!5=B+V%tGpIQfD<hWG-##U#{zPF>aFL2s-70zK@7xB6wfP+yfC$Y;~#^&D$Eu@ickMW^6x'
    b'8h#j+z9a|6V2)9%P5j5|zrmrEn$v)JH)Nsw8qWICC@+(n_Kyg`OapNr(f0BfQ^VcUsMB{^s8*HDwqXW3i?Tve+Kuv6'
    b'?^w;UT5XJe0Kl}8iCcYEW5hwA7jHHcYX6Yt!-zNZ?rBlxBe+sS+jMb1_ELE$?$(ma!uwQsnydACAJxxZ_vl7`n*m2o'
    b'LFIR0_LdfZnces|5<edVwWoh1O!Xeq_2oT2pVPcXuEq<!Gx%ZnWhL&*PsH7w=evV#EBoNyHoa%p9{gvpzt;c+*2+*O'
    b'#9!X&9e|!@`geP%*KzpGPj&uerFrK)_PIdZYjM*UAKk&^2VN=xmi`&-4{p5$VLLr+yovT`CgCKz<6QYYPQUD#oLhF&'
    b')(ELJQQQ`D42}&*5t_5CL%`$A0K<AZ2h!?x0glJC)E^UvA?Ivv5uz!}Vo9<NnJA6g5qTDI^8*La6Q-3F*Q)+w#GfRG'
    b'dkcGa=$)F_`3nr%R~p=@yPegTCVM2?%Km&2YM(1!I8E_tZaR%LpYHY$Jg82;$Z2Jb(Kqs*cBY<E0`D-H)m~ou&=2^y'
    b'{>r<3VEuHT29(|vDv@?;8cWpS`5z<xWCWPYV}JLFDdvd(1fZIhpL65d&F!};`IF7~#|NHEJo#x7T=SA)T;r@QuxRZs'
    b'#(xI;+ey3gM-D@2wX1cVTf6(v;?hyv58zyn*AJ^m8dF~0gXE7viOS{G1Ha?#u{$4YvHI6&_`l<))8>1N*Sj=qGs|Pm'
    b'>v8{i=I<FL!^*nms?wC83p~C4?+_gSx3}f#KDqte+cx<!FRZ&Ar@5|&%xm=~#trxXcKPEQdDJ}v9kIK7?Y_-@`~G~&'
    b'GN?iGW+%tTYVQ8i<<CmS$NILlqQf@0Lztlazmp>TKMS<(t(@ZJ(#wN!#Pad~HgT|jzxQi%W&hLsci-r=`9F{UdAsNS'
    b'b?WPP>z}{=yhVuKE*M1qpI(2g1thTXpXR?OdDN!BU+w6>ZTg>~=)Y(Fzm3@cU*n(I{&(_#{%5Xa|5q#W@0lF#|NDIY'
    b'A6q|Nbp'
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def magnitude(a):
    """Python int; safe even when a contains the most negative signed integer."""
    return max(abs(int(a.min(initial=0))), abs(int(a.max(initial=0))))


def exact_geometry():
    pts = sorted((x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x+y) <= 2)
    require(len(pts) == N and N < 30, "mask width")
    group = []
    for flip in (False, True):
        img = [(y, x) if flip else (x, y) for x, y in pts]
        for _ in range(6):
            group.append(tuple(pts.index(p) for p in img))
            img = [(-y, x+y) for x, y in img]
    ids = tuple(range(N))
    require(all(tuple(sorted(g)) == ids for g in group) and len(set(group)) == 12,
            "invalid site permutations")
    table = [[group.index(tuple(g[j] for j in h)) for h in group] for g in group]
    require(group[0] == ids, "identity")
    for i, j in itertools.product(range(12), repeat=2):
        h, p = divmod(i, 6)
        t, q = divmod(j, 6)
        require(table[i][j] == 6*(h^t) + (p+(-1)**h*q) % 6, "dihedral relations")
    return pts, group, table


def canonical(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


def key_of(pts, term):
    if not term:
        return ()
    x, y = min(pts[i] for edge in term for i in edge)
    return canonical([[(pts[i][0]-x, pts[i][1]-y) for i in edge] for edge in term])


def transform(term, g):
    return canonical([(g[i], g[j]) for i, j in term])


def operator(pts, group, data):
    """Return a list of disjoint-swap words and integer weights for D(h-a')."""
    den = data["denominator"]
    require(type(den) is int and den > 0, "denominator")
    D = 24*den
    c = {}
    constant = Fraction(0)
    for raw, num in data["terms"]:
        t = canonical(raw)
        sites = [i for e in t for i in e]
        require(type(num) is int and 1 <= len(t) <= 3 and all(len(e) == 2 for e in t)
                and all(type(i) is int and 0 <= i < N for i in sites)
                and len(set(sites)) == len(sites), "non-disjoint or invalid swaps")
        orb = {transform(t, g) for g in group}
        require(len(orb) and not any(v in c for v in orb), "duplicate orbit")
        w = Fraction(num, den*len(orb))
        for v in orb:
            c[v] = w/2 if len(v) == 1 else w
            if len(v) == 1:
                constant -= w/4
    c[()] = constant
    require(all(c.get(transform(t, g)) == w for t, w in c.items() for g in group),
            "Hamiltonian fails spatial invariance")
    # Expand every swap as 2 S.S + I/2, including the empty word.
    sums = defaultdict(Fraction)
    for t, w in c.items():
        for m in range(len(t)+1):
            for sub in itertools.combinations(t, m):
                sums[key_of(pts, sub)] += w*Fraction(2**m, 2**(len(t)-m))
    target = {(((0, 0), e),): Fraction(1) for e in ((0, 1), (1, 0), (1, -1))}
    require({k: v for k, v in sums.items() if v} == target, "translate identity")
    a = Fraction(LOWER)
    numerator = math.ceil(D*a)
    require(Fraction(numerator, D) >= a, "endpoint rounding")
    c[()] -= Fraction(numerator, D)
    integers = [w*D for w in c.values()]
    require(all(w.denominator == 1 for w in integers), "operator scaling")
    weights = [int(w) for w in integers]
    require(2*sum(map(abs, weights)) < F53, "folded accumulation bound")
    return list(c), np.array(weights, dtype=np.float64), D, numerator


def group_algebra(table):
    """All products below are in Z[D6], with the 12 site permutations as basis."""
    unit = [int(j == 0) for j in range(12)]
    def mul(a, b):
        out = [0]*12
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[table[i][j]] += x*y
        return out
    def star(a):
        return [a[row.index(0)] for row in table]
    def times(k, a):
        return [k*x for x in a]
    def difference(a, b):
        return [x-y for x, y in zip(a, b)]
    def basis(j):
        return [int(i == j) for i in range(12)]
    rows = {}
    total = [0]*12
    atom = []
    for wave, par in LABELS:
        if par:
            q = [((-1 if wave else 1)**j)*(par if h else 1) for h in range(2) for j in range(6)]
        else:
            cos2 = (2, 1, -1, -2, -1, 1) if wave == 1 else (2, -1, -1, 2, -1, -1)
            q = list(cos2)*2
        require(star(q) == q and mul(q, q) == times(12, q), "row projector")
        # Determine the folding coefficients by exact group-ring multiplication.
        qr = mul(q, basis(1))
        folding = []
        for j in range(12):
            col = mul(q, basis(j))
            matches = [(u, v) for u in (-1, 0, 1) for v in ((0,) if par else (-1, 0, 1))
                       if col == [u*x+v*y for x, y in zip(q, qr)]]
            require(len(matches) == 1, "ambiguous group fold")
            folding.append(matches[0])
        atoms = [q]
        if not par:
            # (R-R^-1) provides the other row of the real representation.
            intertwiner = mul(difference(basis(1), basis(5)), q)
            require(mul(star(intertwiner), intertwiner) == times(36, q), "row isometry")
            prod = mul(intertwiner, star(intertwiner))
            require(all(x % 36 == 0 for x in prod), "second row")
            atoms.append([x//36 for x in prod])
        for e in atoms:
            require(star(e) == e and mul(e, e) == times(12, e), "projector algebra")
            require(all(mul(e, f) == [0]*12 for f in atom), "overlapping rows")
            total = [x+y for x, y in zip(total, e)]
            atom.append(e)
        rows[wave, par] = (q, folding)
    require(total == times(12, unit), "incomplete spatial decomposition")
    return rows


def fixed_counts(g):
    seen = set()
    coeff = [1]+[0]*N
    for i in range(N):
        length = 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = g[i]
        if length:
            for j in range(N, length-1, -1):
                coeff[j] += coeff[j-length]
    return coeff


def ranks(group, rows, k):
    counts = [fixed_counts(g) for g in group]
    out = {}
    for label, (q, _) in rows.items():
        tr = sum(x*(v[k]-(v[k-1] if k else 0)) for x, v in zip(q, counts))
        require(tr >= 0 and tr % 12 == 0, "row trace")
        out[label] = tr//12
    require(sum(r*(1 if label[1] else 2) for label, r in out.items()) ==
            math.comb(N, k)-(math.comb(N, k-1) if k else 0), "highest-weight dimension")
    return out


def johnson(k):
    """Verify the exact orthogonal projector using its distance kernel."""
    den = math.lcm(*(math.comb(N-k, j) for j in range(k+1)))
    f = [(-1)**j*(den//math.comb(N-k, j)) for j in range(k+1)]
    fac = Fraction(N-2*k+1, (N-k+1)*den)
    for j in range(k):
        require((j+1)*f[j]+(N-k-j)*f[j+1] == 0, "raising recurrence")
    for d in range(k+1):
        square = 0
        sizes = (k-d, d, d, N-k-d)
        for u, v, w in itertools.product(*(range(s+1) for s in sizes[:3])):
            t = k-u-v-w
            if 0 <= t <= sizes[3]:
                count = math.prod(math.comb(s, x) for s, x in zip(sizes, (u, v, w, t)))
                square += count*f[k-u-v]*f[k-u-w]
        require(fac*square == f[d], "highest-weight idempotence")
    require(fac*math.comb(N, k)*f[0] == math.comb(N, k)-(math.comb(N, k-1) if k else 0),
            "highest-weight trace")
    return f


def image(masks, g):
    out = np.zeros_like(masks)
    for i, j in enumerate(g):
        out |= ((masks >> i) & 1) << j
    return out


def orbit_data(k, group):
    allm = np.arange(1 << N, dtype=np.int32)
    masks = allm[np.bitwise_count(allm) == k]
    low = masks.copy()
    for g in group:
        np.minimum(low, image(masks, g), out=low)
    reps = masks[masks == low]
    which = np.full(1 << N, -1, dtype=np.int32)
    elem = np.full(1 << N, -1, dtype=np.int8)
    ids = np.arange(len(reps), dtype=np.int32)
    for j, g in enumerate(group):
        z = image(reps, g)
        which[z] = ids
        elem[z] = j
    require(np.all(which[masks] >= 0), "orbit coverage")
    return reps, which, elem


def folded_rows(seed, pool_size, reps, which, elem, folding, terms, weights):
    """Sparse rows taking a projector on the representative pool to (h-a') times it."""
    edges = list(itertools.combinations(range(N), 2))
    ids = np.array([[edges.index(e) for e in t]+[len(edges)]*(3-len(t)) for t in terms])
    cf = np.array(folding, dtype=np.int32)
    pieces = []
    # Bin indices consist of a local row and a pool column. Weights have been
    # checked against an absolute sum before conversion to binary64.
    require(96*pool_size < (1 << 31) and len(terms)*96 < (1 << 31), "bin dimensions")
    for first in range(0, len(seed), 96):
        m = seed[first:first+96]
        flips = np.array([(((m >> i) ^ (m >> j)) & 1)*((1 << i)|(1 << j))
                          for i, j in edges]+[np.zeros_like(m)])
        z = m ^ flips[ids[:, 0]] ^ flips[ids[:, 1]] ^ flips[ids[:, 2]]
        off = np.arange(len(m), dtype=np.int32)*pool_size
        bins = which[z] + off
        g = elem[z]
        require(int(g.min()) >= 0, "action escaped the sector")
        row = None
        for col in range(1 if pool_size == len(reps) else 2):
            bins_col = bins + col*len(reps)
            vals = weights[:, None]*cf[g, col]
            added = np.bincount(bins_col.ravel(), weights=vals.ravel(),
                                minlength=len(m)*pool_size).reshape(len(m), pool_size)
            if row is None:
                row = added
            else:
                row += added
        for v in row:
            idx = np.flatnonzero(v)
            pieces.append((idx, v[idx]))
    return pieces


def assemble(k, group, row_info, orbit, f, selector, rank, terms, weights):
    q, folding = row_info
    reps, which, elem = orbit
    pool = reps if all(v == 0 for _, v in folding) else np.concatenate((reps, image(reps, group[1])))
    candidates = np.unique(pool)
    buf = base64.b85decode(selector)
    require(len(buf) == (len(candidates)+7)//8, "selection length")
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8))
    require(not np.any(bits[len(candidates):]), "nonzero selection padding")
    seed = candidates[bits[:len(candidates)].astype(bool)]
    require(len(seed) == rank, "incorrect basis size")
    rr = folded_rows(seed, len(pool), reps, which, elem, folding, terms, weights)
    kb = sum(map(abs, q))*max(map(abs, f))
    require(kb < (1 << 31), "kernel int32 bound")
    # abs(row) sums are exact binary64 integer sums by the earlier fold bound.
    bound = max(int(np.sum(np.abs(v))) for _, v in rr)*kb
    require(bound < F53, "assembly dot-product bound")
    lut = np.array(f, dtype=np.int32)
    mat = np.empty((rank, rank), dtype=np.int64)
    for j in range(0, rank, 384):
        mask = seed[j:j+384]
        images = [image(mask, g) for g in group]
        kernel = np.empty((len(pool), len(mask)), dtype=np.float64)
        for a in range(0, len(pool), 128):
            part = pool[a:a+128, None]
            val = np.zeros((len(part), len(mask)), dtype=np.int32)
            for coef, m in zip(q, images):
                val += coef*lut[np.bitwise_count(part & ~m)]
            kernel[a:a+len(part)] = val
        for i, (idx, v) in enumerate(rr):
            mat[i, j:j+len(mask)] = v @ kernel[idx]
    require(np.array_equal(mat, mat.T), "asymmetric integer congruence")
    return mat


GRID = 58


def scaled_floor(a, power):
    """Exact floor of an integer array times a signed power of two."""
    if power < 0:
        require(-power < 63, "right shift width")
        return a >> (-power)
    require(power < 63 and (magnitude(a) << power) < I64, "left shift overflow")
    return a << power


def witness_limbs(z, radix, precision):
    """Split a strip of quantized, exactly integral doubles into signed limbs."""
    rest = z.astype(np.int64)
    B = 1 << radix
    limbs = []
    for _ in range(1 if precision == 40 else 2):
        require(magnitude(rest)+B < I64, "limb carry")
        low = ((rest+B//2) & (B-1))-B//2
        rest = (rest-low) >> radix
        limbs.append(low.astype(np.float64))
    limbs.append(rest.astype(np.float64))
    if precision == 40:
        require(magnitude(limbs[0])+magnitude(limbs[1]) < F53, "sum of limbs")
        limbs.append(limbs[0]+limbs[1])
    return limbs


def verify_factor(J, s, Z, precision):
    r = len(J)
    radix = 20 if precision == 40 else 16
    # Each term floor is less than one grid unit below its exact value.
    parts = 3 if precision == 40 else 9
    guard = parts+1
    row_abs = [0]*r
    diagonal = [0]*r
    tile = 384
    for i in range(0, r, tile):
        a = slice(i, min(i+tile, r))
        require(not np.any(Z[a, a.stop:]), "nonzero omitted witness tail")
        left = witness_limbs(Z[a, :a.stop], radix, precision)
        left_bound = max(magnitude(x) for x in left)
        for j in range(i, r, tile):
            b = slice(j, min(j+tile, r))
            right = left if i == j else witness_limbs(Z[b, :a.stop], radix, precision)
            right_bound = max(magnitude(x) for x in right)
            require(a.stop*left_bound*right_bound < F53, "witness dot-product bound")
            residual = scaled_floor(J[a,b], GRID-s)
            def dot(u, v):
                return (left[u] @ right[v].T).astype(np.int64)
            def subtract(product, shift):
                value = scaled_floor(product, shift)
                require(magnitude(residual)+magnitude(value) < I64, "residual subtraction")
                np.subtract(residual, value, out=residual)
            if precision == 40:
                low2 = dot(0, 0)
                high2 = dot(1, 1)
                # Three integer dot products, each strictly below 2^53.
                require(3*F53 < I64, "Karatsuba subtraction")
                cross = dot(2, 2)-high2-low2
                subtract(high2, GRID-2*precision+2*radix)
                subtract(cross, GRID-2*precision+radix)
                subtract(low2, GRID-2*precision)
            else:
                for u, v in itertools.product(range(3), repeat=2):
                    subtract(dot(u, v), GRID-2*precision+radix*(u+v))
            require(tile*magnitude(residual) < I64, "absolute row sum overflow")
            absolute = np.abs(residual)
            for t, value in enumerate(np.sum(absolute, axis=1)):
                row_abs[i+t] += int(value)
            if i != j:
                for t, value in enumerate(np.sum(absolute, axis=0)):
                    row_abs[j+t] += int(value)
            else:
                diagonal[i:a.stop] = map(int, np.diag(residual))
    return min(2*d-t-r*guard for d, t in zip(diagonal, row_abs))


def cholesky_proposal(J, s, gap):
    """Construct a witness in one dense buffer; all other buffers are strips."""
    L = J.astype(np.float64)
    np.ldexp(L, -s, out=L)
    L[np.diag_indices_from(L)] -= gap
    for i in range(0, len(J), 160):
        j = min(i+160, len(J))
        part = L[i:j, i:j]
        diagonal = np.linalg.cholesky(part - L[i:j, :i] @ L[i:j, :i].T)
        part[:] = diagonal
        if j < len(J):
            below = L[j:, i:j]
            rhs = below - L[j:, :i] @ L[i:j, :i].T
            below[:] = np.linalg.solve(diagonal, rhs.T).T
            L[i:j, j:] = 0
    return L


def positive(J):
    require(len(J) and magnitude(J) < F53, "congruence integer range")
    s = magnitude(J).bit_length()+3
    last = ""
    for gap, precision in ((2.0**-30, 40), (2.0**-37, 46), (2.0**-40, 46)):
        try:
            L = cholesky_proposal(J, s, gap)
        except np.linalg.LinAlgError:
            last = "Cholesky failed"
            continue
        np.ldexp(L, precision, out=L)
        np.rint(L, out=L)
        require(np.isfinite(L).all() and -F53 < L.min() and L.max() < F53, "witness integer range")
        slack = verify_factor(J, s, L, precision)
        del L
        if slack > 0:
            return slack, precision
        last = f"nonpositive exact residual margin {slack}"
    raise ArithmeticError(last)


def peak_mib():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 1024)


def main():
    start = time.monotonic()
    data = json.loads(zlib.decompress(base64.b85decode(PAYLOAD)))
    pts, group, table = exact_geometry()
    terms, weights, D, internal = operator(pts, group, data)
    rows = group_algebra(table)
    require(np.finfo(np.float64).nmant == 52 and np.dtype(np.int64).itemsize == 8,
            "unsupported arithmetic")
    print(f"exact shift {internal}/{D}; {len(terms)} swap words including identity",
          file=sys.stderr, flush=True)
    total = count = 0
    for k in reversed(range(N//2+1)):
        f = johnson(k)
        rank = ranks(group, rows, k)
        orbit = orbit_data(k, group)
        for label, r in rank.items():
            if not r:
                continue
            key = f"k{k}_wave{label[0]}_par{label[1]}"
            J = assemble(k, group, rows[label], orbit, f, data["pivots"][key], r, terms, weights)
            slack, bits = positive(J)
            del J
            total += r*(1 if label[1] else 2)*(N-2*k+1)
            count += 1
            print(f"k={k} row={label} rank={r} q={bits} exact_slack={slack} "
                  f"elapsed={time.monotonic()-start:.2f}s peak={peak_mib():.1f} MiB",
                  file=sys.stderr, flush=True)
    require(total == 1 << N and count == len(data["pivots"]), "incomplete Hilbert space")
    print(f"verified {count} blocks, {total} dimensions, {time.monotonic()-start:.2f}s, "
          f"peak RSS {peak_mib():.1f} MiB", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [LOWER, "-3/8"]}))


if __name__ == "__main__":
    main()
