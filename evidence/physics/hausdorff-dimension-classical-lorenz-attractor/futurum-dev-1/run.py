"""Recompute the classical Lorenz dimension certificate. Python 3.12 + NumPy."""
import os
import sys
sys.dont_write_bytecode = True
for _var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_var] = "1"

import base64
from fractions import Fraction as Q
import hashlib
import json
from math import isqrt
import re
import zlib
import numpy as np

DATA = (
    b"c-pO<O^&TOj-KaUMGX4_u7D(pqO^ftK*Jj_?3&fc?b^TjQv7}?os(`<0XMTF`evLbB$DEvsQ>u;fBy3y|M%zL|K~sc^Y1_Z_K*Ml"
    b"_y6_tZ?*k$I{x?P&(FX8)4t90E01r_zny+56)7dP`*%fu!f$%~^}pp@hX0%K??U!vDP-R*P4I6iGQVX1lK=eo|Mnki%(}*G8_dSc"
    b"y+1J15_1COJnop;xf(w)=_@7;ZY5$;70D4ZC#r4m{kv_snhumRJutIl<_Bi|zM6&F$PqJ-LVbZ*O5r9C%;jo2P);&2=f4s^clp4~"
    b"Uolgq#&68>JGkZ*Ca0cz<=c08xtb1?Q=XXf%Q4=&Y+sU7(+-oBXVelg+mI>|v*_n@;RohwHIoCSF;&PlYPbsVbJHn*#gxjmMog+T"
    b"FH}f(oQphEsPYnX0;T>?@y>5yv@ho`@e#9#l>WxdzlvTdV&WHSL=Vj6YIgB|PZdgYHRTXSeq!=h%v47z5i<*=g>355t3k^5O{e8*"
    b"_NhWiTzBSbN`C9i#Pl!o4zvC$WRW*!`W>ydw!jn-&JPu$<!TE1zbDw3%h>3tGme?%D<;?8dc@QfD+}4=L@FW=*(}S|Y_3AhReaL&"
    b"p)*fS&-4|O^e>l)**exNV(I}x-0!PdmaFOOmU!Y$5zU<6I%8j^@dcB9dy`BNv-YymbY}hA?V&<>xthLiiRrF8HR#O5<gb`|B<2<|"
    b"ORYQ>n2->b`)ZD&M_Fbne5Z5`nwCfP(f&p9RGEWveyPX*o-$>5i)J0FL475ft>)J9!$BHFtrtr#_qFs@OH-q>3n=BM#<+Jf)$1c="
    b")Bm<a%BGUAID;hV&wjdbBjsP!{*mr$Nv=PBM7n$)XU?H82PJ)_EGlUdDXY}Hu<ept@ANn+`{-(7Tjd9(tB;?M?8p0f>x+GN9#bDF"
    b"Gxgpgr5YS53(8S?*A0A7lAc#Z#+}kvE%|b}c;=uklhW5xc9cbxT%EW#WmmauE00)8E4@7_`}oxrz8w#sbM0}DvmVFMLtPF^8DA;6"
    b"<+`A3iORwumaY;=^+{RvZ{O`1=v;f;;XDK&Kh))<<gb*9$Td<D=d`fvy{Jl${G?0}n_Tad?qj6G0XD3`4{bRi^H)f9`5HyYRPP^q"
    b"LCVmjf0#=Z>fdJW=N-~G#^L?iSAD#7#lG~Y?GvMVMZtNiqOPYNk&$s!1%wNCV`R~DisdGhWA5j0M|1AI`<L!#UWl$Y+n~aXT$D&L"
    b"5m@Z?(4SRa5{ZCL8r_z0OwVE*PUc)U*YKVnh&;X`>WLPdHbvC1IYncRy{{H&+z?^<1!3@oI9F;M4yG@ZOP@Ru`72^c5+X=NRF`<+"
    b"S5`f0)OmksOd0K0&+l<Zoc3f)g`K<Jd=Z77g!v1hy10Db(0?8=r3^hj7KHlY8KL`~kk!aC-z?9V7-RaCbJLrzVLOeXed&Qurahrr"
    b"@RTDV6V-Um=m|M0!)V?KtDc=LwHx7FurU>3?)h;bHhvP)SHf0WYmu<1R`dm-?Wa6<S&vhsS8lsJ7i@Ssz*emu>YE>g^nDFUKeI<d"
    b"J*i97=2{ec)bu2TNl5j+hI7G&3z;obJ&cb$3BRwQ{!;SJTxtB+t59ALHdeQxJ_+^vT<)IPm<u+h7df|_4%IkK;4KliC#0c%xKxUS"
    b"O}&tXF00U0?$4;EYdlQ3);r<Ulu0$E(U0j<HTa$)l$`g3l^eH6sGBbfLQ+XoHGdMSN2Z4p-*$OQ*O*juUyrP1eXU{sN~n=~FOg7v"
    b"f{_-4q6dq#Ct>+jr=r}g%?t;|bR4EM9{vK22cZWHdqQ;#HLwqa^>^qwwpc@5LgY%GglbfWwEG&)y&IFtW12%X_(?d|FpWK7CzZHJ"
    b"DC&4GbXhfa<kv3C`0a&m_FZkXn`*x6h!f^RHEvnUkA$U5uaS^-^H*!wE4`vDHEEDT8h65}Dbs22RdczMCm?+VRJXe32v~Dp9VvBm"
    b"_+U@Krb`IF>H?e#Gv>#;iaZsA?itGufTBOU^o11K*%kp=<y>B=2?Z?b@ATUWPRG9wPdoqlp@&k?J&&p`)Sj-X+%NXGwA5)qr!ij7"
    b"FFLiGsy4UNq|eXoo_tcKam(e43!|q`Khmi!iEd%lJ@2wwJE`ir6n@cVMZQU2pP$>^pH`;KQ`p86@7v<3H-{MWjYq#48u7y6;sNUX"
    b"Ts(~zQ@w9(pMh}qNK@&?T@_Bc{FP4f-L{@|Lc$9J-Ee}G^jy5G9$OtZ<I<<!+^376|0sOdgZ#+lO5#18o}AJm9cPU-7j(!gBKUvO"
    b"5!ZZ6h4ty(cen@iQ^rFH#yx-g5v`0~dqh+Jofg4J)9_uz^to{A>N3LM3vIfh9sZvDkgr;PptWzS#=oOB2?|lv#x!2IR-%@mx0kiE"
    b"{O8>q_Zgpc_<)&yXgtJ!+!MAR+0?&_rlja$=2G}%>nbF<Kf;fJtReNgxJ}ot!}(J^sPvNkTMk(g?RPX$i|1@X7OpRLR2O9Q^vuHP"
    b"?@`KQ)uvC^;W!ogspBE|2O57tV_hDK?mSW-k{1Uo(sb}s?q%MA0@5uNs!UT2;O-UqVR{I@qt)>hO(Seh5e+B9A{Ih=i1H)i75HGx"
    b"Hz&Ez)4szIA^PF*5PZ33ia(;MJDEdDBkQM?m20OEy}gR#{g+!Cw<xX8bH2mDBl&6clKWfoTGH0*ROhV~DiKZ8dt0rV28U`?AFC$n"
    b"7S~F5w5bO0>{JJu+=>$?n)^|o(6|V-h^E$HaoBUxbF<4s4Vrq-jmrJFnl4AjIa=jM@~vKSp?zPqqE5qNLn*s!`$7{n#^v!{MH4D~"
    b"KMm$-)FD=!e?%T~?`YGVS3&rI#vE;K{?&tJQD|Tk+2DgbYVvxF<~GwR6K#Hcha1Q8)90#r43_AgnErr9zsO1i<B<?n<h(!=R(G#G"
    b"+XXb})kQ=3YoduC<v2D~2fEzKA}8A1^v`JOwn{|P5T-3;O&yQc>mzVr-B9LoGalj@WH@lD10z4=p6&_qk7#N;;z5OWiq?67rslam"
    b"Yckk<wNitwRhxNGf%B$1F!)xU5zo@6<f|tC-)L&`7eTcO6ug0lJFbB_i)xbG(5Cj`XcGPz<0khP8ht@ir<<j{11<eDm8cONHuZm1"
    b"+Bm<^DkbTBp?RSKN0aJ++Kst|_hs{3_{UXKmp&9M@oBX$JY7AGRQr2<p_Ph|_CoXICfv5piZ*U#m^O99^Yd-+hYd|`EuUyb&+CO6"
    b"sA1EP;-R4$1*z5UGi~Z<Qw`wvs19gY^%8tbdXKMYoJM*(MaY`;URG!t#HVNHmZBlKKV7Ja=4TS@zv_U-qqlO<iS~Wf2-Tv9rru93"
    b"3$!MAywEf_Lq?}x8|t}DxNSpzG?1TYk5v<2wXNq-ba`4C5$z0<o@lBu14rl+4NV^TwrcM1z`0O+rfh7|#fRWuC4$drIp(_*tsZ*&"
    b"LR0HC@*{3hw1#}oP1fA-!^o-&sqsO+ia!Th`@U*8b{4Bvs4vkv)mI5he}+bP8ogW_dNi{jHc%bN7F2oB=R|W^%X>7E60+6EE48|)"
    b"ny{{fr223r@iT_n`kTouS2qK6AX`l3g{U?>*FL_Z)gkYK4l+v1{DL|u>J^t~0#nc7rbqcr4a!w;fDUAfsZQx~wC}5yTdNY$R1@36"
    b"^H2m`w`Z+Mg`$wmHljbb#Hl3_paQvyp*>cuep@vS0y_36py^>$Vr-xX0e6Vn6HQk!&w|gNTNrF!V=m(-v#CKlb@Iypw?6i0J@u%e"
    b"g4V;duxq`;FM4h$B15X_jz*^i%NkN;=Bwm%pm|N=6B^3oJ)&h^)!Nw%N0Jv>)(E9s8rqJd8)~2-Rkm=?YfUE_e??P6PC*USz&CCS"
    b"2Ygf+)+X{qLtRL2Xmfqww&kj7VBwzEzx@9>$~gYc7Ok{VYD80$Pm42jXtal#@DojgN-pC<a|;G*0Tsv=?j41%1C76;rP*lkM&nUZ"
    b")X=870T=4Ap{h!C^r<ux&Cf?zi(FL=EZiIQv1<9-s%d<pi?%>RCR!F~O+)JEs^#{Zax3#lakQxhIEyl?8VEn7>ne$0fwyRCv&RBW"
    b"E!CoXry=96#{QA}(_nAF`MuC)dZRT<HS31TxJ%c#)j~d^sbojHhJ_$mteP&*EX6(0bbUN!?PzoB;I=^pvPGgd=`ytMs|JG<?3ylw"
    b"Zu3~6sfBLO&I3iuDiycZh~{PjDhU<HouATW6$bx`_Gr0Nj16=l)Z{NV6gBi$M?KIWgICU@`5^?AgbHMfL{I6GTMgtRTFND)z>#+A"
    b"tB#UZdL{kgZ?sfJZX4={5DY$4AX_AQldh`(0t2%~E5q^?3$!xI;tXvBNh|$@mNa&6SBTtZ^|`@qg9_v!SB>pNqpxVHF)c+j#Ab^P"
    b"CEVV5)}3?xMShoVCU+*N8r(LOmmjr|cj@9=<>Mn7ryd#<6-~|R;tbV2DjI4%?V6%hJzTF$QFC2{+XfXV79)3$Jdaut9oBh^MyiP+"
    b"dao#aF76mK)T(+ZZ#0cr+wBZ>U4-1L@+#W6OBbD`m@jAuAt|D%|GkJq)gGu{-a3Cln=6v6ZlD`#G4f5i4DH*hAr@|Jv1)J`7iz$@"
    b"Q*ZgTYF$H|b~{5o3k11`3KWZxZ_;ID4_`IeqbXVEh^EK*%H%Su518Mp)@${%!_n;18EzX?pjheAi)trY{)*NlR=gE0s~KG!RO*4#"
    b"c-|Sv8TsH_T1lB^Ul)7~s6Z+7l&-5H1Mg&urnYqiG$bo|#MB=;!4RQ7&|rzxvR%f5r@%AJ1XQ3DISPF@wEPu~)CbHFP2=0uhH9jz"
    b"p+tY7;RaJ`H#G0`Q3$9&vFQDju5nh0zM!ef#Sj@+5y!&IZLqec&`&h#Nv>dzr@%8zmpXTf#!u-wszlSZ+oIvL9uckby{dMisnxIb"
    b"b%r7_p7Xd|NuC1F5H6^I`hK>Bd`EM$yhqb8y(XrJR+#JJpz2u7m+?TsPi@Uj4Q9m25H6@dskWhXx#eCZ!dH2ZrdBOFMTDHk;{KjG"
    b"_Nt-sh(mSZk!`wSJ)Y?dhSvrS(6j$4_nl<?m5epw2#!bj9kjXt+4Qi4Yxby~p@p;5ej}So0H+NKP%N$B)xLu)eP1)GJv16AnRNY+"
    b"7i7Km{#-LbS3k9KkxhfevxKa>X;}p?_IW_l(;3%n$@K6I-Hb}6E3;^&5Y?DsS0L_W+`FEtN1{@ZrV3aES;fCtQo(C|P9`4Re<DM$"
    b"+ap=!x-hqr8j?r!B5R~^em~c2N)*F1K>Ca26ui{eyvFUpecPT<4Y|@%B3bEeky?{nkV$^88R_;~L^jE$L@_J_q`$O$R39(0E?>zc"
    b"*S^?I{q#{5WF0B^@{}{qtV=BCZcd3}7zRDLl#Gw!qeskVm8dn|lW}bnb~EE%SWgQwRRN2G?_@}5HY;sUvh0nX)=8wh*~U?OyvRH^"
    b"`H8HS9Ey!dw;g-@Br7ajo;}eZ%kV4D-JBA|*gi;qu~dh+b9)qr##b`6HlYa%WK<X3+DIkL+qAbb=r8thoPmNOO%1^I>2IQBd{iFK"
    b"T!WX0kaF0Psrlyqm&u4VVs8&uh~b;0k&ay3-|Fzzc4&Y~f3cFgh}_9ozL2px^Y`|?lT4R;aRvxB(mHb<Wa@!5xJL)sY-z{#LHdj3"
    b"IpoM0@maK*DUmIi2Cu6%!&S$&AX5PD<+)}W!t0Wq8c?T2sMtRB-IdIC^GF%-S+n{^rq*a7XX<b*ny;iHQTx2X2eN|7-$gcCoW;6`"
    b"bT_RPK-{nO8l?NRJoaQM=e$@mHQb9Vhbku8W$SY{HJsBpwVh<sB2?H^NPn^Xi+IAw$=vhUlWF*q#^6Y%QQ4w4E3AHFmh>dkuu2`u"
    b"agt4oP_b{2{xZl`Y21=+;+_Y~o~-4((g3vsb+Kj*eE{`2UqNNEQZMx)n;HN&4bopM`y!PdWb~D+<~X2&tc<eAj|$2`<JH#j%lIE%"
    b"WYZ#4s2`-CEcqfHmhk<K5psfCGE!%=M6z0FQDW4n*XqM>vU~MPk){Sf{UH66Y&R)C$nt-cj8zgA_6)Uy@oe!^GWDe7%B9sAj8v!}"
    b"q@R*p_xjtTF-#4^o~%e0{_A9&^sm!X&Qe9Y?CERN8H-e?AEciwDde}<oXo53AIVaWjjkZeZBZ$c-qf1)hdrym1Hk1x(d(=iSEwJP"
    b"pDZWjz4Gl*ltR*ZLq@;qY{v>g`c?D0XrhCyALChGR5FdeEX(X<vs_%Eeq{_L<EtI=Aal?06Pe&HL?p{<wq!wOZGZG4)0n}oIvr$F"
    b"1E7A8ezJ^^cjh#{r_+!W-;${}6`EX;055gX4Av9c6l;F&W=CDGU#HWIB`eeq(ofdU;Z@>;%st0XWEv=jIyUm(wJf5#o|K_JZzLkY"
    b"N0lsfGs$KwS)qQAezI;3uk$p%JKe3yo{UNgo}-c>-dwC%t}58iESi!D)Z#`qyY``ekbbgEm1k;CGWtrEOYb9+wK<k1kac)xZ!+~2"
    b"b3clDisTpiaFa!)pR9M^b1g@?#f?Yh4`iu^-diQB@WLZmQOiX+y>>H?L02+}W-LiiKS;l-`4!HcWcj~JR_bahKt~60e&*lnZ`L!D"
    b">#3VG>k<U@gY=W7soZ63?lSuMUg-mwhL2%4yWI|t=cXD|jgwG1d5~pMXYPyxXl51(>Idm3Yk%<r^C0t_RsCSk&`zEr8OiD%X~(^("
    b"SEWbEl72UzrxW?T6{sJipDcfNm<!MF`T4#lD`qAsk`-<vW)C__FS>1SGW9jCR!H(Itx!KmKUx0l+(y3Ff@ti?MD5vvOuZdiXn^{w"
    b"<81vs$W&MLggbp&n$96X{UH5h`LlEX=w1r?L<XNW$eH}Y*<M%;u1#IX_9DZqCcfls9*x9ynLy>t@@I|cL6(o=<CaVvcuJ8>Q2mKy"
    b"x@&DbFRrMlV!&BBV|1E^fv|6oezH3lt;iu+R&DX!<UJX##Y-epDO+4_RFA1qALB(<(I!I|nO{tX2B`FtW%io)n$JyT_s>3&l|^O`"
    b">088UkxaeDBv1bgWOd9YvPm{Qe!})a`pGhTE%SqnjvDfoOoQvFo1%dWFEV?2nCjW^%pk+?h-aalY-#|u57JMT**gk(6PvqyAwxHf"
    b"&|=LrKv`51(d#+~z&*&&DAedAn-+nveUN^#%%0cr4l-}rp}Z&SxEB%0a;3JAGd;~q)PRB(kjtJ;i$K^uNIzK@lb7+DCviRhQpTQ4"
    b"Pr`6z1-e=L;x-NLkj(ht*2Sd8n$>Qc-Zo8-pWvoJ`pI&RxBWY6Ki|kW&ga~dA+z#o)i*NT!FsOQlqiCm2I<$+%E<Da%ums>wPzM~"
    b"3$3h1U(5~|Npg9$ycFeCXE9&Ch7XQ}n+EA8%Q>>#4@|GKwC#9Hka6vcHLLx8o9iUYlp8;@2Oy(TuInnrXGOwI)5BBA<hg%V&ET(O"
    b"8rJ58ZmRs2xSK=WHuV6~Yt4jaTa%Odcu2TukbbhZFZTSIlldvS9lHoJwGRsoC{36aWQY%Hf0Gq;g4#tk@3q4)K>9UsJxX`yA;o@*"
    b"Zl~Gp$<i|39ID2cUh$dChd{zGkf@wlHq`56?*8!A5wn*wv_ikhFe4=|&P_yg4SDy6J+tQTGA^>I0d}=mrC$%)t4?;19St#KPo{2i"
    b"4ktSQs%r9L%_{N){2Zc*cB`Jo89VvRUYm&v=_kvEp8H3)YDUW+tOk;DIg%k#i}e6Cv}L*`4>GmY{i=wSX{!p`jY^d>%Z9RhLB$I!"
    b"bTkod$?DN`_9WAQV<l(0l{4DAlc~Sd<{(Qan;HN&4bo56CU@+gCq2Br`H2kqvl_{C2^KY!A;@j#H<>!t8cv?OIc2@TO@s84-PhuL"
    b"ceAVK67mPDky{Bp(@KW=+rplyP36IFGK}-PYIQz})kd9aIQ&yBPwUmFmaj6#bh@`>iF>HLDj8vT@PbSO%M!^nIPMo2`N(Z(fa+zn"
    b"Jgrxw4l+Nhwv#&YP@#_PdrDTa^=v;IT7FZ?$nCwzvh-rzX--yrL@+c!rN3JDUOmQW@vUa?k*pVqrxUBID<K<dRRY|(<~LcH7mW|H"
    b"sR58ENPo2q^0|LARqAKecF07=B&8mjTuQ~hh3o6tnsu)0e<vBbQS#{p`6y7EwW%?^l8vJbb%t}*eU0rn0wv?t!W0J-eRL^DBvVt+"
    b"f<4Q)Y%l#Hn;HN&4bopNgM8b+qgXK8`?h4dH?mkWH3H$rk&@vO(5Npm{SxWhb2q0J+O$eYf3*zqxqsu9nQz-$*cn}-Qc@&qxcV2#"
    b"RGQ}<sfSNHI2Sq3fMduw+%!mkwRXqqzQ%NTt7lw3kzq{xVmCR-kOdi{C*c=aSL2t@D&jF$9L5yVUoE$N?jN5i`56#z$?~H$=_J$8"
    b"y)4#DgR)Wkd(F_JepU$-NzSRrHLILiZu{Iny5+xle9%q(l<1$~K6{mgJ(KJa^20x4s<&*YPj<BFiIDzkZJ4+Hvn;b59h)1nu5RCQ"
    b"%~Wt`p#iAVw$~Lc^-H?Cx~Dz!nWr{Y6w+TUx9$6PlI0_buqBh$XrTd^g^(9ydUS_)6KyZ^zQ82&k=$_8ApO;H+vom`Gx0s!TeoEB"
    b"hYo8-`f0pcGhMOHZ#hH1#;uNiOfQF<1{tf?9(wMd+_KEPy`QCI2<kYJso@M)V)HL1sh8JnU6A2toc`G{upDL{GFC0?PGj79fyp~a"
    b"Kao`p1ZyNyqc!5Wnad#S>3Wgr>3?NIj~V4K6Sb(ES>LKx2|PVTZ5%0~Eg6;37rTk2jOV7B7{n;=-NYLRa#;-@Mh7<y(qF9}K>d`g"
    b"E0@dtgKny45Kkv~(D&o?Btw(InI|~N)PF$#<4NX2=-{S7`m5CgNch%1O`MO8<t>?NRmqV|1E9WGvzAJ(Ilaj+NdL^A9dne64OUS("
    b"vwDE%;yoqg8B^X~{K$eKfoVae-r!h~b@d$I_N=AW`c-*7M~*`SRK}{+1BkC)bL1uYNbqgRdTZg15lSnaR%9A$&WrbVGDc(Q6$$5a"
    b"fb$=dv1;{z+x{J?(%Iy_B@?F5<ATx(geQ_=I!t4Jlc{H&uiZQ+Fa9wZt2UI0yq9$zU7nZZZM%C$199&X$@&b_USuUTOmBXZk*HLj"
    b")#`kV(Sio3j8&^t5Ya6`OKBWQ(JdL$=p&Np4lgvIU~)-+T{p#G#9kU*WIhcWV5$ICsPMG1_vm}_kJ|?^t2N$6LCvR*)sj)y@Zf!H"
    b"R<)@!1pIRiLxw?x=vOOKkhhD<mGhgqzAYCWBk7-9DoBGO7X~6^4hxpLo>zPhubfw|{+Qrbmgm-8={0U2L=0njbL6UAdUP}J0#yl4"
    b"BcU7jd`rm(A4A9?_SK3f#Scu+U5Rsj5HS5!R|1B(ASxwBLC#m6o?Jz(z?snSIff8?75ZxTtk0brw*(e%+Z%IJ1DnTUy^1>R3&9^6"
    b"%=NcQlE#_yp!jnQIR*h_zFOg=^nANzQJ9a6`<6@PxVFfZ+9+`!DdRzcH<!BOl&{0mGuM!Nm91)JlXBch@vIdeS1q<&g6@hp7h1Jb"
    b"jgAk|&_kaCmj)~6Vc<i*;g><SsufL2qd!+p+tV<-ZR=7l97Y_uG|Z6bDiWi4uf4c5EaIH%b-m*l6|CXzPqj8}Pw#oH#NTOQ{vcoc"
    b"xO01QX&k%IN5byPYsA1W0vf*3|FZ&&t%A%~E9De-C4BU<hXC7F8|6}yNF#EoS6gD(tG+r~@!#vEA<a~tKi61qcw~_IYK5F~)RyR$"
    b"OyK%KzEB|TkqgThxoR$T^ta28$(-f1wtqXSzkf{TtCev)NyYAS`yIggLB4SDkRn%=u?R&ljf$uQF7Ex-{@}LrkI8(sB96ZU!#>2l"
    b"%TdeOa;aw}i+#j0M!Tv9OMj=yz*W%Cc%`t9;n<M*Y7OoFcorXHspYuDv*l8ssxQ_H%NT=7o7ou>KDt~fU#+SBUIFA@WxiTz$x|)t"
    b"Bjw%RZ%gHwe`mZOxN_$n_fh|5nR&%07k)&&Tzxye|Cq>Et1J1NGhW2;Hz0UhC&y%mo<mn^$+n7dxfo?tdWyZ8V7s$+9gjXo7Xn}B"
    b"usuJf{rx648QXfVQc080_gRoTuM1CFj}1?8JgM|-x{N&%=_c#d%3Pi(@Vi$YH1W2aia8S!XAhTT>lcGa#``2SEEHFb;QX}YpJ6gy"
    b"=g>b7HqOVRCeMeB(~k%ZsHhW;+@pW0+ml-@?<KNJ{GQgy8B?Pn-PMX({%jDJ`*SFqKWrLau^5p^7cMP`FivL3n@D%4WcLd*u9BNz"
    b"*ExOgb{*~Tra6C5IgQ8bLW)$f>jFrS`Qq1>sRXI%a)XNNsZ*w_-8Jyx<XrOYosRrr&x&wf0IkNEWu$5Fz+V7D;?8Xoy6VUzy7~}A"
    b"zTH7{txF%a3=^_B0;%`3$PJ<wtF-h6($n4s<m0<&SsNzO6Ufgu?|3@Pqg$Rd?!!_4c@-r`iB7SefO)nbJ$VYvu`7R&o%}(lr2@@!"
    b"0LHy`JoDmpp9#lJ9|><(pcJXg7I`{G!il`sM-6s6To{e75HhGZvsLswt>#@aeB3qL@Sx2;^J0ClY;nK3#w?Zd`@3kvWnUkS6L?B9"
    b"Cq7@$@CvpUjrZ9|v=-M;VMo~!<0}J?ZdWQf?4qET+7C7L!{J)0?C`AK@$D9#*JD2{4}MgOI7m*#<ry6pP~Q4wbEl6MK6NMCFwx;O"
    b"&UX{+>Yey~vMo!a*s_G`BI2bN3kGI!nseVDEO@o|xWK6{kxa2s@pXUXxc`^E9K40$%ApFTFt~n55e8G4#{2M+(y4bpLc}KgLS}f*"
    b">O8jQ$5OOaJ}e9_<S!QHm=W`G5!DaLLC0Hf{hTk>ZKN;cMeWSbEMOw)W%he(TavRu>Pe#FR^t{G^=uQhK%&3(k$X}*Y?ekv24|NX"
    b"MS6?iDu2+U!l^F=SKWo+v})Lo*W$`suUpgj>8NWBn~DoT;bX|W6?M%?tov}b{-R=5BS|?L?Vcn<)C9i<nJG!iGfRv^Jk2S%kP|&9"
    b"=X`X#O_*m-!#-9--*yS@3#d;H3T|LQ@0L`m!Sfj!^E;x=`?N)2gAqP15azQWxra&A7q(7+{~V=-hsOD@E{{B?C7dgR37=UUhJMWJ"
    b"vI}~-X20FFfw5WCeX%m?%t>6CHU{poytawak$&VzvWkiNw<frZNtI?}>{4E~-r&0Tjp-LYa8T*~3+JK-8VqRSMsJT<4=WMR8QHAN"
    b"GE8{Y0ktWRSP&a#mHqnGmPXe&DpUVG9&vgVsxgI3-lu@_p&`;~DBCDj6JHyZd6tOh?5dhR&@^hTE@;&8exFHrwY1?Jc(0ARhjPSy"
    b"Hg>XR6B!1X<zePcJFCOe_&}opep##yo_rgDh6bLce7nS4y4p=&F$`P9NJq$w(U_-R=kx>iYerj|idV}b4YCz+ZP-RvNuX(0y3!^%"
    b"!l$t}BFM)**(I@g*PG;nPN_zP%Q>LY(3S#?IuDtHg0sfW!iP@j0$@NWWJUwcpHk_%5hh;y+R~H}19Mba74p3{6*uehXm9^PeTr7d"
    b"H4SR4r>X4{(=lYhE;h}(98^E7jm86YAvb{Rfd*bxuQ}ve)blxV*f#%Avh5P%I*BO~HR~#~N>ceigV)IyYg5!msewk%XWW*1(=Y}("
    b"9`;5sUUSL};|j?vn%42h>!)RW*eMOj#)1X~zPC;xCT)0(I?xn8XSv!a!A>SKtTIDAA6GVJ)KK>Ip@Q2-@nq<Fl;&{t2jhE&k4ArH"
    b"5!*OVQjF-sEIh~zXl5IVHTJU|S!LT!n$g>y!(~)dm!*W!h8f)_xzxr12R%;ik76<<j0}W^E8iX;EH=Xx$A$)gC(!@+KmUC2q#Es?"
    b"7-q=gjMwYwSMnFnN*$*-2Hqh+fJv@$d-AQ=#L73%dx6vfhF6PGN|qe%cVe#BfI`0)NHwO6qiLrkOnaPr#dRDnnKU{)^dhpQv58%O"
    b"jYg1CC7aIuO4(z2&XJ(N^f-8afUyd(wIIw1fwj#0#9JEuulj-pZ?jQQEVaA2<o98vF5#f#K((oCdCJYCv5x3DqGwt{%3GQ$CEO@N"
    b"0b61XT}`06l4HE%7SbOfhs#yeohUdqaeVUW;LKqW^EMmrX{h(m4UMX`lyJutugj6A1)s&Jt_QrUxlK63(V!y3esa?vzff&eS2YTI"
    b"nqw~9lScm&j`7R$hQvvOg8NYnu-RcSIJ!$b3(|J+&=joLUDv)}8x5N3LZ?cPcfV{<Vk+$&?doCZ58fKhu)`a>#1_DiUD7wl*qX>`"
    b"@RlY&1}$GSt%pfY*2mRK4>Wo}@sZ26NnEx|2hF_pGV5N}!;<zicvN>G#ds#R1{xLO#^dd(>(}Z6da=-ETrr!>a63ztG!y^U?2u_g"
    b"ll2_vtF=Kx9S53H^<?9>h8NrctLdN-o6`iD;aQlsdXnjswJoZnyrt1&Jj@qIrT%y?^x3bB%y4jybz!<3ZedXZOhCdev6bVkcX+mc"
    b"XY($$_6B3CVu1}bt%eSHOcTTtMkBOY2+`5G3^P}R?liOMbzJ>oV@o643P&2etsSFZ^)+&ID+&e<9gdhyIg(*A!}Iws=0EOTShb;6"
    b"+0v*d8Re$os(2`F7mQa9L+bPF86F<u+5Di+CNpfuft7@2D<oPwD(}Tc%_uL#28?l|kQ<Ry1B?n2yGcZ-f)O~_B%aTY*;{0l{I&PW"
    b"`+Y)Lnj#EdI$ESm)Q<H~VkkCy&K-43yuoZ4>=6rj;br!r*@iXVvlI?pXJBbL+@!$M8QDg)yc?^s9zloY!z39bKu;F2W*0un|FYL6"
    b"YD;aZ+)I>SqRur1ZPK;qhsGmd!7LO=3!CY+2A638t%SXo-h%P}3l=cOyko_UatS?p1DBb+>XNg~7?~_`HfhLAn%BOUUA55BA8uHH"
    b"61NDC4~@#9k#X>RKJm{CY%#h6a?5h$%uzSD!r7jq#P)eKKj^U+mjrEfv!(Lc>M5CyhHLdp&3A#AOpaN<m-({genAq)_5pM|P`t}!"
    b"jTL$%^#Ib;%{%s{%n2)y5yp#PR$?V9x@;iqUfmcgh*(K2crF^_1z(DzAtu)&U2mf#XgCC7T`L;Gxk`CYky>6*;KF{)>Lp}8a%>DP"
    b"g$@H_!x`XuBhtnqWUI`<<Zc}nO!Sb@mxFc+%BvC+hJs7j5H&bd<e(56EC8us)RxKWUtrpXBDm%~LghBw1F?&47fcr}p_-G`Xr4Wf"
    b"Hb4MQ3d$%bU(7O-Z3=BEnv7`N@hAl^dZ$qS8}F&rDnpn}Uk{35SIj5HK%oLPooq#>y?8b?-wO<>an|y5V{&^(i7Lu^$T%EkJmA(g"
    b"gaQ~ih}E>_nWf)i;9=bnF`Cs|0|pv9d%T8#Cx0Byu4kKu=pQ|Qt%8EL%PhUQ#ef^J5DnI2G>V331eo7Xzo2o9%Fz~RH=a+iATL<V"
    b"C%1H;_Z+z0{g*kAW_jIm07t&u5W7VThJ(Y>-`SF^O#5vi4NfF-RP;zMnjAV_VGOsBMxo+S5bnR?rYR(Y@dO{NDGCJ5Qe<0>(kd;)"
    b"19*`G6TyYwaaZa+k0T$2JEge04AEe`w`XbZVaY?L{l4UxX8emBl88f$lQ3KFX!Nyvnu#wCm=UDjA+~kDFFE&^-e&b`gv+8mNBtjp"
    b"o3Lb_7#$p9cljV2tm~57Omib6#&vJRlKuw^`2b!l((Cy#ICHpjsK5N-MBA-Bl&y4s8mf)Z9YpMw1l#P3^(dtJmoe}dUI-!dFs|uv"
    b"2oXo&V%Lc=W>OHjF0NyXktHV9@zPApRUpz3wG{88KH*8LBi(K{xKMD=U1*6sH%XS?;aw1e>3|ED)W$k4OgiI%X9}wU5ALwAxOj)?"
    b"34+n^x`ibH#ZoCM-a8ES>&gnly{s2Twdb<l7zFR@=>M_XJo&;XGbuXrCtKMNZ@YM5^jyZG{g5!#C~Qhm6*`7C*gcdgCKoM<Jq>~M"
    b"O|djZ-eI7!#SsH^3k-Y8G+5GtPEtNFhFuMSTo^{3c^hN~H1geHuq^5uijnH7Ga8aa!GPiU@9w@20ycEqPmJN|Bk^>=RyJ5Ys>N!w"
    b"Txz`dg4B$JvaStoK4xfJb3HnIR4&v(v?<!iMj-sw2y=%~Ym<d+=+C6sR9IWVGpcV4{j2#1YG-fwlncX<nT9~H%d(XX^$;5WWek!b"
    b"ug*R7?^Uh(QC7CrW)a6A&xUx6D_hy1e9wNL7&X_$EvbqOY?m+)L)YhMXPF(kQ!X0P^<##$7*wgz%MJtmeiSjvXp25QT+6DZbC?)%"
    b"ImXs>+J|ijFf8i;_s~Mht!${X5aYHjMnY%6h$B^cE51gvk&+!_4){exi@})Ox3Zx^9y?VOBjtrBNC-Axt-+W%BkHf67-G>0<iaq@"
    b"jAs!_ao@^D;&@RLeKccvlc=K_5iwFe$8cKjn~5h@1YvcySP~=8)MsB~bc}B({V!vP25C~mY#{iqN8@&yae-l!Su92{i71A5DUOcr"
    b"$5^u_j7eH3?DPT4TSWC#9mVa2wGHKA8)6uUX?wO2Yr2#>4C|rz%NP~SF+EO~l41b_Ff1xy#~>?;Ab>*jpibHrBeyU>9F0V{uDiU="
    b")v3nuTTNr?<QUTlhFnaHVSx*olT14dbm=cJL<9A<z`*E~U^j~TCYY5u`)Mr}unlRL6KkoCVLm&Lt%$0Ghqh;6^s(BMjG0s;U@#`u"
    b"S8wYb=JcHy7Q$t#Jn-0xXrmI|f<On8(k(V6;q8ndqR4V|nbX>=&RXY&G|Z-jF&~Gwz7<goKr1gWGO;XfMh-mT7)Aj0+K7BLtcb|A"
    b"5)GI2EqIy(HCoz=D5u^Rn}X++R~Iz(7q4M8QX70&lUb9>7Y2+urU4OrkgbSTmHrVi^x#<BJHay}@(K_zL{h&iV-7@|B@VF-X*5T%"
    b"z&(bK+R|1;^@oPH+^mCZHAhF!FJ!<1M)QF{hGBlig#qPF^B%eSAX|(aZ|R|ROX*^`q+WsQe+?KIX*K5K5|$B_VH?tLmx88W3g@t;"
    b"t%#Q6sqhy@<B}Gau<^d*TVZ<_On-3M=+kOW3^q?4ekm^KeZtVNv_=fjE$&=125$5)#xwiG0mGPf0vlo&EE7Y_H{D@mZw!B7WZ}NJ"
    b"l3uO1{Jk2OQezWp|NQZcg4l*ML~!P%i+N=&Z#5;&fkOeKabL&=;n9O28%;pxB04-qIWT1UrIxhLTTOvYq==DPd|?wcCEOYrVeYY7"
    b"^W((~i%-&&i$?Aq=j<NYMpFcht^N+c6NAfQP>jaKqvwFZjCRI3e)({PPmD1gLN-r*Y%%O{(-%hh#S<#=eqq5N>JdZ~NptJ6F$_Ol"
    b"amwO)&zKG&GNd0c)URk^Q}!6SQl)^wqaWt$IMNP`>6gwv*tW}AV*t0LTmuH)X6UOq9Gp`S(TZVs{yNlQwy+@$9V&TxV(>%SuG2v="
    b"h~hn&@+-1B+Om4THna9MoSxtoxQMz;U?p0e?d;7Ot?anlVYHb<3K%%s7L#0B8U202_EIsTej4-R<4+8jv69^f*=mX|*kB15?HFnI"
    b"!oUEIaI|5Vo46Hi$n@YC!-<LziKYt#2jBw+w<e=U3@T-{8o2Br;bn?Znw5y`@{)c$KJvf-R+-5KUCJ#+zCXYH&#M=&EH_2PIR{P2"
    b"T)Vx!Xc+q2<0EZjhI?YOGTUgYDU~TL6qaXMAQbpC(ya8}6y#^^O>|)348du7V6>^gIC)irb{OiidTs52p>D$BOu;h}y#(*;{=`Z{"
    b"rbqac5hN9$#0U~TVd&YNIbxK)7&3vEe~E(?O+;)rVGKh*9>4jCG3?N{<TY&-wjfnA0tQ;l7j{GUD#<%sQr*GzvgwO99A#Z>Lm;m3"
    b"Kg^ujsk_w_%t+xJG4g7f5$ZaHM|dkpW%S4aH7q_3^#f!0p`Y_74D`g7Xv_=I5~Cyvxi7(ZR`w^08WtZu2W$t=DuP*7#I&?k*o;JA"
    b"Tn!vz3lSy#NP3?sk9V;2gwj8J!x;0JD`r`D7zyi10V5x2%6Ao7jaLg8S@24cW5|zS0}eBm{j|l3)UBo@bTG$FNoO?oD*wV(g;&A!"
    b"h_)L8cI}e%kIa=|Uxo9i+hDX`J2RsdO^^QSYfK;YcM){XyytT@R0ag6s$uw{ZwO}6wiqgN^j28h#I3S0=CJT3YziJAu&GSI(BEF*"
    b"b6_P5WBMJ2wX3x?xK5syeqtzH^uDr&XH|m2@+h_Xqf6>H=pWyZ=4K2ScFt@u)V1$I0Rw*dLN?TX)!gGdlU=Nlz%W!qu?cp>xwhbZ"
    b"5!;w82KCrxitFq{7P6t5JzB7$df1KP2fcowf8;u8=PD?M*^(Uw?tJwUF{rc!MrwF$A*=@awq#DgSGVm)psZL4!x$5z^G6Il(USxW"
    b"waI0%DJe_o6rOTbjh8Z0aH5+a$A;k07e8NM)OoA0cIPb0hPnu=O+lZ;2zH}jmWroYL_c24=b(wv*)hgP4D`^{fT0KDq5zr(zRdxn"
    b"(Rn(m5&03x7Y3p>&SqU3Z|#Ok`Dk%dG$^erjHJlHd=)&7;4gj&8UV2oh9So)n05Vxff*suZfGFBsHfnLe{11r%X+XK&;07{{7Cne"
    b"z{<>3P?LsL+1d^2YPF+m)Y@0`knM@3uqhcSeSdFTog)1+PM=f|wHbyf@fL%Q-u(xL9;Cf4F>*Xp&^gh>jk(H#jJXnqF;~GY>lOpO"
    b"hKn<Wjt87x9U~)M?+#rU8q*ASdo(8g>2P&`fhh-mzK9w0t=&+=lSedPW%lGpjGBX{s733Dqii+QKh{5UB@Bb6MTJ@WfPt=4j;m2H"
    b"=xu?)>D^Zhj5?a#KQoN+)3aMoXw6&&HEE_jTMX)bVa(y8<`o7LrGTNo%hAoEZjt^O9<L|{oIx{brae21)Qk7zJuzyd#Z2>tE|Pa%"
    b"wDlv30)~oYFMNhg;z!&xX?qOPAJ79v^0Omg6nk>}i2(<x_=7n57k)a;l`sr9?9-%e><0f1UFU`Q!j$>N8wZwB&H+OmcAJc6lP*+5"
    b"A(n=57<M*$@(H7+8j?=4(#$K2(OST07?|siB&tXG)9YM`i7`!?3=`WOM(=TQH87UpQo_?ZBPc9htge30t5d0e#)Z*k8g-m4A284!"
    b"DiI^eB3w$`YD}{<R=40-qpq6K;rJQG@Kum$OLqMmjM|>hs(E0bE?QR@xYhCA6x2NOu^MV0I$RzR$FNnHw&Vi_hVSHvk&3KVLyw?b"
    b"!)mC*Ztw8{L$#utA)g5bUj<X-wreB7!#6Tt4SQlBKe)ok8v48sdOYDd$lr<T_{~jA#>AMbV2a#!Z6s(NrW#II99O(D=IR2r8qAlK"
    b"qUy}{sI=;z;TUwRf@%<d!eF=?aZ?(t2B{^y&i0xkZGTrSXz|s+3cyAn<6{`phV*Lkvc=G#jiQM1;S9YnS}XY-JT`R}#70jVhKeZs"
    b"&jVwwf-CVJBk>3aJ*K$PN>eZgKLiM^6nkQ7VyJ@l;rXx5z6$J0yv3+ZS3hn_?PK*|jYdVCOTbXa@R)+B`u{VK=dv8wxeBhtTl1ws"
    b"N~S2Hbr3H+b3DS40*0j${e&Hf_0Kp{alQ(sK_4*G4sebbH2PxFRw7;B*TABLVK^Gx`s1D>XZ_=05-{3SUT9F;bvjjhbt9axRux#J"
    b"?)6tj3(i|aRZE(^`eqpNGfH+0e0-i5wmMrYiZXwpsIYn#^c6;_9L!h3I~H~Nq66cAirg^Vns(c$-D)uA>cmYMW7TPnmb+TszNq;t"
    b"BavfZpp~a+M?O|TMVJ3|7&bqN1BUgH_@=0x7)Ugo7*kxQ_H3;v2A1@=DJlY`tTttgP>1DS;i39!sGS&<JzJdJhLCFyZ&!n>R9PHt"
    b"X;FE^YDlo6tRYhFeFg}ls))iH_oTJ2f{AY1wV%~rcSHk5;l<c^bwg$FTVXNVuv`ApCXDGvBPKa8^3)oL?iK^L?R$7M9N`lBbr#Ql"
    b")fue5Fe-{%v;9oZ{GS0^fpcY?tDy2?EA%hIpgM=AJTMTpadU-L_jj~$Va!!f4EczWhPQIRFygcG^Le(O-<~;RB$AB^28NoeA$(!X"
    b"RZy9+7207m3_V<g(nM+T8X?|6309QVLzQ;e4K-H-rz>3HajwD?+p#s~1rM1-O=)Tsm$FgIcpvn5?n$W58vTHBn$2(wtb$?K_jVXa"
    b"?B$o+gZJv{Sm`SYb3ITbJn2eKp`U03JSpZPn8<7?FkcE7i<3=iU++l^`ici{MP__3Y$V_~i%fG7vWZL^Tk9p6!kCc(<FyKwbR{?("
    b"Y<Lqzj<-k^5#s>UTnghb<t3AuEeE>pN*Pf$@CN;AIfyw#ZLGe1J?EAsi~>wBTDbg~j)j24@JA5Lby@67Ykl!{?a2Pb&;z8{IKJtB"
    b"DFfjjas!d6yr#r^gWjmVS7aa~zj_Hxqx#&!f~bUc@k3S-hW-O~OLxUMIyr~zIS2#H{g%oz$$^f;#p9P~KMJRPZnF(-g5YjnD#JnO"
    b"ScpSzw$?P)Ipi>;Tk4X8N|vxBm^Df#32xOT;v0!Li3!f0r1X`v>VICBB=yQ5o+Nq(bn++36#^exvlnL}F^LWo*`pLa=~7-4o7CqT"
    b"i<h%8eOul=HX29bLgt}3nE0o$?^!2Cfy!3Mq(^oQwZ(=P=l+*bdY197d#S|NemoF{7v3>jlx`?<F{b={KtcXs^u@s&=M@2kP%sTB"
    b"%(=AgqJmj}iKm!|*_OE&bMIu=-;0NP=G#T#@U5!{#3hdwd;qm-12qv}6%6`I$j6;1lpO_?!Vf4St+gdeUc5>??2+9!N)~%u$Wid="
    b"lJ6+u@>|Czl+qSGS(xHcX<_g2WMPOeRqGi~(m4u7{3WCb6IKQyQrS^Zdf9b81EovJ5ryxM%H7^-u6+bq5m<~=4-|ZQryB|%THR=m"
    b"LTE|%R{V!uNx5fQ+LfH%i6PwC!^=aCg5iD%H~-OXF;T=-so8fo*Lb1KW0C3S6r1MkZEcp&*NMw<>Ki0S!C*htzq9efWf&;JpHMpG"
    b"I1C8aLt9&+^qTtHNzr&*<0v|;E$nJe`Gz8gfw67dABO5kw?$f{x3)5I#8N1rB%Thajpc<@WZxV|5mzPKw%y1IyS}g}S~j7ydi-2n"
    b"0e*)#n8-HDg@Ta`XooQrIv3;Ewk=A<+X`h-;^(y5pbU@yjiSm%<juDklOZxj7T-|j7rt%#RpDcF=&P_zZDHcne$-GIs>BVqgQwVH"
    b"Dgq`@+U87@AqR>{&khAwVmaECUO4#HxO3HTcD5Hv!BnH}zBL9_WDF~wC_JTSqGbMv($o#?e;GxU+=j0_Q50|Z#h;8B4H=V)ZzwLm"
    b"STM<3!>_?xT@)mw#~a{wJy1`(pv=|<D{@TP#_wOrJGo47<Uo-<iuL+XiQSGG6ZgfcSX_|%3ngh}*2L|KlHwoZY%0qbxotv&1^a}8"
    b"yz%)i-G!oF*&;%>xhVXWm1K`}9vj5?{c-SJD6UEvE-iU`9OCYBT~re_SY2rlhUC5d6;d}wRVyDT`1CgAWTFrsD6&U^%whOu51o&t"
    b"uM9sC{Dk^OfoInbl!gy&;wY!!VB4%)Ws5>Z8l4f=h0<s&97@7aTo25zAJK7<?eO9-O(SEp$PHyUimlc5IIMO*aM32hD<?sJ{d|NO"
    b"7mCFJ^^g_8hoYuviZc$u;bW~fD1S>B6{&xhLWe&|TWE8sskHLmA;Ftwoty<Dv@q$!Sj_g$)i@UGU&f+8x4(6W1d-}#Z#zD9<U5NT"
    b"ELg3vXK76R%z9re+<9SIiu&z?-r@oYI{a_Eaf^S*jYSS^>hh6Ae+m+u;i3@HYF%>EVAYea7Yk#&12x|x1Yj6LJeyYY+_fn<gZ3=2"
    b"@}#<0V;4(X*%n<BsX>dlSuj0OFrPmcJ9=jS?6De?QcB)?{Y~B#>G3Oi+ODjep3I?fR_!Dnk<0#~0S+7tAjX1BlDQTWa!Z0*yjsfh"
    b"mCsv(r50W-iu4*#s-Ty+9w;gm#V{NNLt<>BK=}bB<7#go(bMj$2p%b}Uh`{zYVMc|>HA}!Uc^ysv*bX*|FJz0Nv+nE<GXtD{F$>i"
    b"imDJUSv^tIWf}Ia$waXiFvwP9qTpyW6#LE=1xX_=VS`#0S;$HOjNhrd{Wf~MQ|XR^DN2}>b3<|Q#fauD%HQnaz|j^rLVM)}ODfnP"
    b"d9#$F2dgV{saODn%En@n!v_m?i2rpg>dL(hi+ZrtT23YlKA!W9g$@a>v}Z}LLGD-JyqNE9V-|4!(Q8=}9{oB|7$3^w9r1GP7xt=-"
    b"J&K;g<#-(HZdmZ0ymGaBZtwd2n*?&(=tg3@#Rs2k(>=tMUJ+vdt&2$z@U$xx3XUB7NjgayKGPaW#Yy<kYPRqGKVpzjG5"
)
DIGEST = "7ecaa91cd00f5d44055bbc875b70f7e33ccdef25daf0443ea439c1d5e74f4f92"


def require(test, message):
    if not np.all(test):
        raise ArithmeticError(message)


def read_results():
    raw = zlib.decompress(base64.b85decode(DATA))
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "embedded data checksum")
    pattern = (r"Result (True|False) " +
               " ".join(r"\(" + op + r" \((-?[0-9]+\.[0-9]+)\)\)"
                        for op in ("ldec", "udec", "ldec", "ldec")) +
               r"((?: (?:\(-[0-9]+\)|[0-9]+)){8}),?")
    rows = []
    for line in raw.decode("ascii").splitlines():
        m = re.fullmatch(pattern, line)
        if m is None:
            raise ValueError(line)
        ints = tuple(map(int, re.findall(r"-?[0-9]+", m[6])))
        rows.append((m[1] == "True", *map(Q, m.groups()[1:5]), *ints))
    require(len(rows) == 400 and sum(r[0] for r in rows) == 1, "record count")
    return rows


def geometry(rows):
    mirror = [(flag, lo, hi, e, ep, -v, -u, -t, -s, -c, -d, -a, -b)
              for flag, lo, hi, e, ep, u, v, s, t, a, b, c, d in rows]
    records = rows + mirror
    grid = np.array([r[5:9] for r in records], dtype=np.int64)
    box = grid + [-1, 1, -1, 1]
    require((grid % 2 == 1) & (abs(box) < 6*256), "source grid/section margin")
    require((grid[:,0] <= grid[:,1]) & (grid[:,2] <= grid[:,3]), "empty source")
    edges = []
    touches = 0
    for i, record in enumerate(records):
        _, lo, hi, e, ep = record[:5]
        require(-64 <= lo and lo+1 < hi-1 and hi <= 64 and min(e, ep) >= Q(1, 1024),
                "angle/expansion")
        u, v, s, t = box[i]
        meet = (box[:,0] <= v) & (u <= box[:,1]) & (box[:,2] <= t) & (s <= box[:,3])
        for j in np.flatnonzero(meet):
            if j <= i:
                continue
            touches += 1
            require((i < 400) == (j < 400), "branch contact")
            U, V, S, T = box[j]
            require(v == U or V == u or t == S or T == s, "interior overlap")
            require(max(lo, records[j][1])+1 < min(hi, records[j][2])-1, "cone overlap")
        a, b, c, d = records[i][9:]
        succ = np.flatnonzero((a <= grid[:,1]) & (grid[:,0] <= c) &
                              (b <= grid[:,3]) & (grid[:,2] <= d))
        require(len(succ) > 0, "no successor")
        edges.extend((i, int(j)) for j in succ)
    return box, np.array(edges, dtype=np.int64).T, touches


def down(v):
    return np.nextafter(v, -np.inf)


def up(v):
    return np.nextafter(v, np.inf)


class I:
    """Binary64 closed interval, componentwise for arrays."""
    __slots__ = ("l", "u")

    def __init__(self, l, u=None):
        self.l = l
        self.u = l if u is None else u

    def __add__(a, b):
        return I(down(a.l+b.l), up(a.u+b.u))

    def __sub__(a, b):
        return I(down(a.l-b.u), up(a.u-b.l))

    def __mul__(a, b):
        ll, lu, ul, uu = a.l*b.l, a.l*b.u, a.u*b.l, a.u*b.u
        return I(down(np.minimum(np.minimum(ll, lu), np.minimum(ul, uu))),
                 up(np.maximum(np.maximum(ll, lu), np.maximum(ul, uu))))

    def scale(a, positive):
        return I(down(a.l*positive), up(a.u*positive))

    def mag(a):
        return np.maximum(abs(a.l), abs(a.u))

    def spread(a, r):
        return I(down(a.l-r), up(a.u+r))

    def zero_hull(a):
        return I(np.minimum(a.l, 0.), np.maximum(a.u, 0.))


def rational_interval(lo, hi):
    a, b = down(float(lo)), up(float(hi))
    require(Q(float(a)) <= lo <= hi <= Q(float(b)), "rational conversion")
    return I(a, b)


root_scale = 1 << 56
root_num = isqrt(1201 * root_scale**2)
root_lo, root_hi = Q(root_num, root_scale), Q(root_num+1, root_scale)
require(root_lo**2 <= 1201 <= root_hi**2, "sqrt(1201)")
K2 = rational_interval((9 + root_lo)/20, (9 + root_hi)/20)
K3 = rational_interval((9 - root_hi)/20, (9 - root_lo)/20)
INV = rational_interval(1/(2*root_hi), 1/(2*root_lo))
BETA = rational_interval(Q(8, 3), Q(8, 3))
DEN = 128
H = 1./DEN
ORDER = 8
CAP = 150
SUB = 1024
TILE_SCALE = 32


def standard(a, b):
    return a+b, K2*a + K3*b


def normal(x, y):
    shift = INV*(y.scale(20.)-x.scale(9.))
    half = x.scale(.5)
    return half+shift, half-shift


def field(state):
    x, y, z = state
    return ((y-x).scale(10.), x*(I(28.)-z)-y, x*y-BETA*z)


def dot_bounds(box):
    a, b = I(box[:,0]/256., box[:,1]/256.), I(box[:,2]/256., box[:,3]/256.)
    x, y = standard(a, b)
    zdot = x*y-BETA*I(27.)
    m, M = int(np.floor(-zdot.u.max())), int(np.ceil(-zdot.l.min()))
    require(0 < m <= M, "section transversality")
    return m, M


def tiles(box):
    cells, ids = [], []
    for i, (u, v, s, t) in enumerate((TILE_SCALE*box[:400]).tolist()):
        # Mesh widths in original grid units, finer near the singular leaf.
        width = TILE_SCALE*(1 if 213 <= i <= 229 else 2 if 190 <= i <= 250 else 4)
        covered = 0
        for a in range(u, v, width):
            b = min(a+width, v)
            for c in range(s, t, width):
                d = min(c+width, t)
                require(u <= a < b <= v and s <= c < d <= t, "tiling corners")
                cells.append((a,b,c,d))
                ids.append(i)
                covered += (b-a)*(d-c)
        require(covered == (v-u)*(t-s), "tiling area")
    return np.array(cells, dtype=np.int64), np.array(ids)


def norm_bound(x, y, z):
    return up(np.sqrt(up(up(up(x*x)+up(y*y))+up(z*z))))


def enclose_center(boxes):
    centers, radii = [], []
    for b in boxes:
        c = .5*(b.l+b.u)
        centers.append(c)
        radii.append(up(np.maximum(c-b.l, b.u-c)))
    return tuple(centers), norm_bound(*radii)


def picard(start):
    """Full launch box; strict Picard inclusion before a tube can be used."""
    deriv = field(start)
    widths = [1. + H*f.mag()*1.5 for f in deriv]  # proposals only
    for attempt in range(10):
        tube = tuple(b.spread(w) for b, w in zip(start, widths))
        ranges = tuple(b+f.scale(H).zero_hull() for b, f in zip(start, field(tube)))
        ok = np.logical_and.reduce([(s.l > t.l) & (s.u < t.u)
                                    for s, t in zip(ranges, tube)])
        if np.all(ok):
            for v in tube:
                require((v.l > -256.) & (v.u < 256.), "Picard range")
            return tube
        widths = [np.where(ok, w, 1.5*w) for w in widths]
    raise ArithmeticError("Picard inclusion failed")


def series(start, degree):
    """Enclose (h^k/k!) times the kth Lie derivative of the coordinates."""
    x, y, z = [[v] for v in start]
    for k in range(degree):
        xy, xz = x[0]*y[k], x[0]*z[k]
        for j in range(1, k+1):
            xy, xz = xy+x[j]*y[k-j], xz+x[j]*z[k-j]
        rhs = ((y[k]-x[k]).scale(10.), x[k].scale(28.)-y[k]-xz, xy-BETA*z[k])
        for coeff, f in zip((x, y, z), rhs):
            scaled = f.scale(H)
            coeff.append(I(down(scaled.l/(k+1)), up(scaled.u/(k+1))))
    return x,y,z


def growth_factor(path):
    ymag, dz = path[1].mag(), (I(38.)-path[2]).mag()
    radical = up(np.sqrt(up(up(81.+up(ymag*ymag))+up(dz*dz))))
    u = up(np.maximum(0., up(radical-11.))*(H/2))
    require(u < .5, "growth factor range")
    # exp(u) <= 1/(1-u+u^2/2-u^3/6), Taylor with signed remainder.
    divisor = down(down(down(1.-u)+down(.5*down(u*u)))-up(up(up(u*u)*u)/6.))
    require(divisor > 0., "exponential majorant denominator")
    return up(1./divisor)


def hull(v):
    # Four corner trajectories in the last array dimension.
    return I(np.min(v.l, axis=1), np.max(v.u, axis=1))


def poly_path(coeffs, prefix):
    # prefix is an exact dyadic in [0,1]; enclose all normalized times in [0,prefix].
    value = coeffs[-1]
    for a in reversed(coeffs[:-1]):
        value = a+value.zero_hull().scale(prefix)
    return value


def step(center, radius, error):
    point = tuple(I(c) for c in center)
    launch = tuple(hull(v.spread(radius)).spread(error) for v in point)
    full = picard(launch)
    # Picard refinements for the trajectory launched at each numerical center.
    # These auxiliary points belong to 'launch' too.
    ctube = tuple(I(v.l[:,None], v.u[:,None]) for v in full)
    for _ in range(2):
        ctube = tuple(v+f.scale(H).zero_hull() for v,f in zip(point,field(ctube)))
    low, rem = series(point, ORDER-1), series(ctube, ORDER)
    ends, center_paths, ranges, hull_coeffs = [], [], [], []
    for coeff, extra in zip(low, rem):
        series_k = coeff+[extra[-1]]
        value = path = series_k[-1]
        for a in reversed(coeff):
            value = a+value
            path = a+path.zero_hull()
        ends.append(value)
        center_paths.append(path)
        # Bound corner separation at a COMMON time, by coefficient differences.
        hs = [hull(c) for c in series_k]
        width = 0.
        for c in hs:
            width = up(width+up(c.u-c.l))
        ranges.append(width)
        hull_coeffs.append(hs)

    new_center, roundoff = enclose_center(ends)
    corner_exc = up(radius*growth_factor(center_paths))
    worst = np.max(corner_exc, axis=1)
    spans = [up(w+up(2.*worst)) for w in ranges]
    # Gruss covariance inequality for four barycentrically weighted corners.
    defect = up(up(.25*spans[0])*norm_bound(spans[1],spans[2],0.))
    corner_hull = tuple(hull(v).spread(worst) for v in center_paths)
    factor = growth_factor(corner_hull)
    excursion = up(factor*up(error+up(H*defect)))
    pad = up(worst+excursion)
    path = tuple(hull(v).spread(pad) for v in center_paths)
    return (new_center, up(corner_exc+roundoff), excursion, path,
            hull_coeffs, pad)


def clearance(path, initial):
    x, y, z = path
    a, b = normal(x, y)
    initial = initial & ((x*y-BETA*z).u < 0.)
    # Also require this reproducible margin whenever the plane is excluded
    # solely by a horizontal coordinate. The margin is an exact dyadic.
    margin = 6.+1./1024
    outside = (a.l > margin) | (a.u < -margin) | (b.l > margin) | (b.u < -margin)
    return initial | (z.u < 27.) | (z.l > 27.) | outside, initial


def launch(cells):
    cells = cells/(256*TILE_SCALE)
    # Tensor-product corners 00, 01, 10, 11, in the original Lorenz coordinates.
    a = cells[:,[0,0,1,1]]
    b = cells[:,[2,3,2,3]]
    x, y = standard(I(a), I(b))
    center, radius = enclose_center((x, y, I(np.full_like(a, 27.))))
    error = np.zeros(len(cells))
    return center, radius, error


def crossing_audit(box):
    cells, ids = tiles(box[:1])
    require(np.all(ids == 0), "first rectangle audit")
    center,radius,error = launch(cells)
    for k in range(34):
        center,radius,error,path,_,_ = step(center,radius,error)
        x,y,z = path
        if k == 0:
            require((x*y-BETA*z).u < 0., "initial descent")
        elif k <= 30:
            require(z.u < 27., "before first-rectangle upcrossing")
        elif k <= 32:
            a,_ = normal(x,y)
            require((a.u < -6.-21./128) & ((x*y-BETA*z).l > 0.),
                    "first-rectangle crossing location")
        else:
            require(z.l > 27., "after first-rectangle upcrossing")


def integrate(cells):
    center,radius,error = launch(cells)
    active = np.arange(len(cells))
    initial = np.ones(len(cells), dtype=bool)
    times = np.full(len(cells), CAP*SUB, dtype=np.int64)
    for k in range(CAP):
        if len(active) == 0:
            break
        center, radius, error, path, coeff, pad = step(center, radius, error)
        ok, next_initial = clearance(path, initial)
        failed = ~ok
        if np.any(failed):
            # Find a certified prefix of the first inconclusive step.
            pieces = [[I(v.l[failed],v.u[failed]) for v in axis] for axis in coeff]
            lo = np.zeros(np.sum(failed), dtype=np.int64)
            hi = lo+SUB
            while np.any(hi-lo > 1):
                mid = (lo+hi)//2
                partial = [poly_path(c,mid/SUB).spread(pad[failed]) for c in pieces]
                clear, _ = clearance(partial, initial[failed])
                lo, hi = np.where(clear,mid,lo), np.where(clear,hi,mid)
            times[active[failed]] = k*SUB+lo
        active, initial = active[ok], next_initial[ok]
        center = tuple(c[ok] for c in center)
        radius, error = radius[ok], error[ok]
    return times


def split_tiles(cells):
    u,v,s,t = cells.T
    x, y = (u+v)//2, (s+t)//2
    require((2*x == u+v) & (2*y == s+t) & (u < x) & (s < y), "dyadic split")
    children = [np.stack((a,b,c,d), axis=1)
                for a,b in ((u,x),(x,v)) for c,d in ((s,y),(y,t))]
    area = sum((b-a)*(d-c) for a,b,c,d in [q.T for q in children])
    require(area == (v-u)*(t-s), "subdivision area")
    return np.concatenate(children)


def flight_times(box):
    cells, ids = tiles(box)
    minima = np.full(400, CAP*SUB, dtype=np.int64)
    # Scouting thresholds just decide which inconclusive tiles to subdivide.
    targets = np.zeros(400,dtype=np.int64)
    targets[217:226] = np.array([944,967,1000,1044,1050,1041,994,966,944])*DEN*SUB//1000
    leaf_count = trials = 0
    leaf_area = np.zeros(400, dtype=np.int64)
    for level in range(5):
        trials += len(cells)
        times = np.concatenate([integrate(cells[k:k+512]) for k in range(0,len(cells),512)])
        refine = (times < targets[ids]) & (level < 4)
        u,v,s,t = cells[~refine].T
        np.add.at(leaf_area, ids[~refine], (v-u)*(t-s))
        np.minimum.at(minima, ids[~refine], times[~refine])
        leaf_count += np.count_nonzero(~refine)
        if not np.any(refine):
            break
        cells = split_tiles(cells[refine])
        ids = np.tile(ids[refine],4)
    u,v,s,t = (TILE_SCALE*box[:400]).T
    require(leaf_area == (v-u)*(t-s), "final leaf coverage by source")
    require(minima.min() > 0, "nonpositive flight bound")
    print(f"{leaf_count} upper-branch leaf tiles, {trials} tile integrations", flush=True)
    return np.tile(minima, 2), leaf_count


def potential(times, edges):
    # Integer Bellman-Ford for g_i <= g_j + tau_i - target.
    # First bracket the minimum cycle mean in integer flight-time ticks.
    scale = 10**6
    src, dst = edges
    w = times*scale
    def feasible(target, unit):
        cost = times[src]*unit-target
        g = np.zeros(len(times), dtype=np.int64)
        for _ in range(len(g)):
            new = g.copy()
            np.minimum.at(new, src, cost+g[dst])
            if np.array_equal(g, new):
                return g
            g = new
        return None
    lo, hi = int(w.min()), int(w.max())+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if feasible(mid, scale) is None:
            hi = mid
        else:
            lo = mid
    # A minimizing simple cycle has length at most the vertex count.
    # Recover the exact mean and independently verify a potential for it.
    mean = Q(2*lo+1, 2*scale).limit_denominator(len(times))
    require(Q(lo,scale) <= mean < Q(hi,scale), "cycle-mean reconstruction")
    unit = mean.denominator
    target = mean.numerator
    g = feasible(target, unit)
    require(g is not None, "missing feasible potential")
    tight = [[] for _ in times]
    for i,j in zip(src.tolist(),dst.tolist()):
        slack = int(times[i])*unit + int(g[j])-int(g[i])-target
        require(slack >= 0, "edge certificate")
        if slack == 0:
            tight[i].append(j)
    # A surviving path in the tight-edge graph contains a tight cycle.
    live = set(range(len(times)))
    for _ in times:
        live = {i for i in live if any(j in live for j in tight[i])}
    require(len(live) > 0, "missing attaining cycle")
    return mean/(DEN*SUB)


def audit(box):
    """Independent high-precision RK4 interior points, including tube midpoints."""
    from decimal import Decimal as D, localcontext
    require(np.finfo(float).nmant == 52 and np.finfo(float).maxexp == 1024,
            "binary64 required")
    tiny = np.nextafter(0.,1.)
    require(tiny > 0 and tiny+tiny > tiny and .5*(tiny+tiny) == tiny,
            "gradual underflow required")
    with localcontext() as ctx:
        ctx.prec = 55
        root = D(1201).sqrt()
        beta = D(8)/3
        h = D(1)/(DEN*32)

        def f(state):
            x,y,z = state
            return 10*(y-x), x*(28-z)-y, x*y-beta*z

        def advance(state, d, dt):
            return tuple(x+dt*y for x,y in zip(state,d))

        def rk(state,dt=h):
            a = f(state)
            b = f(advance(state,a,dt/2))
            c = f(advance(state,b,dt/2))
            d = f(advance(state,c,dt))
            return tuple(x+dt*(s+2*t+2*u+v)/6
                         for x,s,t,u,v in zip(state,a,b,c,d))

        def inside(state, ivls):
            for x,ivl in zip(state,ivls):
                require(D.from_float(float(ivl.l[0])) <= x <= D.from_float(float(ivl.u[0])),
                        "independent trajectory enclosure audit")

        for i in (0,221,399):
            a0 = (int(box[i,0])+int(box[i,1]))/512
            b0 = (int(box[i,2])+int(box[i,3]))/512
            # Exact dyadic radii and center launch. Use a nonsymmetric
            # interior test point to exercise nonconstant bilinear weights.
            r = 2.**-17
            a = a0 + r*np.array([[-1.,-1.,1.,1.]])
            b = b0 + r*np.array([[-1.,1.,-1.,1.]])
            x,y = standard(I(a),I(b))
            center,radius = enclose_center((x,y,I(np.full_like(a,27.))))
            error = np.zeros(1)
            aa,bb = D(a0+r/2), D(b0-r/4)
            state = aa+bb, ((9+root)*aa+(9-root)*bb)/20, D(27)
            for _ in range(12):
                center,radius,error,path,_,_ = step(center,radius,error)
                for _ in range(16):
                    state = rk(state)
                inside(state,path)
                for _ in range(16):
                    state = rk(state)
                inside(state,[hull(I(c).spread(radius)).spread(error) for c in center])


        # Independent point returns. Bracket each crossing in physical time,
        # reject outside crossings and refine by fractional-step Decimal RK4.
        samples = {}
        for i in (0,220,399):
            l,r,b,t = (box[i]*SOURCE_SCALE).tolist()
            u,v = l+3*(r-l)//8,b+5*(t-b)//8
            aa,bb = D(u)/(256*SOURCE_SCALE),D(v)/(256*SOURCE_SCALE)
            state = aa+bb, ((9+root)*aa+(9-root)*bb)/20, D(27)
            for _ in range(32*EVENT_LIMIT):
                after = rk(state)
                if (state[2]<27<=after[2]) or (state[2]>27>=after[2]):
                    lo,hi = D(0),h
                    rising = state[2]<27
                    for _ in range(45):
                        mid = (lo+hi)/2
                        at = rk(state,mid)
                        if (at[2]<27)==rising:
                            lo = mid
                        else:
                            hi = mid
                    x,y,_ = rk(state,(lo+hi)/2)
                    shift = (20*y-9*x)/(2*root)
                    a,b = x/2+shift,x/2-shift
                    if max(abs(a),abs(b))<=6:
                        samples[i] = (u,v,Q(a)*HIT_SCALE,Q(b)*HIT_SCALE)
                        break
                state = after
            require(i in samples, "Decimal reference return absent")
        return samples


# Closed hit boxes below are stored in units 2^-24.
HIT_SCALE = 1 << 24
RHO_UNITS = HIT_SCALE >> 12
EVENT_LIMIT = 256
SOURCE_SCALE = 1 << 20


class SectionGrid:
    """Occupancy counts of elementary closed cells of side 1/128."""
    def __init__(self, box):
        require(box % 2 == 0, "section lattice")
        grid = box//2
        self.x = int(grid[:,0].min())
        self.y = int(grid[:,2].min())
        nx = int(grid[:,1].max()-self.x)
        ny = int(grid[:,3].max()-self.y)
        vacant = np.ones((nx, ny), dtype=np.int32)
        for l,r,b,t in grid:
            vacant[l-self.x:r-self.x,b-self.y:t-self.y] = 0
        self.prefix = np.pad(vacant.cumsum(0).cumsum(1), ((1,0),(1,0)))

    def fits(self, bounds):
        # Positive-area query, with precise floor on the lower side and
        # ceiling on the upper side. Closure supplies the four query edges.
        l,r,b,t = bounds.T
        s = HIT_SCALE//128
        l,r = (l-RHO_UNITS)//s-self.x, -((-(r+RHO_UNITS))//s)-self.x
        b,t = (b-RHO_UNITS)//s-self.y, -((-(t+RHO_UNITS))//s)-self.y
        p = self.prefix
        valid = (0 <= l) & (l < r) & (r < p.shape[0]) & (0 <= b) & (b < t) & (t < p.shape[1])
        ok = valid.copy()
        l,r,b,t = l[valid],r[valid],b[valid],t[valid]
        ok[valid] = (p[r,t]-p[l,t]-p[r,b]+p[l,b]) == 0
        return ok


def nf_check(box, edges, nf):
    count = 0
    for i in (nf, nf+400):
        successors = edges[1, edges[0] == i]
        for j in (nf, nf+400):
            l,r,b,t = box[successors].T
            u,v,s,w = box[j]
            require((r < u) | (v < l) | (t < s) | (w < b), "C7 closed rectangle contact")
        count += len(successors)
    return count


def select_interval(arr, idx):
    return I(arr.l[idx], arr.u[idx])


# Tensor cubic interpolation on the four Chebyshev extrema in each source axis.
# All floating interpolation arithmetic below has explicit absolute error bounds.
DEG = 10
SMALL = 2.**-960
GUARD = 1.+2.**-40


def pos_sum(v, axis):
    """Upper sum of at most 256 nonnegative binary64 operands."""
    return up(np.sum(v,axis=axis)*GUARD + SMALL)


def cubic_launch(cells):
    # Exact dyadic tensor grid at 0,1/4,3/4,1 along each initial interval.
    l,r,b,t = (cells/(256*SOURCE_SCALE)).T
    node = np.array([1.,.75,.25,0.])
    aa = l[:,None]+(r-l)[:,None]*node
    bb = b[:,None]+(t-b)[:,None]*node
    x,y = standard(I(aa[:,:,None]),I(bb[:,None,:]))
    center,rad = enclose_center((x,y,I(np.full_like(x.l,27.))))
    return np.stack(center,axis=1),up(25.*rad.max(axis=(1,2)))


def point_product(x,y):
    v = x*y
    return I(down(v),up(v))


def nodal_jet(state):
    # Stored coefficients are binary64 witnesses. Enclose their actual ODE
    # defect at every collocation node, including coefficient rounding.
    x,y,z = [[v] for v in (state[:,0],state[:,1],state[:,2])]
    low = np.zeros(len(state))
    for k in range(DEG):
        xy,xz = point_product(x[0],y[k]),point_product(x[0],z[k])
        for j in range(1,k+1):
            xy = xy+point_product(x[j],y[k-j])
            xz = xz+point_product(x[j],z[k-j])
        rhs = ((I(y[k])-I(x[k])).scale(10.), I(x[k]).scale(28.)-I(y[k])-xz,
               xy-BETA*I(z[k]))
        mismatch = 0.
        for store,f in zip((x,y,z),rhs):
            target = f.scale(H)
            ck = (.5/(k+1))*(target.l+target.u)
            store.append(ck)
            residual = I(ck).scale(k+1)-target
            mismatch = np.maximum(mismatch,residual.mag().max(axis=(1,2)))
        low = up(low+mismatch)
    return np.stack([np.stack(v,axis=1) for v in (x,y,z)],axis=1),low


def move(v,src,dst):
    return I(np.moveaxis(v.l,src,dst),np.moveaxis(v.u,src,dst))


THIRD = rational_interval(Q(1,3),Q(1,3))
SIXTH = rational_interval(Q(1,6),Q(1,6))


def chebyshev(v,axis):
    # Inverse cosine transform at 1,1/2,-1/2,-1, including both endpoints.
    w = move(v,axis,-1)
    a,b,c,d = [I(w.l[...,i],w.u[...,i]) for i in range(4)]
    outer,inner,du,dv = a+d,b+c,a-d,b-c
    coeff = [(outer+inner.scale(2.))*SIXTH, (du+dv)*THIRD,
             (outer-inner)*THIRD, (du-dv.scale(2.))*SIXTH]
    return I(np.stack([v.l for v in coeff],axis=axis),np.stack([v.u for v in coeff],axis=axis))


def cubic_step(state,err):
    jets,low = nodal_jet(state)                     # tile, coordinate, time, a, b
    mag = abs(jets).max(axis=(1,3,4))               # tile, time
    require(mag < 256., "nodal polynomial range")
    # Beyond order DEG-1, only -h F contributes to the normalized defect.
    rev = up(np.cumsum(mag[:,::-1],axis=1)*GUARD+SMALL)
    tail = up(up(40.*mag[:,-1])+pos_sum(up(mag*rev),1))
    nodal = up(low+up(up(H*tail)/(DEG+1)))
    cheb = chebyshev(chebyshev(I(jets),-1),-2)
    coef = cheb.mag()
    masses = pos_sum(coef,2)
    alias = 0.
    for axis in (2,3):
        univariate = pos_sum(masses,axis)
        yz = up(univariate[:,1]+univariate[:,2])
        for i in range(1,4):
            alias = up(alias+up(univariate[:,0,i]*pos_sum(yz[:,4-i:],1)))
    defect = up(up(75.*nodal)+up((2.*H)*alias))
    # Bound the spatially constant coefficient and the nonconstant modes separately.
    coef[:,:,:,0,0] = 0.
    variation = pos_sum(coef,(2,3,4))
    base = I(cheb.l[:,:,:,0,0],cheb.u[:,:,:,0,0])
    neg = pos_sum(np.maximum(-base.l[:,:,1:],0.),2)
    pos = pos_sum(np.maximum(base.u[:,:,1:],0.),2)
    start = I(base.l[:,:,0],base.u[:,:,0])
    ref = I(down(start.l-neg),up(start.u+pos)).spread(variation)
    paths = [I(ref.l[:,i],ref.u[:,i]) for i in range(3)]
    startwidth = up(pos_sum(coef[:,:,0],(2,3))+err[:,None])
    launch_box = start.spread(startwidth)
    picard(tuple(I(launch_box.l[:,i],launch_box.u[:,i]) for i in range(3)))
    excursion = up(growth_factor(paths)*up(err+defect))
    path = tuple(v.spread(excursion) for v in paths)
    # Reanchor the next interpolant at rounded numerical endpoints.
    node_end = I(jets[:,:,0])
    for k in range(1,DEG+1):
        node_end = node_end+I(jets[:,:,k])
    new_state = .5*(node_end.l+node_end.u)
    err_per_node = (I(new_state)-node_end).mag().max(axis=(1,2,3))
    # Use the 1-norm for vector errors and 25 for interpolation in two axes.
    new_err = up(excursion+up(75.*err_per_node))
    return new_state,new_err,path,jets,excursion


def interpolation_matrices():
    from math import comb
    # Nodal values to spatial Bernstein coefficients, with exact rational inverse.
    nodes = (Q(1),Q(3,4),Q(1,4),Q(0))
    matrix = [[comb(3,j)*u**j*(1-u)**(3-j) for j in range(4)] +
              [Q(int(i==j)) for j in range(4)] for i,u in enumerate(nodes)]
    for i in range(4):
        k = next(k for k in range(i,4) if matrix[k][i])
        matrix[i],matrix[k] = matrix[k],matrix[i]
        matrix[i] = [v/matrix[i][i] for v in matrix[i]]
        for j in range(4):
            if i != j:
                a = matrix[j][i]
                matrix[j] = [v-a*w for v,w in zip(matrix[j],matrix[i])]
    spatial = [row[4:] for row in matrix]
    require(all(sum(map(abs,row)) < 8 for row in spatial), "Bernstein conversion norm")
    temporal = [[Q(comb(i,j),comb(DEG,j)) if j<=i else Q(0)
                 for j in range(DEG+1)] for i in range(DEG+1)]
    def enclose(matrix):
        entry = [[rational_interval(x,x) for x in row] for row in matrix]
        return I(np.array([[x.l for x in row] for row in entry]),
                 np.array([[x.u for x in row] for row in entry]))
    return enclose(spatial),enclose(temporal)


SPACE_B, TIME_B = interpolation_matrices()


def apply_basis(v,matrix,axis):
    w = move(v,axis,-1)
    result = I(0.)
    for i in range(matrix.l.shape[1]):
        term = I(w.l[...,i,None],w.u[...,i,None])*I(matrix.l[:,i],matrix.u[:,i])
        result = result+term
    return move(result,-1,axis)


def bernstein_hits(jets,err,path,grid,save=False):
    n = len(jets)
    # These bounded slopes are witnesses. Each modified horizontal coordinate
    # agrees with the true AFP coordinate at z=27.
    m = [I(.5*(v.l+v.u)) for v in path]
    dx,dy,dz = field(m)
    fa,fb = normal(dx,dy)
    d = .5*(dz.l+dz.u)
    slopes = [np.clip(np.rint(512*(f.l+f.u)/np.where(abs(d)>1,d,1))/1024,-4.,4.)
              for f in (fa,fb)]
    # Linear functionals of the nodal Taylor coefficients.
    x,y,z = (I(jets[:,k]) for k in range(3))
    a,b = normal(x,y)
    offset = np.zeros((1,DEG+1,1,1))
    offset[:,0] = 27.
    off = z-I(offset)
    u,v = (w-I(slope[:,None,None,None])*off for w,slope in zip((a,b),slopes))
    vals = I(np.stack((u.l,v.l,z.l),axis=1),np.stack((u.u,v.u,z.u),axis=1))
    iv = apply_basis(apply_basis(apply_basis(vals,SPACE_B,4),SPACE_B,3),TIME_B,2)
    ctrl = .5*(iv.l+iv.u)
    require(abs(ctrl)<4096., "Bernstein range")
    rad = (I(ctrl)-iv).mag().max(axis=(2,3,4))
    # de Casteljau has at most 18*10 nonexpansive averaging layers.
    # Their cumulative binary64 error for |control| < 4096 is < 2^-30.
    rownorm = np.stack([up(2.+abs(v)) for v in slopes]+[np.ones(n)],axis=1)
    pad = up(up(err[:,None]*rownorm)+up(rad+2.**-30))
    owners = np.arange(n)
    good = np.ones(n,dtype=bool)
    saved = []
    for depth in range(19):
        lo = down(ctrl.min(axis=(2,3,4))-pad[owners])
        hi = up(ctrl.max(axis=(2,3,4))+pad[owners])
        maybe = (lo[:,2]<=27.) & (hi[:,2]>=27.)
        require((abs(lo) < 2.**30) & (abs(hi) < 2.**30), "dyadic hit-index range")
        hb = np.stack((np.floor(lo[:,0]*HIT_SCALE),np.ceil(hi[:,0]*HIT_SCALE),
                       np.floor(lo[:,1]*HIT_SCALE),np.ceil(hi[:,1]*HIT_SCALE)),axis=1).astype(np.int64)
        fits = grid.fits(hb)
        if save and np.any(maybe & fits):
            saved.append((owners[maybe & fits].copy(), hb[maybe & fits].copy()))
        bad = maybe & ~fits
        if not np.any(bad):
            break
        owners,ctrl = owners[bad],ctrl[bad]
        # A complexity limit requests reintegration of a smaller source tile.
        busy = np.bincount(owners,minlength=n)>24
        if depth==18:
            busy[owners] = True
        good[busy] = False
        keep = ~busy[owners]
        owners,ctrl = owners[keep],ctrl[keep]
        if not len(owners):
            break
        # Split the axis contributing the largest horizontal variation.
        weights = [np.max(abs(np.diff(ctrl[:,:2],axis=i)),axis=(1,2,3,4))*(ctrl.shape[i]-1)
                   for i in (2,3,4)]
        axis = np.argmax(weights,axis=0)
        blocks,index = [],[]
        for j in range(3):
            sel = axis==j
            if not np.any(sel):
                continue
            arr = np.moveaxis(ctrl[sel],j+2,-1)
            left,right = np.empty_like(arr),np.empty_like(arr)
            left[...,0],right[...,-1] = arr[...,0],arr[...,-1]
            for k in range(1,arr.shape[-1]):
                arr = .5*(arr[...,1:]+arr[...,:-1])
                left[...,k],right[...,-k-1] = arr[...,0],arr[...,-1]
            blocks.extend([np.moveaxis(q,-1,j+2) for q in (left,right)])
            index.extend([owners[sel],owners[sel]])
        ctrl,owners = np.concatenate(blocks),np.concatenate(index)
    return good,saved


def regular_batch(cells,grid,samples):
    state,err = cubic_launch(cells)
    active = np.arange(len(cells))
    initial = np.ones(len(cells),dtype=bool)
    above = np.zeros(len(cells),dtype=bool)
    passed = np.zeros(len(cells),dtype=bool)
    audits = {j:[] for j in samples}
    for _ in range(EVENT_LIMIT):
        if not len(active):
            break
        state,err,path,jets,pad = cubic_step(state,err)
        clear,initial = clearance(path,initial)
        z = path[2]
        check = above & (z.l <= 27.) & (z.u >= 27.)
        good = above | clear
        if np.any(check):
            idx = np.flatnonzero(check)
            cross_path = [select_interval(v,idx) for v in path]
            approved,boxes = bernstein_hits(jets[idx],pad[idx],cross_path,grid,bool(samples))
            good[idx] = approved
            for which,hb in boxes:
                outer = active[idx[which]]
                for j in samples:
                    audits[j].extend(hb[outer==j].tolist())
        done = above & (z.u < 27.) & good
        passed[active[done]] = True
        above |= z.l > 27.
        keep = good & ~done & (err < .02)
        state,err,above,initial,active = state[keep],err[keep],above[keep],initial[keep],active[keep]
    return passed,audits


def audit_hit_union(hit, box):
    # Independent exact slab sweep on the source rectangles themselves.
    l,r,b,t = hit
    l,r,b,t = l-RHO_UNITS,r+RHO_UNITS,b-RHO_UNITS,t+RHO_UNITS
    rectangles = (box*(HIT_SCALE//256)).tolist()
    cuts = sorted({l,r} | {v for row in rectangles for v in row[:2] if l<v<r})
    for x,y in zip(cuts,cuts[1:]):
        line = sorted((s,w) for u,v,s,w in rectangles if u<=x and y<=v)
        reach = b
        for s,w in line:
            if s<=reach:
                reach = max(reach,w)
        require(reach>=t, "direct union sweep of inflated hit enclosure")


def regular_images(box,edges,rows,samples):
    nf = next(i for i,r in enumerate(rows) if r[0])
    require(nf==221, "normal-form record")
    nedge = nf_check(box,edges,nf)
    # A connected upper source branch has regular points returning to each
    # of two disjoint branches. This locates the H3 cusp pair in the AFP N.
    l,r,b,t = box[:399].T
    u,v,s,w = box[1:400].T
    require((l<=v) & (u<=r) & (b<=w) & (s<=t), "upper branch chain")
    require((edges[1,edges[0]==0]>=400).all() and (edges[1,edges[0]==399]<400).all(),
            "opposite target branches")
    grid = SectionGrid(box)
    ids = np.array([i for i in range(400) if i!=nf])
    cells = box[ids]*SOURCE_SCALE
    leaf_area = np.zeros(400,dtype=np.int64)
    audited = set()
    total = trials = 0
    for level in range(18):
        trials += len(cells)
        passed = np.zeros(len(cells),dtype=bool)
        for k in range(0,len(cells),256):
            tile = cells[k:k+256]
            source = ids[k:k+256]
            selected = []
            for j,(l,r,b,t) in enumerate(tile):
                point = samples.get(int(source[j]))
                if point is not None and l<=point[0]<=r and b<=point[1]<=t:
                    selected.append(j)
            ok,hits = regular_batch(tile,grid,selected)
            passed[k:k+len(tile)] = ok
            for j in selected:
                if ok[j]:
                    i = int(source[j])
                    _,_,a,b = samples[i]
                    match = next((v for v in hits[j] if v[0]<=a<=v[1] and v[2]<=b<=v[3]),None)
                    require(match is not None, f"Decimal first return outside C6 boxes, record {i+1}")
                    audit_hit_union(match,box)
                    audited.add(i)
        total += int(np.count_nonzero(passed))
        l,r,b,t = cells[passed].T
        np.add.at(leaf_area,ids[passed],(r-l)*(t-b))
        if np.all(passed):
            break
        if level==17:
            raise ArithmeticError(f"C6 maximum depth, records {np.unique(ids[~passed]+1)}")
        cells = split_tiles(cells[~passed])
        ids = np.tile(ids[~passed],4)
    l,r,b,t = (box[:400]*SOURCE_SCALE).T
    expected = (r-l)*(t-b)
    expected[nf] = 0
    require(leaf_area==expected, "regular source coverage")
    require(audited==set(samples) and len(audited)==3, "sampled return audit coverage")
    print(f"C6 rho = {Q(RHO_UNITS,HIT_SCALE)}, {total} upper regular leaves + mirrors, "
          f"{trials} tile integrations, depth {level}; C7 {nedge} successor incidences",flush=True)


def main():
    np.seterr(over="raise", invalid="raise", divide="raise", under="ignore")
    rows = read_results()
    box, edges, touches = geometry(rows)
    m, M = dot_bounds(box)
    print(f"{len(box)} rectangles, {touches} touching pairs, {edges.shape[1]} edges; "
          f"{m} <= |z'| <= {M}", flush=True)
    samples = audit(box)
    crossing_audit(box)
    times, count = flight_times(box)
    regular_images(box,edges,rows,samples)
    optimum = potential(times, edges)
    decimal_scale = 10**18
    decimal_ticks = optimum.numerator*decimal_scale//optimum.denominator
    tau = Q(decimal_ticks, decimal_scale)
    require(tau <= optimum < tau+Q(1,decimal_scale), "decimal mean bracket")
    tau_text = f"{decimal_ticks//decimal_scale}.{decimal_ticks%decimal_scale:018d}"
    # log(2) = 2 atanh(1/3) with positive geometric tail majorant.
    q = Q(1,3)
    log_upper = 2*(sum(q**(2*k+1)/(2*k+1) for k in range(20))
                   + q**41/(41*(1-q*q)))
    bound = 2 + log_upper/(log_upper+Q(41,3)*tau)
    factor = 10**12
    ticks = -(-bound.numerator*factor//bound.denominator)
    hi = f"{ticks//factor}.{ticks%factor:012d}".rstrip("0")
    require(Q(hi) >= bound and Q(hi) < Q(67,32), "endpoint")
    print(f"{count} sub-boxes + mirrors; min tau_i = {Q(int(times.min()), DEN*SUB)}; "
          f"exact cycle mean = {optimum}; tau* = {tau_text}; upper bound {hi}", flush=True)
    print(json.dumps({"interval": ["2", hi]}))


if __name__ == "__main__":
    main()
