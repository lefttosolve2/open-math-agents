from fractions import Fraction
import base64
import bisect
import hashlib
import itertools
import json
import lzma
import math
import sys
from time import perf_counter

import numpy as np


def subsystem(columns, steps):
    """Perron seed of the shears wholly within one block, in each charge."""
    index = {x:i for i,x in enumerate(columns)}
    all_words = np.arange(1 << (3*len(index)),dtype=np.int32)
    pop = np.bitwise_count(all_words)
    gates = []
    depth, long = steps[-1]
    for x in reversed(range(depth)):
        for advance,t in steps[:-1]:
            y = (x+advance)%depth
            if x not in index or y not in index:
                continue
            jump = t-(long if x+advance>=depth else 0)
            for l in reversed(range(3)):
                a = 1 << (3*index[x]+l)
                b = 1 << (3*index[y]+(l+jump)%3)
                selected = (all_words & (a|b)) == (a if x%2 else b)
                dest = all_words[selected]
                gates.append((dest,dest^(a|b)))
    q = np.ones(len(all_words),dtype=np.float64)
    for step in range(28):
        for dst,src in gates:
            if step%2 == 0:
                dst,src = src,dst
            q[dst] += q[src]
        scale = np.zeros(len(columns)*3+1,dtype=np.float64)
        np.maximum.at(scale,pop,q)
        q /= scale[pop]
    return np.log(q)


MOTIF_BYTES = (
    b'{Wp48S^xk9=GL@E0stWa6aWAK|L5!p;n`U4{#^iEKhfjY?{KZ~@L}N4Ygemmn#U3>*?^b5>H?<W$8AG=$ZyOq<mOr<+`Y*wPZZu(SEaH+tywnX'
    b';X}pPr=2s@C#O18v9EAYflc(>M;|xE)2CVmXkKFAA)pw7sMI+gyG<!UL|rNi|Acy_e)v>Ft#a!|qiZ{Bz)`=y2e*2cWZ$^O(U3`tlxYQX)7Ffu'
    b'<hMqaiuCnw5i4Rl&;>1lHXj213F|euMRo1@F<cdMI4*IH8Bdr73kxzXO34svfI2+3g4c!M;5Oc>pfMXNtEs6E4BS<Vfi+Q3Gr!N5X7>8S!az`a'
    b'afk?9M4Tg_*t`!TY29CoGS*YJ{O?Q~)OT>%?kx=2LPlVGW#7glG``;KcYeF#ko0;CRMcVERiAqM`|OZ0R0e=Jb8puT&l-'
    b'd0IPxD}8q<1&mVhy>)Ou44T;&bzDmHb%Ly!bKKwcrF1)lX8!lAJg?HXH_c0xPcPJOSo3#CQ!=}uvj>?+ioSe;kBWZQTPq(rVi#pnxc6&~fc=6}'
    b'Y-'
    b'NX!rbXU>aOELhg4IgF1#GB9+lhEQ;X8Wn|pZ*r7+i7_*V{(*@;y}H>+ANnH1P8U%51Lh=o|9Y+TAaij2I|Te4bxt%cD&s`gG_`L$Wl&{%AiWDh'
    b'6V~YW8dUY$&vHX#!Ed4rH~f@ua4s@p8pV>!23r9Rs5`ToeAh+$(*peKLysiSXGb{r(u%ov|Eeb&1sB~XU#`e0t~Jr7WsIXFR}AVk-'
    b'2LMnie1LHah|wVtK6)xC{7(_BD{}0ymc3T#bvYsWb#b!h|~<Rz$fMoFtMXgElS!nWu+<{OkbGTE~dx<2(u{p;5}Kj1#=kEEp<B71PRqsMR;<g1'
    b'`HfZl3u~r!k5u!^d7DUcT3(;D4efH(Sn5%`*y|<0BXR9p>r&mgL~MI(wP02*9Ycjh*LOT332z;1cv-C#GC-'
    b'6r2M!P*CmDQzCdBw=BHqm+IHk{KgYhnN2kuK{nV&Tq!>QUt0Mc;J@GwPzQ8BX9pz9~@htPI?euSGaJ0lT|2N~gZU0O`7RNfCb*>9Jb7&C-'
    b'0l6w!f}MP1*{ZeU!Ck4kwJAFPV*RNf!`4zYKwzi(&Ta%2#_?3Y+bc>_N9vgr3#<sI=l7`n(ln`_kzNT0HA#uJD|H&(r9EB^Eojb=-'
    b'QnLu17$Ze(}F-UR<NvjK7R%z#j46D3ua!DPn91ibQtf~N~&|Wky^l2O~S+MGZZjkXps$G$Cna$-'
    b'j^E3mks)!Xz+YVCVVnsl>6p}my_e(vtW+P=Jd^IkD~S<0p>@7)w<f%@wy5{&r3$uSw+>IJATFNx=U{DDW2X0vZsJ~)^#BxDbC4Tq&V@^G-'
    b'SheGljoWaqximY)PSk7|2Dv2<bL-'
    b'>A9|k8$Bp6<@=<C#~wBRzwJ#Lf@YoG5h%pOy^FwQ{?%1IkBr?>XI1M#{_;n)*0pH#5NBH}4gYF@t4zJ*H0-'
    b'#YbJUP%cD>&2!ZP?2_MJT+`y$w?`x!qQ1(2p%UPL%q0|er*T{Sfl6ZZXD1voZn4Thefdxi!W;h;5g*8uGTTv6~A^zQ<<Y=|qod0<fRGINMI6n&'
    b'prK)i)Sl~|DDl49zIfC2V5?spSC_v3f5h#cw<S>Jfa@c+N7jWrz6fb$Sf@9PFKD2IFx3!u|X#+Leu?P`(>pxn{i?p4pjFft}wo+4gnkNk?l&1r'
    b'hLs@?7q+lsk}BR5|4E6feC?<v8U%OHnCC!T!nu5rfV&&U8)ky|9^Kk&L2vLB8>zCjQHEIMxvKfZV+qK7h3XmYzLBb`CNgVec|5xJ~crZIb!da*'
    b'1d+308tKKz2*D|jlu-'
    b'R%RffEmQ%jgMCmL4Y|PHbBERT4*uA*E76?U8`_aOT1#H$JE^j4Oe+J$BJzK7d+(Kk{{AqplE6itubRCA(2C5KdFTV^XJaG>XPW*6(!`ygH6xh<'
    b'LuVXA|E%_M_K5!8``S^1jre8xnJ@VpYaHc%@)GDa*PUMP=keFKs7W+)*JQ-7g)a-'
    b'gCvsuQg>7hpk1xDGq4<iA)pzB3XhkDd|hI|JW2Nc&HN9zLqQC3;fip?9;-4)b6c{colJ^pF@B-'
    b'ojofX#+Y3~aP$bSM|3B3QuMcPcdO~TH>m6Nf;LAs|BI5+ethA1GS{m#iEa`dEAg%it^8sj=QZ>rmshN8^CaUdylQHQl)uD;uix+0)aWqZD!Q9B'
    b'%wKYTD<M7|?iA=#*iR=&e#^PPUp39?$3>lYb#{E-mILN}9%&)gi`!}ORvTO-nFp}6w9{5dtPt#+!?wes{-'
    b'x!xLlf8mgW7P>K*_tzovmkQ%A8i2N{Lz9)$_^mpO^eHe*2|YG5!Tv<!z{<tcL|M?p@b)S=H;?XwRI)tl{#EXj)yu0M~t048cvuVc+e$86}h3_i'
    b'zbD98hk734DgW@_e9_~<mrpbrEi(rUmav6Ut?lbiw2y11NzqtHCKLUN+#ql0FQvyA6`KR4N%B|=(oEfY1cChv}4m!EG6*(#C&>dvKfJnd;+%xk'
    b'ThMzF2<gAE+ahcKJd@4C@$=!D{CVjloDLordq)8m2|%G$-C0X4g!a$InKpbq1DJNy*eo8a5^8L5+xtlD_7~A$R{u$e|F(*didU|c#$OVJ-Wzwy'
    b'O(8XV0SLfDG>TNJD!(oG=#C625-R<ynrP)nL1pf+v|Va-4m+5we@TYy|QbFL4<|M{W<lTF0CBMpjmPOY5X)m&J;FS=<ui21-'
    b'j;$*{Kbaa!H)l9}90;bp%R2u<AD9r|I5q`cR$-8L*`3$?C3<qf{ICL$qI-zA!|iRtUE4;=!%Fap{ZTN#dM;jrM(O1i!tH1U^k^WW2`5*FLOf-E'
    b'af-?PKnWeuGUwNZ)QOev^XR!NK)xbDR3MZ9$N&P7M}yj|fBzRt{9h2*TAWRNze=meAtSa!-I=T-'
    b'E1jvEiJlvNp&CI(u62Af4<5APrkUpu!MV5#g&c7=2PghTJt1CVrs*&Y4Ug`c=O2W)`MWPywM|(9kIJbm}Yn96(cN%$;pX8ycO^?;bof`fuTmq%'
    b'QhBIw6ccZXy!5vB}--E`_Q`=}kxE{`D*Ky_g_z1+-'
    b'jt+<)uLNKJ3GUF!`8wxT3z6La_qdVvM9Q2*Sjsr|NM<#3t!<S6Bu_yD>Hg7i>PTrV?CF;)^O^%qIqrp$gIW!9-'
    b'YnX0n$&V?;ZBVSYuXwC^F>oc7OOD&x@`d@7nZ#e}azp^N!#zYs~bK@=lcnmijMPzdr_3I+|@V}=y{dY18*{?PeeT({TH8dYJk^%=&vAhIhRpHA'
    b'Grod@accULiaj5V@G44)aJoB+l>gRDlY@)P^a{CY5WNfsZu}wv$5}QGnEUt*RROCw$dB&$%RK=(uh!7oMcDBPp+&RuY_73_3(H$R&M(X0UwHV}'
    b'Y;YJ|5Pazj%2SX}p!5ZJCmmG$gu)m5<r}|%ge!QO0O$gC525w6Barw4bDUaPE<`C}kRe=C|{jPhfDo4}8TqPU-'
    b'5>u7xp&q1N@=1AXy~K(y=K<xA?Ffv*73n>Z1N%C=KJ(NPP6*U!rZQ<hC05gk&02a&$s$dAJZc7d@|vtU<&B}cnptzy@002xl5!W)JEbl09;GbG'
    b'R-'
    b'Z)^kSQA{i)YX<mi9ult@Pt0spsIJGrB}XF6lYoE0+v2yt~oP?(b9a)@O4ld#J(x#I)s$nU!c)Z!&0pg&Rb&69|aa2FWwX0&W53>OPtVh@R>sS8'
    b'XP6uM@s;F|^k`0p3bYJj~^9xXu`OtIxo0?WR2zT$>SWq-'
    b'^M!pd{c<)U;CN$&lVG2DyQaoaN%V<)8If#XS5HV%jMAZh5@Km_E14V*fLoP|}pyaN))p)D*+Ng0CwTjHadk_#n4RX!I;M2EHj#RjWF9T31Iii1'
    b'EOLl(|kp60Y7A5+qGj3|=2|bEcOK+E!a=rZ`>V5v6$1Q@`D?vj=!to~0Ty>B?t!?3sXWcpluq0V8%Yd~lozE+nzbi^Ic*a}Z{|Ww?l|*dX+OGX'
    b'TE>u1TO+Vpj{^>_5Z5P84d143?|{76+K!HL;06Hu2r;$e{8Xj<+L?#9Q(n1-KX%U=4Sp-~pj_@O@TX!py)M4?Zc-ssiO!8z~6|maVt_w6hoBG*'
    b'Bt=g|cK^m2O+hG5gJpM?cqPJ#jIun?PEXm9;W)+vz%;+sST~w9=DcV1rHZ`GD$KuRI*#(BfEge%cZ>cb?!8;|(4{gsZB<J}EI>aEYMBVO_Q_{l'
    b'1kH;mJ&gLxORliqy{as8+`^9&TTqb3$@Vz*MIyKar@Bt)apx=m}pYK7G?w*^bK*j3Da^7|KV%Z%SX~#aii*36`1fwVPLZWU6_q{(9~z5$aU!B_'
    b'=g;e2Q4FL94pLw$1<29@t)<8O97SyjF%mKJgp?86mHQp%y%%rHv(8cdfQJlZpnC2xYukvebmyR6QuqgwVLv)~`goB!3N@X=f*83=g{5pX@Fudb'
    b'2dl0G^-{iB^ERQHqL9?IdFbGn%LDGLFi?9#B`6TPLG2+B+Bl*1@a~KUpdvRRdBIIui%)>?1e)Ml$MK{_AXY1wS?-'
    b'T<<Rp<c2Q#RhW%bdvt<?#gN{YdYzI<Vn*cFO#o671!aZVZ+r|a!W52QSz`J$=~9mJUhJp6bTYkb5<}e+!TJc;@beh5uk3L((hJ#eseu~nOv;?s'
    b'd%Yzw+5U{k716H)V$pN{oDd+34i!KU=2nez3mb=MBj0A{P$6nil~I&B0nCq}ECJp{0y6!((sw5RVXqwnt6~f!s~LZmT$m<=1)ffrBc$qP#>0DZ'
    b'!W@=Ag-_WsOpeUnTZPnhDr!jH^ni8)A4&T)V)Iql1CPcgL!qqQvVd~jO5T5Ol%uOvAxl>)P>qP@M}a+ssildgW~7TdZSs=SBDR0c>NSy?_C!+^'
    b'-f4FfhSqqwf<EE&XNLp77*C0UkNB4#xyD17n+O0kV?V4^QEA&#k*OZMXo)6K_(ku9i9@D%hpaktJDKbJw3Vy9LOssL5T{_2(I^B1;?ls^qr5!|'
    b'SwhOIyuFb8t3)=^6nbw?*fC8V*fL|>{+lh-AeAG5DebnimB5{F82;o#G&k^hTR}M^oI5bPF($Lz=14>?qTpZ1-'
    b'Lw>8(zg~qWg&=RV){jHdX+TW4(cB)%TNm;<*1yDO&XaFq(3s9%1G)k=L0iR))fiH)WhanWBD<Z)88w4GWPKmg`J%;(u}(_6;I-'
    b'q3@LK%3o2*%Eu;P9?{EmCewfIEZCeNUycL!(Pqr+=37mikT3Q2OHaOQkG95Wv8)%_U<Bx{KTu8V~(k8U`4kyc-wQYoewhx6RDJxNGpTwk|+CeR'
    b'b#AQd^*Y6}x3xn23*cmlLS5mum6}oPeod_GMdz0rbpUX9hXwwd?5sI7{4eVc>8Am%(Mex2}--'
    b'4nGpRYY=0*_`!`)SuaX@mo^rQj8qk*l=Y#s~NNy)2*R66oG=sFh)EiqwWVf+4F>)_syT)G(Lu6!0>qr2Q+y9aDsqM`~Gr1@%c7kUxn8#wving9'
    b'KRPxD=EPNUe&;&kFsdfX+h8S0KP;cqIatvGLXQz@)?J+DJrOh>=mVM)CgG(pfT#hPbhjC^wRV_Qfe%^G5sKmUn>Y<CVU?N+_XL>OLosovWuDS2'
    b'exuDFUDW@6PLeR!>(9q5oc!TRfdvu@C`UnK<oi``qe?8+QQt>zKaYgN-'
    b'_1|MN5AYqk1s)l6uVScmop>)dCFmBo8gv>$v>#W>1BH9q!4gO*JVVfgH)aLRzE!~QShjvnWsHlE#HTIB7Rt4n3&ZQy8clE}x^a(8lhGGqAs?vK'
    b'ZFnjy`p&1&f~GkFuKLTC--k#+5}A(v@ModL-Rrv~MLFdY#eUElx_gVZ?JaY16s0EFL9j8to)`C-=7QmGuB4Vl{u-'
    b'^_H6_btWT<kLoGEMmq#j8pHpHq^!1jcTa~7y<8iKTnm8fbXmsC96Vx^48-'
    b'^M=%te`3j%fz$qg{rV2WVRweQ!<ExUxT|idduW1cNhC1C?&F7b>xI^#r{PEvebe7;@7o6SrSP6|}4qbhgon46hxYl%|C`$_~dS@anV!i%HN<n<'
    b'4RDa6ZXokE`?q(c!y#n#%T(&b`rJmql`i<eg4B?oR+yXHIfMpRv_+6mz>9fs4srCKR%q5mZ{dOKE$tEVUG*sl;<UH2KRYsAw!!toDS1k}mln>n'
    b'~75QH;8netxAWz82BWvObjrpM+BdjePKu)Sh@P~nl!Ir=fYz=SIrwXmVdMxoV>Q?e6KTE%nbQ+?91&l|Gt%02gFr8*ulCU@mXW$zX@h(`O5!Yf'
    b'G{-kxo-pdwd783S2(1Y#`k=cVbkR>nd${r&gU#XE6MTEbhI?jj5^acUKr;(7P;cc@4bJyPUn^H_TJ&e>IAPcVrqCA9qnN)#(9*E5}p!K+)DJ1W'
    b'(h()*KgkQWcLAtZz)qcrLW(aMVq5rZi#2-'
    b'z;N%qq5ae)zNl{Mb}$8u<#MD334qCEzH01G_kGZMM&9oTith~l%FPiVE(9rYwzR5g|ZDYhu7EToPRqlGFeO5ieFb^-'
    b'Kp!VsxNRWDr~ihA^mRt%OKjm+fj^W?NHEsxbS0l@4e@kRtnKR;_6-|a&0-5;r1RM2FaCKOZu)uWp~vnB;RFynZ+I57l;Gi19wi@`-'
    b'ubMuQoZpbZjs)Ph{MGB74u8@(TRp<5vxTeIaD5q<7p`)n{leoa#0-$u$?ic^!J}sm~M4>@X2R-B`C_hP082aH1%-'
    b't2|z+=c9(__7pCgV_GUZxzz*(qjkbO69_!#g5lWnPl!!|w&Zcz6uYLYXrBzlFV~F_+XDj<IRI#IFzc>X9&bB|!k70*mX6G`lRbY*}^yZuws?p}'
    b'rwu3E_O#;~9~1a<2}VJy$$DL>n81Ym{iw+`yG2)Ki^78W9XG<X#k1TH$!++6I!Qqv7T$5KWGt^WGJ1&ad$>?1jR{2bcvi$t=_cqyw5>h#^s_X='
    b'%i&=L+Ck0Fq!pdN3k&dfV&2*NNIX(`SJB!W6eoLQ*@mwFLUQRR9)n!=jNoMQ!aqF);nA)Y^ULFavyzy*&0%r02CTX{Bchp!B3oug|iXmexeFVL'
    b'c(;KmDx#dh<)4C#XdmqKq7^=9%Gcf%h`a2u==q1Em|lQN3`q0;2Ef(XZ870kOqV5rSZ!*?=x^{bLnE>@f*N;@UdeNv6A(a8A)hCbb8!lsF2u;f'
    b'Ls82<+d7b)udI_nOxUX#CAYKh7Yv+uqt^Qt{}$Lz5d)k!5SfIgcnuY6b{)pTt%aikOI8862*~hGdG<x|`x8Ob*oDRxDSFMvDh+hyMN|I8vtqKE'
    b'xSH8*?f}bpUdh=w@qCyG4q(m%eDs={+y6cdxTIVr(W662Jt5$u|>5UxD)vkITDRbR@CEr(@uy7-7Fxl4SyR^soT#%kKRU<^_{H9-'
    b'$8hW!eG%^FxEsAEX;d(^TPX7)>~TL;RoaZfw}UrHYt$4;pb#<p2?`0G-wS%o$U`Z>8kGx$|OEV|tbCo`31I7H`BrrRVv-z6dlY-'
    b'3s~pb)cR}k0IiWX?SFZsoeh-Gfnra=8cx2pLV1Z2c!6H;xDmArVeU#e6jAa9^CTf)}xkoDS}#}M7fQs5Giqnc`_zXhMQRK=U#U{6hJF!)(uU5d'
    b'pBrRj5hyVN52MTLII6RltX>G4z^~c$M~ay*8kRT;lrSo;MfpJy9=H~K3Q=d1dCLJNb|$YZ}}UAg)`fX<0fivp4Od85I2xt)l4y$d0qI8e};kU2'
    b'+|-YbwFhS6ftL@lesJ4E|zA>IM{<#S_4x?Xh@9I`b|FWU-qL#><7#vI?QuNfJY(YZ$n|_w9`J}ZuGNOo&sAt1IRZaPX=VFx8wtaZb%jwznedOV'
    b'(ui921|bIc^l}Wr0k~ZAo{2S!R#gFj0B*>Gp7&`AHPQD(X9l+55V_&**iYJ!D{}fknPV`OF1VuRhyADIqS5Vk6BIqv<~a<cw1wi#1i3*lm6i;;'
    b'cQsPGgVvs?XtY}-IIEEyA}(Rxi}EG7U4#ua#B*`-'
    b'|m%Jn)L#f>b~gQ7f%{wa5GxxV%^(4qSKJn44EwN%@s<e5}b@!KuBr=!3?xbxd$t3U6$yb3nky%cL+Av{r?g)pClEW@?a;^slFf`+7uO-'
    b'W}l43CAv=vV!InKD8et`R?utoiFDcd>t;jrx2O)CRff1`4NLKv(>BlN<LmcWhKcIu60@qO7PAcQShxEcUFEicE|EZMvKWKz6w7DD_RY)yC%P8T'
    b'@prHkwqkK(s}7u;hTu6K3;6-'
    b'7y*zlV!q01vqnwbPzEz+~6ON4t<{j$$FoHwQG=fr<Ht!977Qt=i*l~1ulW>S`(Pmdk%*oY?XwZ6$%d;#7(9uUIq@VX3`_~n7b&pK`G>hokX1IW'
    b'<JozB|gun7<ZD)vQI33rSyxGTzY{%0owdHJc$y}uiI?+(qBX`Oo-Ozjd>}}9*+|+u~fZTu16)}7~e!A_cD&Xfw4aukLz6K0=UI-'
    b'&#4c#iz<HEx_j#C|$f&O1822@_pf0CM8l&R%G|B}2<w_6CVC`X@b@R<}V^8QR89(m_jwB0Meu0lcIFIGn;bbtl8X9is_^W?tS+Z7qO23jiCzXp'
    b'pRLa0=2VZ@3e!p(Z-fveB|ZY$vGy4s~d8$zc0sOZxy&)Z0`e=cRPv5pX#ojef99vrjSE!&Vu-'
    b'6L*8M!&7Qs7hhmh2Q^_<Jj3WazK}OaM|`X5MkvGzeb~2zSL{arWtThy=R9p_<uERSX?t|h*Ii7<NNxf%w#TnqFPdrS1$itE_c(%I}+ARtfU9Z2'
    b'L7fshlXE>aG$Xc?a=40nm8A-'
    b'ia8s$t4OlJ=Yo;$d#Wla_Ad&gRkm5p)s`Y?9_M$6LV(RXCByj`tW>jHMN?xG@X>n0Xi{=O)Q1ngWUBfMBVGx<(1oJ;FM73LfYx(kN!*ygBbrg^'
    b'=fi!5nYxv8!iAR~o5%ba!?C@~OOqO(St$zK@7ilR9x$vQxI^LNVfFfGARp;EkBR1%s7zo9E-'
    b'R`6o%C>+XmEChxFh~Ta?4hB+ei|rY35<BF?mbQSCskd_$X(LYq5ID+&B|S<ZR18W_Xk;{Pf-YkWV330Nw?w4Z7`*vO;yjRzqE5Q?J<1(>1@^6)'
    b'_TAX>$Zexg|NLtJl|nH$R;tFDKI%x)6PvA*tW&vwf(Y>^k^A)*ZZDKJz8PTRypOA{eUoG|hZSO?bq|#@lt@v>!Ch(~5~%aR@+%v7xftzA{UOsg'
    b'P|ew-His42>=%FlL%`H4^JX7x!~u`_suQbw3-'
    b'jejP!LdiFN4)m?}soaR$XV07tbBbWb;0Ty28mZB$O*MoC_L!5G(oxAdA;`5hNf>%s&en4XI65D)mb{K}MZ~oKFR_eFzWLK!HTWa<KDDi<*2Pc7'
    b'u56^TXsu*@V=m{8#I;KgDsHb7)X-T7!B2`R_fmKCj^?>`sL1SH?Tp~{IWA!K*fo^de%Dgh^-z*(09^J|fNDfs<5A;H|jA1uX-'
    b'$E?es)sH3bvW@UU)nP6WFG!}4bYX8rDvJK9eI}T&UQKCd2K(r{YBqOZSIL;con#u%bXmbAmOffR!%xIPcM18d%rY-hFbULA=jg(w=BgIqm8Byo'
    b'ePME0J~)4<unq<-hs4*`@-'
    b'COJEh?w3aVNmnI2pLA+#9~AdNSJZt3`C$*SXx+!H5zayDg16X1bKW}C@L@Sq8gL5#01`~o^=UFG&=VVH?r#@q+MvIE18BKdzm$G8c7!#zO%<pO'
    b'y>imEW&-ZbYVL^;{abUs6>2iuQTmzWE$CcJhAUr$y1kXWpcT71X1SV(l@&9$z{vx7S6r7<rKmU=?R4>eDnrtY0=s2AS3fg#JeK=-qNqdC_>x0-'
    b';PAGQthUVU$yI0;`$RQ@_J2FZ`ab$+pzY;2X1JQQ3=3ETzXIJCOKOc8ZXX2A`8z{|@xAM&IUh!c%Od2up{zKEkNzqV2U0xtk@HqJ;)<q|aE${o'
    b'!M&L#FByOJ00;;~%5qv^I_1cKVNqAH*d*sCvmTye{R@KR6S&_bX2>U~-'
    b'7Hp#es`v%PO|B1n^;5j~2gIj2e$|PUP%Fk|u;}e}Zgz<{|1mh~@(yJP;A@gvUk2xgdW-0&y3BB#}UX%-'
    b'_t~So~26jDXO~D`2vaYF4)9Ir8xfh$cq(AIklgT##RN%MqBP<aHxZw9FU4@F)hT6`PJs#H9^Ow_Sk0J4##I+wlQX!b~Mr?2IsnxfjI+#H<RtL-'
    b'ONq+<$X|W;i;C_NtE=k{>aFp1|q0A_?_QWA&Qr2;&L&OtA3M*AZKrGCFo2TL{CD6}h$m9H%4WBR@yx}M|0dauB(iOihOJ-'
    b';&k0l=)^{as3F1Vf>n@>cy(&XKrAaxOCH+)3yd<A&(aMHeOP?-'
    b'm#8$ULT3euv7Wh+k&6wd51T>|#Q>npG4rt}HxV5BVdH0@N$^Vw~Mh14(wF|f&~H);7P`iiA&gNb5{sLEExu=P=JJwL<4p+w`|01)wK%~M4h8po'
    b'!{A2o|;mGzTibHJfoy3TKutuCK$RntpBb^d`}!`HTsxkKqd^~JQ^<O-'
    b'En5wUgQuSbB81%(aRO#Vwk+k(=lh$SG>#of>2W4fYNsG`%ONrF&bGG?efL*mAN_h48P=ul>le+u|1y+mpmJE$HbRMRr#A&|0LMl^4xQY2})#r{'
    b'$Jbz9QxU5h4#o_3HW^Tu&6c(KUP#nLGnSfYGvqMl$~B~Dl_iQTlC+!EJ)T<n=-'
    b'dMQ1b(q8TvSZgY4DNZzHQ{J^gLCvKon`Iyx`~L5{%o`$&kUZCjDz%6l^s&N0>~dM%tv|u0x)aC?^qL6{o0XsydOdoNs{p`ecD6(gp`>hzlm7F{'
    b'n$SxgZWgBG@aMSe&@Bj_wjF5KjAN*V74LXkWtMXf*|4CBog2u&$EMZ8&9MDDjR~9610RwuYYW)r&a5vbiVSN(gJ)fpNFV@LWf&#wJwn&19eYHl'
    b'LThS!=NC(4P63-'
    b'Ygdu?D&uK;$a6hZI!W;@s+p&skcvQykX8TVS)4#^?YEaWMp6(8PuX5*;&AAB|az5f#ZYl;)_T~DmqL_O>Z>lA2dg>UvinIR}CCuMX+p|Ms_W#t'
    b'Ztm{)NK23lj44Ai~ARz2?uSv%@jA2YXaM#H9hbkeprur_|Ml2#tS<p8lE>-'
    b'#LThkKZ8hVYf&rGzkhYc`CQsvD5FWvMJXWUl^uFdXM|5k9weqqL(a`{0IA04IY=K{YuUP)RL#o1htOAnjBkG-'
    b'*m)O+bn(Go|Xke@5#au64`Kv(f@Tn!+sxfR2NRThzRm@S*TM#Km#_7WjkoZ|ZnAxB(=dQC)~6#AF!IKVYzZIY%BSpaT|ovAt`jI^5QdD;p6urz'
    b'F6r6jy$Tfa6Ho`v(Z@|Y)$EvBm!9vqzYw=|*n@ky^YG+I@>Ic`ND>CQ2zmtP>G$v<y(`ZA_D8*HM9|FZ4YMZ(xV#=jnEO64bxc1*RGjRL}<j<m'
    b'&*zHW@&;_9Fyo9`4dt1p%YEx=VqMj%JmoBrbul8F>mx0$n&zCC*fieaIA3St=_q9;EJu#-'
    b'_f(0u>Jpme~ehByzvLfwe2=&v!QQPdKmO+4sEI(WqBvbT?l*9oKBAn;>GnTg?}Fu|RU4&8GFmN|wp@R&OOi2P_vBk^sR@kjBqL~UZHOJ7#N_B~'
    b'#jOl5pgu%flJj>Q5c@%%x<d1m`sS&|DBF$%VpyvSti9J9^pdJSoGl*#ls2y5E~RPuW(%sV%LcC0qXwP;({R>0}=+R_Q?w{nY!3h31k#6}`?E%R'
    b'O6ndTmZv;meE*^b6rWDrqWxTWWMFluMMEO>(q0=aOt#EA}6-3`&BIn-'
    b'#|+>6f?8JVLyr@^VaHj1SBZIt!O!+qor&=vrJ++bF?lCWDi^ad{&4OJ7>C~CtJt<4CzSxX@qZJC#u0#aMoVF+XqxqKsozb2@=z=ZrHezqW8FZn'
    b'M`)#OW0J)K|V`em6TobbRM07Ca9!?HX?{>u0)L@afsg3Ue3{J_OldwjS>To3Op9Kz;dEdCaq?EZ3OPv<NJg9?_bJi{o#R;uW93;W64_*ew&vNN'
    b'N<B$!LpkiEr(T*Unn{l~1;6HIJLq_FlS?^C0oP^*t}1TpFYG1=_ffMogBa8~-'
    b'wpRO#AS5fI5%xr+x;~H2;lhaeVFvbNQPTxv_J0;`9LXp&XeDL9vknzq(i^EoCO8Si_aZGX&mPBDN**|Tu#=7F`pP6$Hrf^wDWUGkLR)R>PxJ5P'
    b'eUSpfo{+H-Tx^bWhnv%wO9yE3N(B^SBw8{x9?zEb$O7-'
    b'Q7d6!m%EY|vu?lk4kIB#dh<hkuTD8=ie`FncS`u`4DM+$67#I|Ncmv{x#;MB%yj*&;f)uT>~bO-r>5$RrHj9U_Mt^h+7?J>d;7lrf-'
    b'17H=MUL!IEK**pJ`x4xd3+FxY>Ir336f(VrMy*;x(GV|LnU=}<UZ!e8ecAB*s}C#Va=EFPQ0!B!f0aOiV0qM-jw~|P-'
    b'%9}YSTA+Ke=pFQ_Hx&)rSsp;ro5FuE#V=+4H5&}F6JDp>uaJ~X19FhSdeJzs!+xaYjgsWy|3>|Z@$!j{FLAkIb5NB43x7Fmj^y(Er+&Lyd%o8P'
    b'TQfrMMP;GOO*>#T$>Nyu_hj_mx1bf?w+j?TCUWeA^WE(MsjtZ15Dk#3JsLX`qm7s@iWwiCNi_4x|P>X%uur>1E8;pY-'
    b'vQP!R%_4ILt&D(K1NsCujpKvjQ-ip7EOTU^nc%<2Xj3cq~FDz}+2W(90|%-'
    b'h3&T^J9T^8)7_BJM;0iYWE<o{pbLEG0OtwhS?UAe=wybhxhlY#E?l8k6@($!zQt5bQ0cPLynv}7Apl4u(EX_r%|_IRMBzy=I$_#w<>jHyq)8dW'
    b'xllA4+3s#a@z9Xc+N{>B~YjPdQ-'
    b'*w&f?lsPi8u)kwrugG^KC`LCmau%A9eC=f(xB1#9Dv@?l>kl|DrQ+B2AbbKNh|7zF>15mz9y(wb2F8ae)JRYz<wTCRlX$AJr~pbM~lpew|tyO)'
    b'@|E2Ia&HGFS*OA0|bikLcZY3lb36V&_4>xD8xg+OT1iie*GwP=5ufBiS+g&~%?7a+_%3Vj|4i~+@*rjBEf`&wu9vAobtd3A*j>-'
    b'Bl?wb@2KI08b;R@@!{Tg7B<DKvYil{B=Pq>Q0RgQo9;IDB8=WIt3(R|$xZ-6=cTl7uWjt|1<!V-'
    b'b%A4!Ck?LfTSoE;P>r!w@s+$xqNtt&@(UTO}<yK9xNGJNnu3iW7(x<yrYZRyvoY9FM|N#c=66ON>v}xce&BSVxZoGg{ksge2?w>9GO~+Is15wE'
    b'j#5Rt1b_Sc8K(&Lu;hdp)9D(<&1Z9QuzmK0YkX!31pPHKu;pE42j^$q&v$mDJ|T@y*|dV$MTW3mCds#2k-|UsoC}R-'
    b'ixl5Rk>r2eYk)Gd69)`_X0CLFl;=i4=Ik2d4-{OS+QG5wH%e5pYAU9iPP2KG>O^tpGGb5j!EPSqXqFi2Iz8*y-'
    b'RVgS#+odA#{2<7?S%Ee~5Dr*hUVU&4o)F>-'
    b'clbbje!M=?}+ypu5JW?VItGEM3y(!7u1%S%sI9c2_Gwhk1%oIW@zstaTqQ^b848b31Ws8rRSH7rA6!rq<-'
    b'Xz7;QP@D2olH2$PvS@%6P(j0Zb>@fp9^#0NiRsX7zLt?mw=c7Yg1C+D<NhrefDHc{^15C{jglY(8;f6EyTbc(%KQ?3ip#;xzjhQEH6Ri}XZO$B'
    b'!#9fz&=C+vQU0_Fn9T`Md^(3d;^%Ws(*ncSMKI&@FMl9>^lM&%U1?11B;6+8R*Ic?6%G}&T)E|L9w>(ZGOX;$aVe?UcoTsw$_l!O;;>BsWJe-'
    b'n<Qtt!WU`4WDzn<D?^R$<iy@k#FWVA^`vB6xwGURCj&v$qBFR`G%6T#!CqQqvATQAQk4?dE*<BJFbA$bOfT~d-'
    b'ZvrTntWVK3w2prE`^PuFv3oCc&R`}B0Cyf{0L}dSZ)si>7(_(NU+PC4HZ{Z%H<>xrH{4>9{Z;~5-'
    b'`7^%>4s`b#(RSozm+h%&qZ~JB}^k{)Pw?rfK}!0D0|;6V6|kNC5MV84#Y(>qp-'
    b'$|^mJ>?d<#>En?mEj*jUzNNJ7h8T7@=WK|Wg~RXnNzBTV`h6*Bp4lmjtgEXo#TBSeQg22jM#aH#ygW`0pl08&wV10{&uGZ8Q3I8(aO_FAJV@3p'
    b'l3<fLCrj+UwQwNx(0FVQs#v)BovkRQ|T4LyPdoA5PNhB5N4U3}|uz9>hJLurt15$o8A;KJ*Z8Dsr8dLvmc+^9cnjejruPxVUk3h(7!-'
    b'!&#cz?R|(?4`)(b{;$Fxglh&pYqKgmB%4d+-'
    b'^1YHM7d6WN?*muPa%l9(_^9FzHseu)QTg4{PssrF4|8{qad11DJ;=^7<)GUogIFuQKLJ6HO9EDO>m+YtES*<qeWT|Gg!FM9?yq^@qR^>+tatc1'
    b'x2AQLb*sutbMiDB8V~m%|4+YjWX5Xl>or;^%7wpm9s{<Dl*_HabVFf5hDt3M#Rs%1P2X4=6-'
    b'T2Y=6@_4GEa>W>I3y_vIZo%>vP?&gqO=Zy=qpm9YhhRtid(G>m&gn&~-V-AyTF_h3J+*ds%DN{5-'
    b'?G{jd^`+|Ajt$T}Tk&Cw$o7pRo)~!v>yI9IH_*haj?e^-8U0L1{5QaNsPw-2Lup#bJzzew^{|QqzFC-'
    b'|7!;A)Ga$|fEOem*jaE(mHudvG&@5?&1O^(LxDdJ7lsJ3A$pp_j57xF9IwU6zIL2Wj8)|EIRuFB7%?5S010Ecf@i&KzGBV@Z*-'
    b'tECI;Du5=)V9Gm0@#6MZhbsT()LO#k`j)ujN0iz{4uWPGKblt`+41P9+Yxh_^cq`cJ5=oG#u`CubUo1LgS@eiJZrG%;*N93}&8uQpcKe9nS9Zt'
    b'tD}0JyCoNeZXOWTQ$Y*aePJ<w9`8(x%DXuYs(~r0`~(tEaxL<;O5}g>xrQc1yJ^M;XqO{1p0CB348D`zf1Es{s25hqp|?@ka^*L4HfL)R7WY)N'
    b'3pb<vljlv3(qrI-5d+4E`Z$TyfQs7FVtIyv>%~?lK%0oI3Hbs5^;}QN@Z#bodaWI-gz0T3YnzQq-'
    b'v7T<0_X<Pcr%H#2LEY9t2TI6BD&*~EvXtgf~WCKcZA$1R|y#d)?!pFipt9X>%b*h`qU1Y%f?Sfl}mZ;TY7MZb=Xx6|d<J{pv(Io4v5wfw$a5B9'
    b'$KR%WnatD;y3{Dnb2$y2iLfF!7aF$XvB2P%tdeNbmwT+Z$zfF&}t`A2D;Ic+a;Azc)8ZFHrWf5eu}rH(-'
    b'N>BIYZw&IL8UmeG0w*I(>{E>ZrL$X_y$Cqb+eD|aPtdhBgmbBtN6bWJt7)wTU;6yTlZ5p|1<Fs-Ea*)THs-'
    b'vyJ@u^wiJ9eDB4s4<~ik%;$d6jz$eD`hkA{Jds{DW?;v8<=|dVW{&%9jLyFg}KLcp-'
    b'cfi?0Yr?H~$O9g%d$iCFztZ@K_;VVz3`;{c6&tD|!H@P*He%q&s%{%J==PfsKD-Maj8$#j+zY*%EIK-=-'
    b'#ox%SS=~73;I~ND}un*Nv&|qMiMhbh{K8e{Z$`|?S-dSI={R#z_9}v4-'
    b'lgZocBrvbmCM5CTaAW%BTRW}qjf6J6x4&xJ^I8+FI#0E>7tz`qP#RZ5j0r$c4Cu(ctE&A;)InUF%Z{Rv@!4}$jBd{EOM({8Q%dRmAPLi^pOCe?'
    b'-h%<2;;{gJ?}UT5g(|5N<vO#4jXwtqmv(xdSQd#R(je%J<@!u-)gP(QA7-'
    b'E>U~bKptd{?9w}XbCrgM}Ai#=UDCn!=@9I+=LO0GAgp#95fdC<KRl05|v!a(ZsbGH50Fb3O3FE${YS1JIWXI@mawg$N1&hIihr9qa>ubHVNJP='
    b'nRmlatf(yx6q(d67}Rv3wUY?fbRt@ItIqr3J`B@hbY=+HvW?3tC;XgThN*k;nfVK<PsFEhprUM!&vrqf(xo2QyLFU*RQHa5p!eL(DHqf%OVkSh'
    b'hQ9-'
    b'i8I5YZu*R^iXM!V?^yD0`r|{!owH{G*lEy$Bc`SIkYsULLJOpBRg1m~*T2HhQq*@LncS1TUrkhF43%T1*<<!IycYqdaT<r=@V#lenYnuuF@qDm'
    b'^`8+$UaDPV&e3ZwjI13RmFxzB9?8-6Dx838!q)UYj+AMJal$JKFGNg?<+xm})<geUzSg)Gg>w`*IxXD_g=@K+b?}rRYR?2Pb{-'
    b'f)fjp&Q;!XykU9kC}H$_pFdiL96Sv^v{Eo}ITk&R+HN{GG0k2K@}x*Z^m@Nw)QfW<rNC>mY<Jp<(!7meJaMRhqzHwLgCh&e4h;F)FBSh>j~}cP'
    b'C#G*h4Te!UE-tPUXj}D0m{E?#Y)#0SU$gNp3ch*x$t&m`Ui^%A?xuGs)-'
    b'oO^b0_}_B!NohKCON+95Ria6jAP*0EJL}HfQuGoTke)e#5RrV%pNaEZ6M6m`Z2*l^y>4Ff?7@gp}Y$(l<i5b)6=Iu8An`Na;)VGOs$w5U{(ps&'
    b'aDxovKNvL3JnSv?<A(RRzRn3GLfx61Lqx-5Z__UJVI~FF1jsfH#(hh^)}RXL8ST9%kYUTf%Bx%WqG$*^_xmaS_I;<TY7`GTK4`t-'
    b'!~1EH2;Dlr`pg)Qd8+rc_Zil-#^D2B`d6wo1C(Oo0@FoBK?JI&vk$TPPyiauK{m)UPSP-#|2>!c6SiQd`#hIkK8`|4;i)AX#Lg-'
    b'@{!1cYeJwOX%~}`mb}Kr^ZYPGt_Z~jKd_J<#i5hs5GjBmQN0v5auSBc<jH}X~TeZSa2mLc^6HmUeIelq54$NSXq#8Ql&S*gn(H?rj%=NJUJITT'
    b'wqY(875v1D83ivS5U9v%{$`AL%E|gU7y<Iw+fr74S6(%^ZaXr>XHAD{oMB1V-T|K5j%>}UV1!V;+4D0m&=X#aG!IT=YZ5I`n-'
    b'*)XY#}D_bk+8BjHGb#As?ukwP-J>uJf0B6I+_2jaSn)=KD)Jr<|mdsYRWeD+)vF8#I6yY)pmwEjF$5QioH9P?19$TE%P#N_bfyCk^(LR_(u$-'
    b'IeP-y*9$_zNPSFy`YOX#(2i!po|s+Qk-wLcjUAWmsP<GV;8b1zFM`fq%&Yku`)MMkNw?Vb6XeSP1a@^d+o~<d5(q7gBe2@%5OC5C8TvLno2?=!'
    b'{{5?bYHe{fq;u_}AF+bGM1QxUT?dl+?h-'
    b'Bu2@<tM}RSane@7)jE|#oTT&tB?P+5IV;f(9*iK}beUNF`w6pM5nq7iwr?%68B*NVfP;yX%X?ea@>p_i6V=*BLp}dmH)u;f>7joFfE}I1`rpA|'
    b'3)`Yr-WDv3>@{tUjYzn>@OiCqQ9_qe<*a38>0<>l67UykBr{LDmi#RtZR*PDi)Cn#sNt;p75@fUh-qCM1jVJT{=D0Itjv!5g4vZWRSUz)z>N5@'
    b'U&u67-'
    b'FF^`|5eIPSD{o}DFrOXP7u*PAmXVyo*F}=2h$m+S{6>tK7c)3!LH(bB_1c3e{3ARA0?a(WNunpdl5LV1V00tx>?<5msk(Lr{K3I(i|rpcw4g;G'
    b'S#dkqc4hV2NkO0ryhvQrnn2A!1W-'
    b'Wv9AvEOVoONzpE#xzekFm#P^ViE+|~2<DLSqJlpV=_~Ju;P{w?POQ0M{;E=Y?FSNGq*B}9Ea@<_4{zk5TdZn)I<VFRTj=ztD972nJv!t)8@aij'
    b'dr@;?7%3a4ah&xX|M9P(r!3SfU&QlFHYcbA&Dr?pr;$=W&l5qz>(dX}fYW{gw#O1vUzI?u&DS^;Ame=`aI#GH@q_WJ~Em0hT{rjlO1b;P#?66F'
    b'%YNHE=vTIetB0f;BwfT$jV2nmwF`SB8)N}ErN^N)lC>uq^1l)5rFPw4>O3@%g;|!!KRzA#P*o;TFKZU||NX|YV030s>%%0)`+_Gt33(OCGms%('
    b';stu)pqjf!B1mtfN3emH->nRCrRZNt=v~&1t=mbg6umW6t6X61s3YdZw!q?!--I{Vv@T2lxFJ^ZBn)%6x>2OUYjkI()`vnBr^c>3`YXjC*QPe<'
    b'J*;eV)3?A8WKX%N1*#X)pGN6xEW%4XF;AUna_cM{CG)oT<!bEwhWONbKHLPmni2XY;bAycs^;VA=eip>;Vo*ISG3kfjp<Y2ivUwlWs&aZFG{xT'
    b')t@i~Q2$tbHlG<EL`gsy)=(eUo>-m#>0T()V6CT?D3O#V!cawy>UgzRVQPgi-j9}%I9}>mYX*<M+&Kh#v69tOCCJnR1@pR0n??-'
    b'n|ALBv{YJJ9?k|RI_9<gaN>`2F_-'
    b'#rPfBxWqx<B%|CCN0TpBHHy=;e`S{(kJ)4kkT#dWgNX@S$IjcJ`B(oa?&zeV``h?iAr2ENo>#oW|kc?uo<X>U%zD{RPZtC;@UVPQfj~+;F)w&C'
    b'{(Qiq<%Qe>pd?+A#gpt=Lw^XNl5{^&l9hK1gZ(9@4lB5?=I`er7|uZGy`H8UhO6_0iI8V&VocEK^vLA(1;*%co;tW1`ykXp)>W2yk80Sr7XJtI'
    b'x<M_?#A&&?d_5RnBVO5$23ePInsFW`JVpy<s-`ALM;MVwu1Rb;x(G7aOA_i!OtdP2ud3wM5*nZ;d?xAvvtSTH(OgV)59OHn#kC-'
    b'1MQ3YWk=^iP?4Ic!C9T|Gnv<m5Dy#pMT^i$(<E0#ez-ZAQR%!HB6MOPK7!-'
    b'(c85c9?CneD<Q}LP1gOZ(F23HR6~d(Ig>l@b*PB<@WR_j<`HqI|GAre5%K+&6r@pX+pDu|3`Pp`E@TM0FUPyoymIEmVKZK{rxrmAb<q>Z@CG>>'
    b'z<1MOND|u%?TLD2Ey#g9^SF^55fu$2JwPEwgLhT%ts>p(~*fn9@n*L%HyZJcCH73%KHuj7W??Bxodcyl$FF~PzpGnRK^M4%p_|4fJK*>RV|2i4'
    b'PH1(k>baENTl<cTPi@fI9;uts{{xe{)m-'
    b'ueR^wgec>~KDY(M8Hco@q7=C#mX+pu{sJ6AXplRmljp@RpwU!Hdrk4z;}Ar#Sjn3V;ISURIYzpdeA7f1}zRqhC`2PfEBeeKA^O_U<8FBruSSc#'
    b'DaP2D?TM*Lfd2w_xRLQ-dHdi%>!j)uB?Qaa|$EA?UUio&dH5t_P}YFYb1!Unt%-'
    b'!4BxcEF@d4yJibYa#Y}piqZa@Yr5k~t9e$|8J2}pO3Nt?yMh=Ok@P1mln|)HJuCqM`fzf3>!Thks+>!@!UGmDlJX3W5J=eZd)JJU8>o&12jVha'
    b'kCPR3)-C1C{t@-53gHXM@iT?*8A*yweGrfz9-'
    b'QNS#+08D2Wpclx@Ya2+J)_tRDhwkF+qcv!j6Imss41nB<i2&;(^j4otj^$PWAsG5IsvV>}ethT=0UiYx-Ylxj%zA5&*&$g2tsEHY3c_afc!MM$'
    b'bO81`zaPHy1b^cNm{Vydwn|6~QEAoersyz(I*xBZHMq7CiBaX!>j#<kOH!k7zFNo=qVT6jFeI8-'
    b'w}a75K*<J&%yU=4l|SHm<s}1cRun#7q0{(i8aZ0ye}A(~kz@6X(K$lJAOSS=@<T56&sxvACoejUY4bW72rLK>+K%MrtExOT+C&4R1YZEv|B&Y='
    b'0{FEVY5fqen|OR_hRneg?D{>V}HocR!+`|AHXzN2#V<sm8a@_P3+&7IQf0S}A3r;HqUL=b?f;#mdFh{3IKboxSLrVD^neNzMq=FZp7-'
    b'|G^_@Z0i(#`IrBxHWRZ#y(R-G+@)@Ch^>WySOV`I_wOFd%m#i4NzNexzzx*PS5D&%pm6daW-pAWXotiZVmbJ)5Z1s5jtMG4!=9-'
    b'_UTw+(O64Hy?F_d(M-hYZm`5IRE5@}#i*`!6GrXz3YT7mHTY1Tenp($NLaW}XARO(r;E3(DnI3$u?m`8%#~V&(-bkvVyXYwNy<x`ST;y?num<-'
    b'bZgr61Y2*CawsW&Jqk7?ETq}KSr0Zn17yL2{g3#O^9~W<jye*&hWdnr5N2BV0T?sE0v^#|Ywm=<9B)&Wac#6tDKPOq?p07z!@U^R{efvwkHaC}'
    b'gSHG_7?m_+(nwI&(B@u~$hv-'
    b'7OZ{n1vd2QEe<CK}_+Od}X2ZB(OF|{@<GdzGSG!RDiS}Fu5hu4GawD+`}AvvBGT!dzVN&4b2c9!A}YobA^z5Zc4(pXOhcF12U2MN6edVakxlYJ'
    b'};#cgd#CXy<YO`Of>hg%wZudki(0mEmCbdSd^DNsdt6laekix;~6&)7JgC9R(8*Ybpem+vq?kGg*aR`aGqCDL<=nGq5kLlJyu!ri7jDNvXXE}o'
    b'+Dg=S2M*v03{4gOz}Gi=!;y7V)spv3!09EZ!%R`F?{NC`^rLOBuUaRUUMdbb)D1ER0He@^uZnUtIc=qV>1hS>U(mQnqP(THt3`d$H!Cw?b%Nd4'
    b'JHisb5SOeiRAzf~5eEjS5?e)139eAtR~3<T?etBY1OrV8?SP;O~<nvDR*y9KZNCpTUk^N}f)c=f0r$S2&>P6qqJTlg)frL4+jvUUxg-hi9xX9l'
    b'Jbn_fjn5nrXNv0!>T#wN4c7r}F;{&pL7yP4jx2wkE#6tt^IuMM52tc#-'
    b'MGyqCa65?PC?f|VK<q<6bMjCDV7Ax5X?Bu<xvS#lm{WpfoC{cBZ5laRqq17jEy0Mt;j>6G!0zFn%Ugl3_A8~m$8=Av30DcWrRSvibfrpT29txi'
    b'#!<{yC3&xCr0kGDpxut)7dpR(GCcW2Jqma*1gDK-'
    b'EyovN<s;IB<wdsqYxvdgr5qgI=mK5wPv(0qGQr)dyu3l;(;yi3zq{ZW`ClAbizNQ|yCCKPw-qG3Xp;tO?n)wM74j6gCJ{0b6OeROir|xMmq@W)'
    b'Z+RWC{`PA{h6g_3UrkO%~j_@nszCy(vMrKQvum7!gp?^s^I6g<uq2@>P{9m)O+Fc@0>8O>-'
    b'cexf5C#?T9bL~uA)xg)i+%hgT4u5R{t%~U*5Oj3D^Je%H>Bz@Zagd}47TI^KYM|l+gCwQaZ`cU@iRoJKsUj3>8O@}38n_(947QG~-'
    b'|#5OfVs~3$hqGHFHjJ560}Au0@Y91%j0Fy1<EGS;S7X&S4Z!bGoO|Huihq)@M@29PJhmXD`)N1rKuIi`!@DAz5&O6>@vcbD@U-'
    b'nsMlUOMcL>)SaRE|``=F7iYYG{0T^|Q5h~ETBou<Q9(IR2$Pw?+Y}lLExv;-'
    b'YrSFH>UF*A@S!SjO!79QiQ8IjVVK+v{bdg(fFrUw#v`m7fRZb#^Buk1?s#4yc+t76pX8JBS`)T5#Kinw(0zZ?(>5P^mvWJ)*@(4Px2KlC~<u=j'
    b'Trp452(MTijyX<YZ!#xn>p3%x#2__5z#iIPfbDU!^r(f9ZD}+&+ttU&ho$JcpJu5?Bn$s=OYr91^Ss*oYey?ve1ej^P1iGi-'
    b'qubiP=m##}<b8;Z5XV!vg_Epo(Uq-aCw;E#@<vv8Aw+-=H!>zUv-'
    b'3@Xr`3=|)=b?zeu5aY4zB;U42dQXB_Q>=GAhQp66egz<lbhn=%P=%Er!_f#!Gm)gKt4|l{ZE1*0hKuLV>e-'
    b'r%&G>+#}~jVVSxcRsYkMew0kXpXvP42=q8|*DHj7f+#2zhSv~zIyM<^r~Jv;HJ4|Y)km|ar2_|I<%Wo`Bz$R{LdkoQHt{F6J2=w&a_cQZz5nVs'
    b';I!q<SYiCNbISL!tYHPRX5#(HlTlc!d=!j(&qb|+C@+5WGOfp=NNqgx^u}Z^#OCz+K?fL5I)u`dV9n|nj2$?k6zu`nLgJ`lmpf)GDLODPf*%PN'
    b'K2}YTmP6W0Etb`SKeOf{6XjffI?672>^G=BW|7{am4ux%w5&DO!h%58D?_|I=)6^VbbhO^TJhj@gHFJIXA}l^iy*s$Uu%+=0F0?%StdD{Mzb1C'
    b'rEvy<U?d2(7t1-s0q2c_Jp{5S{djgi{s{K=-'
    b'+`BwiSlzoY&%h+tgto8pro(6!y`~lw1XlT5K8IS;=I7(#PtWvU6D&HW|iwEK2UnZ@f5~fj1*(VQktcpE3B%`nW^(;;7dvH5)}s1J152+^qn<@Z'
    b'E1ems;r;?Ot*ELe4!0M#177VWB*jV>{-'
    b'tkxn&CgY+93jwZ1AVkyNW0Wt0_o5pq#_AyZ+p7fRW!3qdh)xo+yKhCe@a+^o^Y(1Bs8CwavGy5n^N38ucR>!$HqI{aOocIb!YsEH_Mk{;0Gf=K'
    b'__L9?c~(a<QlkaFI`HM(+Sk2VqMEHCma@_0+H_M!`PK}k~DZ$dGpED^aa1hwsg$v%MQ>&yiaV-'
    b'u{>`N23aNo^n*jGIhsdr>n0Xv8|yJXLN|J5ia<3Ol>ZFxp7eY&-~}m*uq(jFLDsvV-^{l<Y;A|B9wn+!B@P8D<9-'
    b'oiy1jhnGse#OL^>vu%cI&bM9A^UaYNV%;#zNJVFriS@&GktIS@VIv(62@Aq`1qX2Wb@KQ<mxlC=7!FnTDv=onQg<C%SfB-'
    b'&cb+&wTtWAw@G<7)Aguo}rFp3#&m-phM(gh-'
    b'Ou~+gZW(0psE2o{yQ==I*D%3N&x8rz+Y$AusUW2BT_j#DVr>17Z}Cu(9jmlXvD8I$agbKCYodY}I3ZG-Xy@_W0R7$ZSG5f`$hMRy5AXpS9r>r2'
    b'`uHI_$8b)wfb%U`Z}xwdFm+3Hy^t9=G{vr!SQxv$yG6iAzgY95`ru2oj9oD;$?1!Z6X11nd5_nuf<QpY%Q)QPj2iLSr!Nhp6ed7X-'
    b'qBxCj>Z+DzxEju8Te7At~>{Cy9mLU1P>?Uz7@jKS?44|@KZ2&{4}fDH3b7WGz1s9PaJS|2;!YTD?#&+kQSlZAH$ZP<U}Txd200C<V?YRQV{h)j'
    b'Mg`#rz|1z)}jmDQ3N$;qr4q`de{)fDoj40TKTlRHmqe}Tnh<9`)7})2_@_6?8U_m>j`m<E`TLpqH<O#%_4{-'
    b'ty?0UP&3TvbG+VH+8t~uF)$tN=OYfHu)QCOOFP|4L>mVUXz0t&dzqJ2$6Gx-'
    b'w=g+34jTUi8w1VTjjlNn*ZgyXl^ct$@w56|A4!K!i+~Ru!FUH3D9IuX`61VP0kPw6oY{Wbs(xzqmWZG}-'
    b'Spcc7cwl8t&?5qXDh&Wzmw&!>sSPK;N!YvU>DS;cTV{sZ`eQV=92XmUjFX2)2k>>1p=6jB3Z`HNJJ}xi!DGWi_thjwtqsaJ&Qe#$Hwd{xvsWXF'
    b'l21L(hmha%1i|3xMH~rl?l#Yk2JSOU8Y2+!YuAfyf|EtrPBm5`cRFcvOJO^?bBH@B}&BSngCW(BT%qItIv8hwNaFl7!+LemXL5RC6tII{ybhK_'
    b'wDPsCRCYAz32lNbTZ7t6~Z^2M!gpfb=Uo-mf#EO#SQ;A`#hbO(7`}aDaSW`zbK+nV<1x7(I?aWP^|8V1K7}dUDIyOO?K#M1S@Zue-'
    b'|VC9(8x@>frv}nWM3z`dY=?6{KiX*EkBgzYeALYR(G!uA_QrKW4G6p$_UVLKpXr)CG4geoZwC*6{uOJ$FMZp&RvxYC<8KD+Lpl!TFJ~5ii|HmA'
    b'M{y7td&F+w~Bjy@v;#ITC;SdOCmzT2)na+%#Q_g!5s1!sttL^30YH$0yf`A6D{UhW+V$Rw8=R17@FVwG9F4<+5R^=~1<9A9f50w+kE1n(^G?9b'
    b'zG@Y4v+Gq+K=#<;0rJTv;c?ZT*P~PBGyeDc2sGuV<*^ZT!V>7jRHn4fnV{2l$E(^YO)Z4M!~XlPs73i3T@tC-'
    b'4xv0l|?m2L5Ns9fdGD|0uyh6m>}zvEEW67+k@y@nO#MNzq5BS!iRIp{l|UDb&DkjT4SyPrBT<mKP^$!NYO)>{*Fmodpt+Nqh?e?o=x2oDQOq!P'
    b'?mPWzP+xe7{v=oie0wuOcsR-'
    b'(q`_^>q&FkgC&^4Qo62;)Niu7gDuD8Imt&Zy4029@4Zot{LKwyMDEKBMdp%u)WD9a!anuXsw!!A!FGu9PzUZlaCA_pzGYu-'
    b'0*F#r+Q>3=J|r<&Vz%89lyV)OKgwRPSUZFqcTTX0%;NY%Q!JlLX+2?MKWk0#L@E_vES~FU!W>&MCb+l{fDrJ@8q$1oefc5USj0W$(9)a{uP*9b'
    b'Db33C1<}*qldCrj^BRIWELjdS=b#W_Yp)X{9lJiircNr<<6PNFHx`3fwS+oNPa@v6h;4>hxv29N7TQQC}Rh@<tg*68$5Ba5?4;(>EB3YNhh-'
    b'r$y)gISpDKGQt5C&2n9c=Fq1j{in~DlKb*ot6xSTyo1&#A69o~~Ter-<`nWMo*GYA!uo5ldmW-Fa`@Mm<M1Z{0tvW2dO@iyZ5S=pR%ZXdnkKe6'
    b'k{0)j7$4M_s*H;Y^pAClD;?!!OmMZT^yj++`yNkTbHtnMwF*5$NU>K#X#C-'
    b'gj(kk`KUwn(OyG^QYhd+i7Qh&cN&)P<D)y}UZqSvAB2F*s?raeMt$zF!J;FEc;ha8@CE4TBE0Y^2c=X1}0m`3|h+45X@nFRP}19J3NJ6-'
    b'h|hMrXQ>N>+0#>JE1>yu7Uzm%)~zGq>;F6vSazU7U{>k7T~%-LE;c(=7<J27`=!8jI#9kmnQU_6U(9|3-b(NZs&_{dFJLD9Xzp?`-'
    b'#+j;cTu1kirSM5g4X!m9K|8U>ZXqWTV^W%ZI^H9(_D^U9mFJ$K0;|1a^KhKsZ)V@cRMRD8M6I+lYK{3~~ODTb9n;=A3GNYNo7E(da5r)pn)+du'
    b'5dRgfjWw#deIl#$oe}P`bwsGG{>!L!KtuMMXKq6HR+chc=&Dfh*)&I!>aB8ZwqrZGX^<N?UOzx;Epl0gHh%X@{nzpp;5m9+kvK|*1IBD4zL7d@'
    b'?BaW&j6h8jDFE<iSh`0^r>C(o8yzKWMf0ING;ZAs3S+TGAd~yPG$;hPfDtKOdtRuk3ZJl|szBj!Oa@+D~OCH7F0KW<*V%=Se>+%nMv$W39S7Y4'
    b'=@xy>dt;MYaQ7hzrzgAu>j^`osSs(gKL-b;7jO%e-!GxR>FHYYzp0%q^7DVHd8gN{WCpd^Nc0UfTHcTIB{xp#vfbUlm@xu6uEn|B5&ZwMBJY}-'
    b'KmCT1~Q0@7-lxVv$7ifQzT6^UJVe|AQ!V##KCeacs$~)w@k9};qX(Yj@Mv<d72;oqNn@sJhrniVVTx-WD9Zm<9nZ>88<i9!#9o3mN2EqNnMR@B'
    b'@-E3>KJoy!pPcdx)-'
    b'3?oA{?oneIdY7M4qI=QX%EdsSU<)Rr?cJM0`7nbFV!(17q_xdaa@GmQtCyigpRY1;0b&5nHVqWb58Awlgksv+UKMi&`_|&2o=`<Xa!85O@TSoC'
    b'0AtZ*mLI<$9&FEO)q@@J?X9i*Fn1}TVo8hQ;lhu!J>bM6^b?xI6p@UF53<v*l;FjACHMSJzlDgY3@Ag&gi=`Bs}h66%IY3;gM1gWVB0AU?|v=8'
    b'UFahgSH{sr6Hzi2*=|cjJ$|5l<(DXw|RxYFi;qez-'
    b'nmdKY#?nx>`iJSJ@8oH++*jG%_~A8bWlCC9ST*_PzufIlCXa6TIU2V^+aVzVz#dDR~_rq<;%YIx0hTmDo(e>8_LWH$svKaxQV-Pb2fORalC`@H'
    b'AKOzg!2i2qA^w@F8rl>Ak_{F!ORg`==B^SSq>xe`FbG^K&mI{7Th9y5NzGf72}$3H_+)ZlgI)*Z@bCW?7S%@V?TB>otN(Ke!(>-'
    b'Uz=TVpXFxte-M&OaRn?^(4`AY(fVh)E#eK9|JiCkS@&Ia99)kz&o9>)t5MjeSlz@#8h&e9`|{a-'
    b'vRn!u%9Lq!{RVA0*S>IkIx079dLaEJg5;_1khpdVjd$FGZy+xUmVqqdaGhdHv3SWYNyNUoc&@<Yoft$k=+PfN%iW4TzA$4>BW`QvrfJ@KZk0IH'
    b'9Q54@D`*0YcZCm>NZxCtsV%hBeHp>$f@rVp!wZrzI5#DCNM)XP{`r{ZOe`ez*}vRz7HaWiTEVR?lgUBN^m3ZJPL0ViVM9Zbpkgw<+r(4Bsj5JN'
    b'*ZD<UsEQ>e9Gm80Q*PC92}PaD?1P9LpBL-'
    b'&`WgrfimT+V4bjjQ<&*6r|?teodH@1+X?FQ)}h5N1u$92KmgN*z3?xEd6dR>@&KQDHu?PA>XsZ{`IOZV?X-m?rUL?(Ye*_xK$-'
    b'3|hn)#QvoDD5nJTTVX9=3h+L3>WyowgH>nc#N*iztMV*oKEgJeGvuOJ4#-'
    b'2wuFk7*XI9^n2rXxhLgYLEI4ZfmnCHuZn{24NTuBJ9{$Bqnp_1CKDEEO^3s89z#gCedN5$)7%j&!c~}k?eX^A??^lAZruke|YT@()6valA?A>$'
    b'HWf26OkD_PXuM4)X((e5dgYG4Y#LL>5Z{?F!<3vKFeSsMcARUl;NQksaQYDEbB9F^FpJOYB0iDbm?Oiy-McI#5+o+`-'
    b'xiwi!`aW2siJK$<<W*9YzQJG2_spV+jFLS5x0%#P6o}5Ul5mu^X8=*@JC+BgxggK65^G5weM#|51@>FU6=#{^2vlP||Y}JFyT$i_b?}F#`w0GY'
    b'+opb3en9JrxA|R!49q<Uf$pDgoqkAe0SuZ(xZ$_fo&CGBd7_{Y`Q^5OirDLs6Lnd!2g@#m}iySz;Q@NS7A!mr^CM9V|uG6}Tx*_OG<@i4mOG0S'
    b'?8%>{;vN#&<*_AwiBW(K_#!jBQ|!$|b$88j+~}&x>=6GZcZ`J~9@)&P5WK#rxl!znj0Py7SOaji|%5H9OBSQDZ@mi@8fCe`=LuFB9f|w}rP!g%'
    b'hpp{Jbpg`(X)cwLJ2?ARC>gUSniJ?jQ?<-'
    b'*61FESn+$wj^^CRIlu2S*X%Yo{brB@*y3<B02O+FW$`wl1doz?vt8g+)PyjGB*McIM3*)d$*>LA`4eYrtbE-HZ#JDs|SjvhN2;~a9`dKxD#{?N'
    b'>IPDil#m#<9gaKBYj>$F8ruSa5*JbsJ@$t52BwHsWvT*mBna*$Y=(YHc8ageUpAAjq#c3o=+4pKy#_Ko#l4PR~cKU<p`~Nnw$x!l+F3>-'
    b'>`^d(c4eU(=_hkB4B4bQn-'
    b'}fO_vjpCk5JYeggD!wUk4he6*i_AcG&qUbdYMY{1*D2^{_X>JB<)bJDoqL4e+O#U)0G2vP&&<J54C+y$arO~ylq^j|edL<HSwN-'
    b'370B{8Wgq~Sch#hppFd;y44I3uU=BYyG*uO;ldop1*6$^{qubX9jV7=Uqk&h%Wa5Q3#WOlYU4;w=nnz$^$gpmiJIvhF`CaLNfv5`ZU%chHF8*b'
    b'6`je9g4mIB;#bYHMb3BAhrvE=}0`mPmUVe*d63oI<WMAX?3{hje4`6SLLH4OeV=-'
    b'Q5g2OUDN;lxRu_dX?%Z3E*)m0)6!@yhRh>$f767R=$L3N6rve;M(T|JiP88`7Fw1{zxDlZdk~^B+Z7;6x>BXO|a)ox%lXca>~>yk!BVymHHL(E'
    b'1-v$q-aqBiK-'
    b'f!{Pbjhs!79M_mo64_xM2+E38_CK4FGD%UIn0Az^!>MZ8^<OBw2Fc4ySZ${gVf35|KGjNzh7_={bq5ld*Ga3hr0cmCj3x<oJ+0Fw!1Dn#R8h|+'
    b'y*3{M0bW<j*%`{*(X)p#eL7v^^<ekwR-nN2ATk;uK`&XSD$uufQEe;l6st9B??E2<&6f!{igDz|Xn2qDK*V}STo42?O@8HJmzGjhvn0q@MVur$'
    b'YnH+^ZY+O$LCQhF&KK5!=<er6E`B8M>5!o99hrlOn3=>ymfxzfi+@a#&YiKYzXI|7c_rr8%yl(hHEKrMw$g>bPm#8uydLvg&fiKvMuuC#^rD**'
    b'^wk?iV<$odUW%kKO{pf*ypa^FWPCiF1kIB!1E6L+4>_9UQklM3?IfARVc6z=G@4Jk)E5sk?^3L_NxEWzA;noZH3#94Axi$M}n2*?M%wE}+2BaE'
    b'et*fXYX(RfZ}3=Z`u{ad_uBufoz0hE3`U~Uv+4o7n6p3mM2^Q`tTupKBqcrt$R3iz<pX+rp7!@U`y6%G&gSVsX99i#kw>6(K6T<MZ%QbyFDW0$'
    b'XlOJxJ5D0bvgu0l_8<rxkO2sZ0+cZ=tKMnqKLs#2)V{Yl9M(0BZY2R}5qgG|)V!2xNbB<W-'
    b'dar6eki50diZz^bKS0u?l%n?nk+R=k$<oWacif@N4yYP`48_3F~Rfr&$OpaBo)<H{8&(t5=zH4hOKO*`y)p9CPKqDH>OvrO>?%ItICqpj-'
    b'm@E_f(aG*?QJ8mW);eACV=dZm#wkzO6JAnpCqvIKn*X)+bmbqmNy@|%5|<h(9;BQVfxs5pK^;y!oN<r}5TEAj4F<(5zKUks&*YOjabob#uC7<Q'
    b'Y(H?U?1j(Fz!0>d(<(J%5wu8KHY1!8>A17u%FU+(WGy3;GzpjnTJrm<#yLDR@m;Blmgk2Gy;<{YdpQ0QYB6TH{y`NY7BUVK7Ox`Wvm1B(`&Mi-'
    b'8nuw!FPg$0Z-'
    b'j<}ST{Uy5zTiPEScWdKbKZIfZ?&YkB*`oqCE&T%sS?)&DKD@L$E4$xENTU;P(stN)k(fd*yK3avmGppQjq8#S<s&cPR|5;q@p=RS~fc>Ilv_8v'
    b'W4l70yA+Dxm3hO13%vN||UJDx~Ss>*RWpv~-+-'
    b'mZ9_DgXI4ocInnfe5;6%>cWZ@MTb%H1+&tQ7;ia5B~cb*VM6FhHI+}rOngwxOWsIzy9_(i8P1*p@cDIQV=8p-'
    b'#d1j4*s72<KdzF(B^Wg|6f$n!0!${+aJK0WJR&~w1iCp!P2u=i%$0h6#iT+llQ!0E|3NLM6E-'
    b'v&QgFp!X!B{oCqJ|&ONM8rb*9i5;b;jfP6@JsG75EGc2L<Ngy-fVEG*$TBNmK~5FpH9rKm!M=utP}s{UM9am3Qoej4JL{dNbUwFrtwT@$hdMo-'
    b'AJL`=I=XIb(YP$J~4o)B?i8J4Me;5viOY8nC6usd^?*n%!Vb+^~{I?@*1vapI(!UhMB^5HM|=?)lbF?a6yQip~^erb=n6SEl;w-'
    b'4V0p^+s7lgp39R4tRIDup<Br@C&Z_A$b5T~L>*dV-75-%AxlLNea!XL{5N%--'
    b'%=e?B%9#CCn@McjEt6@>Q#*jPj}yC@`2SO&?z<=H~0P6#!B9MJ>6+g=#$`uBi9>&ZG1UNYC8ogMrT#fB*nx9Q(JYz~DeT|K$#TNhkUp}kXR19H'
    b'4=D6am6#s~a(rrte9Ygp!xo1G*GU@HUpqWlt9?=`Yy*R?1S{PYLD-eT&$cOZ5?Ap9sI0HHSryfEK?2#``!w8--'
    b'*qqIV6i%+ceR$C45V6N#1tHK-d4ymlCG!!q7dN{4)ZidAzEoS9Y74nr09(Ie-'
    b'o6U$p(p9<C%wPdpHILL@C>=L?)f!rE)?az1nLIYN)UHkw%Wk8Y*riaNJly_mTV5GdE<LqNXSR#TRRTmQCJ>Wd8#)4wMgd74)!R}8cRLz36S^#%'
    b'bkgH-ed<I?Fw1q=wxq&FIQVsaLWguu?^b`1EHCy`piE2&xfxocHP}+@3zjac#3OP$DL_VzN9Hc7^pNkCvyhh&1rW50XGmrV_BZ5koO~`svSl{%'
    b'gvmC#`cp$leYtcii}$kkL7Sigzay}1RJ80l<xL}xCS)PbZmO_L!c!;$Z^b86*(Ch+{y{I9Z>8-'
    b'W=c|l7EM{;1^cCF_Gmf@5%G;T+Ls4{DPGvIfGaGb9%s)!E#uYxl+~=HL|An;yU=KS~Dlg6H!cj`-xm_-'
    b'b&@j6EuJiLygm+_7!`~3EWvu}v6gU(T@(&Axb&ZgeoX~(Ba5zbgvwxhk@nN`PMXkNIJuww+fzYUv<psqo7BUOn02qdgXU1%PrrS6z3Knt(({N7'
    b'im}(nN?8+Yl&)4^>p-'
    b'E&8=5%D~N$ulyU)E?qne`<(RQg%_C<iQsro7U5&2SoY_o%@m;e}bQlt*O9=YBn&|A)X}GobaQ|Mb&!oPi26r<K8(w$#=*i50721B?6HjE<mzx!'
    b'bh+Zin}MW&0np<U=PecE-1Uva_l`2G12@#EZOA79;K>N<<|sRwLnj?PRzhLCedyT_Y(GhB>R<{-S-'
    b'mE|m=MTni9_sUBBnx%s%Z3R${9l*L+&^9Z)o=jwOwja5o2XK+c<IcFJ=U-SeN0U$oBdG4=(Hn4om*~_|AuqXJY?C0D%zZd1v-'
    b'2;+a%pv@HZvdOO-'
    b'k5k#)t{yrD_%FMvL_Z+EM`pl)fbpn{y{Di(7P0&htxHJ1A6F<b`O+L;*kA$u3NU$$$IT|VXwzMP0RM^o+uv^44_?DWU@VE5=VwlWGhMrCPxYA='
    b'i^qDX@?aLy~mBvxaAycDc>bm7_&0~#DIVvWP#ue`2Cguw`ecqTW{n`vasp5fR{rLufY|fXeOe|?{=T0KYmL{48SLBGr~0u&3{X54R3~EmH}*X<'
    b'W?vX0%WNC0815y#-'
    b'VPvBsa2W$q!UL5MK_DN!DpV<n%DiSx4PM(b6?VSBz>y47qH2!~p1_n5rsWy)9*7f3d$;Sg_aIYgf9ox+vuWD>SQ|cb0}7nNmFx-bM4h;)H4JY;'
    b'FkwjY1grl1DNy$GIl$T`z=My%U-3Q4<=*9hoU5$1cg@1ud9HmIDIl1xB(OvK2A}@I$=A7%@Ed=nP@%W;^O5fE-'
    b'6~znCp<%`GdfG(O6ZYQl!KZq_l*AJG89KAv(B46L~AUQJ5sBl5AQ*Q0i5UHw5``YwJb#kTgPCXVJU?oiA_cSBN0`kPx$7(Lq>F;riAIN=V7cP{'
    b'%L|Kj)v$*n;f?9xUg`LIevI%PZxG6&d$<6tqX)C?C`WQZZ*ZB<j35845>wIQK~v;}joDG%Bm@0nRq2mopKvI9BxJdJ^A9Cf>V>LTmlYvcn+m~n'
    b'A>@Z<T4Mo}Sewc=yd8!wm3+D_F>68+0@M|wJfN0f@Df%0`Prg6!q$QVdYzUylXnE&7YK>rNL^UOza_dKkwp{yrN(Pdo1Jj!}Gc|a}DhmZW(ySD'
    b'^XO(1<{L6~r|84WYl@JoM(a<aBrM7t$ct6{uh`WGx2(AZTN;;OZ>EYAfCfAv28KvjNff!7tBkBYWG6G%Re)BM<pkDKbU=z~TpZc`xq`M9jBz-n'
    b'Z!BJ`OS)o}lQ^SCNIlmLWJbz)Gag8w)aO5<PSc7K|9WXukk?>wO}Ij#)**7~V!-wM(RF5xY_uvfueA*jQCKFGVY_MZu-'
    b'4;Vww2K5#<Msgyd0P?|~-'
    b')`{snFh(yZTZ&l*(L<xYrBgvmu3F4RFw==w8m%?+UJ;$<OapZ>Qn5pkTHRb^FKQYnRSVQJ(iqH!>0VDPf>&IpwnO{lcASBiBa~Tn`~fOoqjHG1'
    b'Z)|8H=#k+(;fQlc?-Tv8o;4atS$>i?x`A7N|>5EJ*n9KiCwfOV}{IXs8UI_!wa|@pZ@|{K$~XXHTO(L+W@GS-yMmD%B_eCU|I>vD-anmGiRLG+'
    b');?^>H|`ZQM87!wr)-'
    b'jAgMp=zekBBYY+zNZgKrxX~ajHXi_cQ2mw%TbRK{UFdoJQZjj@zx>g{1ZUCB6I4YdJ`N9q{BB}Llvo|ki5MQ@u9d2O4g%C3x%PJa|x<TkSg}JH'
    b'<pREq8a&?dNmMi}E5}Oco-V6G_bb6qE225O+9>Np0x-YWfTX{t;&$GZsaLa>;CgF?iJ8e?v;igsEO~p-'
    b'ZUkG2hL$~b%Nj6dsCh)0wrj_rsQ|Jp=9Nx_<TWi)JWQ^(KLc)x)$#*K?x*1pAaR8Pv6OPya%ER=IdTqn;`$S>JJ4LRbBGdt-'
    b'H@I6cDdQxaQ=x9l%vy=lsZc8Rks3X4Y4G?M$2<$+-{k!_-'
    b'kt~Yj?2=H$Y_Lx4r|rcl0lSIF>U!WysqF(>2Uj<0~sWgtZ6puECpfM$=Ub4Y5UmGu`=QINpO14b}cwQeSwtEZ2drVF(=hzX*rA)75jwujrT?IS'
    b'gkJ(#&K&~RyCbOH&oFV^}L_2g4?p*>!AsTp=%4bwDT>!xsz%v6*~_&gnK#LJ=#C@L5RQYNC<&odJiEVk<%h-'
    b'>+#N#22*7hy4u!vCvh%&zFLL&v}J~tvim(x;5boA{<_pI*_&gq@rkJHpI`BNVR_h!j~vj;9(p%68_0lyO@K!3pbc|f1^|}vIsX7NC!7YQ!!K0{'
    b';i0gB8y*ZET;|@ZYdXTr>0IXjsiGCL^dH=wYFj4^+TcHxy1(}u!eL`oR&W0$>{2OJB*fnU&a2mp;G!zH(Wkv-'
    b'E9dwt`CIn@!#Yb$l{L|x#z~YtzOf@T5SF27;{}M3R3}_0zQ96HE_<@w4qu=@Fu(>+2Ui^44;w@cs|dAO&gpMB`?i6FrkM93P)-'
    b'$&&#iz}Io0KVCGaz4%%<mgg+1GO4<A#!t;68W*2Sse$`$PVgUgo^v_o5I_kaqb$!IK(v#w)!p$AN{<~z<ym_pYgg3{^NP@n~P9-NEZL@fB^c3-'
    b'F;v`FP``|X80`a?Ebfo?40bhQ5cfLj-}-'
    b'g6pS775hi+Tkl*`dxmpNTSx9T7>;IGKqnial=exFZNhD!Dt`0jL_Ezg7>!k10XJpCzPtT+5Sg<Yr$_9DHe8Ejk;i{xwjky<*KA+V_-UO#4T%%>'
    b'<Rc^3z*eM&<Z>yu!AQVIguDF1yT=diLI`A%W(F^Az2QgD9#H|JdZ5$DKaVDchwsr1bvHOjapw&QE*Mrn#Wr^@b@(cu`yx@mr#C9Sw&)l+EXqfm'
    b'T&^+xd<sf)$9iKsnqt?z?&Eb7b(t!LrU{h+$+pupsQo|fP%w7^CuF4X^50!nYxw)>Syk6y8&W|T37iF^?Tc%l9kwc9%!9hoFz|Vj0n)wS_t4sr'
    b'nEj`E<AFe_pN!-YcC4}e0DwijakPWNhTHqd*4|QQkr>IjKq-'
    b'*1rl3R%_qsFI|YD8abZ=RLDSdOg>I}s6L&n<l^*9YFd8D*VV7D!Q;x}@O4LL&^s11W`v}$sTPOwA`rH-'
    b'|A@Cdx`7q;|O%%5WxOaG@yL^Lsk|bsG4&or>h`p?28(37!1@eNHLU86F-j3;kM-Cm$kmL^{Pf>qoa1~)eWR6V4GZX3)$1+j6Yf2e@HDLyRp=0&'
    b'{w8hJE!EA}oI+=0h;tOqgS@RUvy#j>`gyv^8FVJ2xj`*fP3YYR?gV~E!mZ=q`U-}Vhh-9d*pEC~DWti0D9bcWP+!ldUCsIq?ZXMz;8BG2-'
    b'516Q{Q$J?~C*AG9&U$>1*I+5=I7Ht8Z-sUSg^>wpdd&_{cIzgM(3FV>dFU@<!Pn}9)yfE|nr?Ub?$k^%eTN4B<loc<=D6+z@(-'
    b'IUn(VY#DQ3oTy!8XaM3$!o^rfZDP}8Gw9{dASD~5fn(wCBZhDEN8l2e_35YpRv&L*3#mWRk<ZllBL!tK0`0wnTp*>5<bn(4W-'
    b'M6E_P6zk4Y&l+iPy9?Oy7&6c;w{Tkp@9YIjWr>GaVRU1T+~JMze>U;S=^PNJ7^|ugHR0}8-'
    b'D|ge5kaJ>X0S8(#t?O4+1*bwnX~Y^Xp+BVZE`1gCrZ|v1ALjXfbaVGg_5*qqZ>U99gp5QF7HkUo>*M1+fLj<Ft?`YYZv@R9{Kyb?*Stu)zV1oa'
    b'&BE@KH1lbz{r`Akbu@h&!850ozyD?o8GTm(m^C~fywcu=5c%&X$Do<ct@}7a`f;RsS1dgEYJt&4accFsV%{HPtJYLziUD>C{W5T3wj}lX&1MJq'
    b'Vlg;>qz*6h^xk1>G*Ihx!-b9Z~zu^GW#o5hmV;;NCxNks?2Cxp0-V)GdyRXT52G`@E!6w4I=>s^&^X%i(RQy1im{)OBoEVPNbobY-'
    b'Rt?Up=J5I>Ik@*{8h7EyGRVOtn2qk&^4KSAFk0iNo_e2nZ@v)qirtxXphKVoK^Ozi^P|6K0@UG--zwFz*tcxQs{pcO*G?hXojM>ixO8X=P0{YZ'
    b'JwsOZC6P{@J`4q>S`FV_`u(Sck4!nTF|99@Id$7Q<27eIp=9ue^Mols^`sO8KwMN`W|qwZ&SQ1PZ14befEAY_`E$r^_4{kZ8LpHqMrc@0JfGH$'
    b'l891Dc=B4`-?}h3-FL4+PyyqmM!Nz&0{p`>ujG!|!UMd`m&<e<2E1Q?!|rn@-P<80aks>#s^LU^o#ku)s|P-'
    b'Y&G(R`>&E$SqZIul%SlyEsCSIdX*>k5_L!u~zg??yH3d%5q$SpKP9NY>-'
    b'@H#0!!+gUZu1M8Dn=+ucP6vyWXrG21}@#^2R?bhP^O|L2jW0nsvb{Ugn+`|o}(TaQeoHJrz23vz)B+eJe}!&FRbHg9OzY#=0Jez(TkfIJmV@Ah'
    b'W*4O~T^jqf9$@y`~}J>coYv3Njd!_Ss%2sVY#5`}GzWlvf5=t47^`)o9lT3>`zwj#7t&RPG%L3C_3K0#G_^6{pmv0mYcyhvqqBT1`?BvUQ~GgK'
    b'wH=ZExRraYLFV+wtKE?GX!<5t{@vdKJt&a$s&FmE<n=%uCr{Yb~^lpl5X4$Kh@fU7SvscT5v3rwE8Z^f&dolOT1gVv2wHSaN;(kMshd%ARwUi1'
    b'%UIFHNFW<HVSb`6f~Z{_vHiX)|6Qm-%rrk`_tLwhJ60f6dsbItngoS5(xlKTzZL9%tBO(Lxbo&x}4I@At$9n+H(p<4|)=*NEudXV0E-'
    b'hg4mWpL>4JJfVM3*n=tNrs&b*07%ghu*Xi;m?WaZ@{=G<w3nH8Aivk5o0Zv(ifPwXDK~j0zJFwfB1))GP1yGna-'
    b'3Det+PKts6N*<qN#jO@p3{xipgGQzkcRrMnG4BsiN86*k1Pse^K)Q$IPXu$L?KB#X8(vQ&72tF364(GeK9qSj-'
    b';Q%+q94PnlBr0gP;)vgiXiL_QMrSWI#5lP|J|M3B?uO1t28OWdO2WASgbW`6G$D4cQL^Zx!&ng<qor}y)4Dt*U@?~Go@3Fd${|o7bY7)GzEJZ3'
    b'XSK&{Q$Y@SPq7phz2Olbor654;@IZvFKa6{W!G{U%G@%-t^FbjRY~ewqhmILgU8|Df3XX0m*KHAV@!-=a6h{*NZd@sjft6pO>@g+V<%-'
    b'U%`W7O%>{n^MF<}`YNU^APzvaF6D8*da!fNLxz8m@VAJli@=QX4-4M;QO4ECC_F9tsb{Tadg1xDKhiT+K_G&Cp>?^%4~#Ix=4>%-'
    b'5QwLgU_79f7Lk(6fsa>zdf_ZGSQ44`)@40pmAZQZM6pVMnkDTJgRsKBR<l!Xj>x0}VU%@NUd?Y=t41Ce|`6R<h{>WeXVZgazfoqk|ZWo%l%sgB'
    b'v}oK@QmhLU6rFR9cD46uV$Gqfs;O+Bk&9XsMQVDIuGnEg0npY}UKb}Wn`;2o!((2jjt!i{=la#<-'
    b'hZBdkKRY5bOwExA2V6MKY2iai*5t`#C8lYz@jid<s+gl^jGl$_{@h!F}0}WY(vn&No0utfb#q{jXm{`M-'
    b'r<IS(jsC%GS}4Jp3YuF+k@XqJF!?t1h0|<{I0wjc?EHKaaaem`(W|5W^Sj%{%+R@~?Cgek!%7bW%S*SU<3RW2T-yH)%~T-'
    b'qv2XuNyu`;+=;QAvI*0C6sa<o}ji&<9XK$9Yj4rm>-`z9{LLk~GT2yC2Y1EL!Sf4SBK+MC82JA7x-JxJ=%^a=SDJ)-'
    b';ZNB<RO<lTB3Ar3T>AnLo_5l3QgCcR@{k%pZT$?JRq2|n>y;bY*=6rm5T7m5NL`A=XPCg(Is<YJq@Xd)!Nr>7bK=OgIF;fp8n}IkJhemyB%egN'
    b'%8lpR_>a~7{+kb}o=xg3ByYTo)9`}$4uvtkk*$7A?@~M1@L4X+HLF*%JZQ@^ZNhea7k0uiKu;UEGy4dLKP>#1UjSHY2VrGVGx7J#(&(A1kqMly'
    b'Agy`LY8?t)rl5GGqo9uv^!eleEQx+DQ#-'
    b'tK^Xs+_nUnnjY6ReH5biJKc>B01f{6TB7uH+%i66#aG0A$1P+ZFG0KTJ<isg94<^h#iC#|86t)YHTK@xjxkhiF<Q_BaNiN@CL<V5)St&;aUv<H'
    b'8Qxd@7Fhx0X-~N1VmW!zf*mCttm*ZJmV8#)*b(TS86i7Z7rIJ#!?-'
    b'w9MHGuL2aWp8bceZxh09J$B<L#v&|1<{uw^sXBcR*4fOTXiOFdI4j%|)coJdo3$d38#?V_6249vGFQ?My*Zwl#-'
    b'r1`I{niiu!2GEFe<c9j;F0sXgWtrf+FHP=8RUP+wfuBBE}si`R~g`sSPL|&L_SCIyFQ@>HxB0eEew=ccST+#XG4|pVKo%vw^n%F0QuP3>kcP3Q'
    b'!66<TyY&&>!UgIS5@T5d6k7Ohkk8)Ygm&LG@tGPUj>d*hZ~z7Hq37{^=u_Jz445vQFEt%oPfsvRn$AAX~p9MD74mIy<ooytGN!rvduv4Jrxnob'
    b'Pl*0uZ+j%C**H%S9wE4A2B6&FU@<P?mQUy(FR3^`W`($qQa@cVP#P#7KFV&c)Bb^d6Du$sEpnc4_7VHs$xt6HZnr@x<h<W>Y(-p{-'
    b'otehsvh09W0sd590W{Mw(p(Zaz%JHU&cnOjUrV7DK}_T1akja+j|2`nLqtcF)2@ckf?bp6nqZZZxZrofBm&!q;h<eRQXc<g9GY|YzNqInkp58M'
    b'87=a>m<$~ANPiN_hWM$6xr&C}icU@h}S@m8kUX2fHx!Ma7Yjr%#Cubl(Z1Bzj94JwN?vz->MVnB&VV)PskUfp|aD<u~rL%}Zr-'
    b')fqjMdp;O=CMsMK81X-S;St49Ki5x(BG(V&)R&In)SQrz{Swol(@`#h***sVs%5Y?n6!79N?YdVR&gjTX0Szn`l2DwZ8BoW;5CO=nh(m6T-'
    b'6pLs4D;EI}AWuV68Xk~F@eZ$7eZG)6p}OQ~VHc*j^sKOAu%G9Myz&3V6PpakO{aX!NkUv?XWXi-'
    b'T}QpOKP1E<^p2mb25Qv@{?G5)g#6m^ZVo%v*wW>9fUuo~PjymHQX6|wv%4EQhhq%5)CrNHZRm*#(K`LryQ;T!U+fgbGpXCXW!ywB{n^@0~!zyr'
    b'V}aT{=>$(yTRbwyjKDhI47VDb=~nhk;`z`(*xa`e@luOXMR{B{F{`p#TFJPwE(y{;s4t1UzaC3(``cW=lA@%|H;uJ6pIdBv%dTTsb&NKdvSMgD'
    b'v%UQl{&ZcbrlHQtdvF_fbl9}@JcKz^t@ivlV<2J`F@w1GRJP*6K`4$miNo}VW{b(|Y;M?a~FovtZPk7Oj-'
    b'P2QI&n~m|@MqjL<GPl*cu|zL@Z3;Wk)>^W{-{;&}kFST@&^q0A<F32nsS{UT*VpLTzDRO#Ea3>uH%>h8hXpd8n?fqg-'
    b'=f)ND$+(!s=5F<5gK;6AYA}NB7s|4huxwLz*#T@I}h)b5p4nvZ;wRlCSYc>>Mb^Jh^HdjM3I-'
    b'4iUvYGOU+OGhg7Z>o$`{($p9*Miu6OqQfi2F$g1n}pnvGY9zwmW4Isxx$S9;krG^H?L@=xrbN9NR!D%J9(a#d`tW?5HytvC7g}>8F*pwV!a5GJ'
    b'>Wr6492-mIgRKY{A3tI-PM<@|>-'
    b'zIQu+EmiTfOJyK>iI#;G?_rT?tnE%f@~2}%ZJgFa6MJ8Ck}0RTz^)5gg&QZ>_Rpq#(pVLKJF?}LMD@n&oj<ju5;>lQvq1%ifpA!hP<jy1y2S#n'
    b'a<HKlp>YB`RQAZujT_I4rmbm+9PP_4ws1Qy2`Is9JQ%Zj6Iui=A+$|95QMM9%M+tX(R=*a!b(+VJS$MJ*bAIp^DCpjFgXg-'
    b'J&ncOjgCBk_Aq06Vju_s}+rQ4Z9v8s(8&iCfez$cpVz?ab28%_!bg0eJMEo#_G<}OYzNG#Qck%&r;Hx)RL?|F);)A`pWWzD8X?uVRS2@rp!(pu'
    b'4X0;RiA3K#pj7Kf|G-rxKICN<)<)c)8i{1C}MEpt(N!Mhbsp`n?V*z-Mi2y7%OUn>9k?WSw?a03A-'
    b'0;v7Ck7rjf93D{U1eym4yWVQ3w6S6c}G;zy-'
    b'72p;vxspzsXH`dH_lHZtzQ!hXy6AVf98bA?zPq}d32=(QyM^y8D{l`R04$eO(SNTYCUmQ<3L6=H?C;FDK4L`PlCEukH;M7&>bzUw+y8H<S5OB0'
    b'g!Q!H<0CE@5qW+HGt+@1+$rC!v5wZrsRyVb%>It#DAAoRww-knep$bof8qnd_;FzTnx0(RNJSG<MRnEz`Ttca3Kxe6j!t?UXF<_CFZMd?1{iN;'
    b'q)4RQjGFx6^mcc<kG`%0_vgnMTX`dazy~t6olZ>Nem4zL@R(|i7IXFDSMea#63~QKuHuH+n>$9_=Fx2d+$m(3?OPxw#HE_E`bT^K*8^T6dqlLC'
    b'2ZdXh^Q%Ao?xS9tj_D<h!8?z7=7Tj6n4X=0}Pxvye!Y%mMcY(O?n4h2h$Hhn1872M%Y7j)+S)E&}&xQ{k6H^1;Nrr$wZPVdWylvVwr<ySdUiHV'
    b'cG~9qb)re~Eo{N4#<@@Lju`0PU3=(RZT#3FJjO`!^;)ArTr_o<R8yPS9!Lsapd@|@MT<Y?misUxad0u<6))97jj80KZ+qPu+&~iM}C62bIIsT-'
    b'chbg90k02)W{bCcde-'
    b'*_}{dhg)QX<m&cTs~97HFx<@)f9+kW>LMdW!lW^{Tjrwq6jDy4tBKx*q;BWY+M+=&xylRv9*$D9<E^1NAJ?gC(%`$5y6`)`~Z_Z1&}PpmWUFmy'
    b'^zj)_@N*WevilhK7uS7j8Bic24A{X%^BJJRl`qc?<ZXL{uZ!l-'
    b'|hbvi(@o69ZOH9wp~VdJy0?Q1l^d{l9FzvmAG2P~Ip)l7OU0=7au>%&g~WSuM}M(To;f1{XoQ9!0nTMSdx#$tX4tcXZ2PUws2h^XkF}7>~mO_|'
    b'z(i(n@RpPRy`-XnLYA`}#a3H@_XOI<8;0T-T}Vf>)#C-FSQ>jlrU|*7ol@l**8Wd)e>CGugbD(&AAoc1jaob!Hwia>JV%d|Y8NPJ&B2nSMj5-'
    b'F`w<2NS)f-'
    b'F5C+Oqv+BAiMHFcz*@uQ(GK>660&xX(9=MT_WX<9$0H#(O}a_`geuRABX^uJ8pu0T#B6(b!Xe$gk!a>K73gm6I#PbiZwe%QRi0IAg9Q1x(Ix_z'
    b'OOwJFiRGMigy;ppy(Efi{NKz)i<Rn*obtP?TeOXcjw-%<Qe>p)sVl?jaW@y@rVW&<Q(%$@5AxX*tU><zF-'
    b'{P%lEuT;TC~r@#zASR@6jFOu(5^btQslx|4OJa>bTT<O$BIPl8Vuz;*KUcn&1zR&;xO2&WkAD+wDMPQ4-'
    b'w5qYPnU=ScsgxLut>%HxPMa>9yTQVVi^m=L9j7mjzaqgVVYuw*EJA8TF0wCi30TW4dWv=p&^#IZ+8NPW6I65kkfKl;U3@ycZBjp2pWgT;z?@d#'
    b'G6Jq;u?80C0?b|uuXEr$*(0;-^!HDidvMCsvx%|uhYd{LWXK64mHb0sL?nxnwnfn8P(C7wbHzrCWe(ze-lZ;HLsfh)OOZAbcN=)}Ns-bTW$_Nk'
    b'$jr&3e@6>2E%(<(Aht=eA{{eAooc*N__|>xvr4a+48=Dk3P+otuIb8mfwMuifG;Zv1;(ebj6d1%&v|Y?)NU3bMnoh5-#eI4r)0*v)P?so#<R)-'
    b'zb|i=j?D#(;D=lr>=AY3~@*sVAdt>-Q095i3#&si8|FEU~H*4}m-'
    b'>>&n^5Ab=yLQLA7x}Gb&>^f`EH0^?cPKhW_ri^Yjn%2g)wDOcjblvwx7qo+3PfIv74K@<84BF!^{pe*Gs9?U#9Q13(3>*K{!*=lTM4rI;IaSU4'
    b'D(%T7wat!y1QFj01v54ado9bc@Wmjo&NQd8(qoQ>F%@a$4}AI#YXnc%C=Y{0C(q_-!0<3zVP=T8|6l$I$QEkWBR;aRD){uC-slJ?Mmu}TI7L};'
    b'xy}%r#MoW<H9C-'
    b'@)Wap&GKV|S39v~310gb2!o=Dl{OL~cyx=WYHVdUAyYJJ+_qw)@H@2m^ob{uL(i|?7UFMLrE+Q%Ja%q(UVY4%vSeon!3tq|b97OQv;Av^CM*#L'
    b'+~H8Yj~&-(#hj;4M+s%Yo`v!_!W9YxsQd4ynD8YfcL$fvH#T6R^doo-'
    b'%JOhMS8Zcd+YRbfS@+54;P6HVk(ISMjb(kO0W&=asso}l92Q+Z?2&q|;zi{>tRGJ=K5jBP?+HnL^7VFNKb+mYuz)uSoLT#ng&GTulB{7)YSYV$'
    b'cFGKaC6|7{*QOK6pJ((lJlmfTDV%I>6Vl9tck<pB#yZna2OIwuw=0#(w0I@u<T{M;&o(eM=aXL@xM~U+ab^CiVN$|b1G*EWE>^7^o+#yzYoD4Q'
    b')X(2o#7xKar$bLQ0{#r9b3s%W-%vufvm$fa^eD0slA^W6PJ34o(3aDk@>Aq_>||HSnl9B#-Z8EC`2X*M4h-'
    b'Gck`lh#^l+c!K)yEGm^q^>&ttCz%MytEfN)P745Rjm4+2CX9w7{59Z9IBGaXgG+E5+38%**_=oZ*M2Z3_ucH3^vyl{zexFD3GKY=PJG^~aSRXH'
    b'vAw>{<~tLC#@nV&5?_NZ`fI03qyJyUzBhEK@&ct9}EOZ)gRL?iHyIb|KN=jIFVGe=oSwO~u#FR`22<OSw3VLGh|Ap_B>dDul`RQ!_ZLOZGGl(&'
    b'guQdweDPJS9<19a}xA(3EprudkcAls>z1$#I8FJ?($kD0gJSBe$2ltJG-'
    b'Q>f{j{~Ls|!;evc^)=r;aSLh6O?{Ey`ws5o6Y9k3Fw|6yCN1id%{$9$t|q+5)BTl`1SXtqr+Sv}7B>1Z!RLhjS%S#Aw|&T7Gb@d*N@}FwmJGvy'
    b'>#M+Fv?}@EK-4Y2l-A<WM>&-cshtv#^pXYoV;d0kv@G=G5)VMfT>S#@$nAg%rU+Q;x>+|8Yh7SoL~a7-AP-'
    b'O}+|Qtd<G)x^edZxG{=8@PU~2TI18E#z@~&uACRREOL_#hMxxSG!4(%2IR=mr-'
    b'v?v9{G+y6=bOWvVS7#N`>F0*i1|G2BYTKvyVJ+#!+|Q=`sx4CM7x6ujjsEAQc$PskIt4DmtI|uaeAex~x5Yyj+(8sB#94E>fYXtgG4iL*A4%If'
    b'iQ#@X3Yv9D^=t6RVG?OPeC*H0>0Wv$+?4zuAO>ArFwQtkSedHUxpjg?_2GFWq&QGh68<vLQ$aR?KBm%$;MvU7n)R4Tc<Gon*eIIU9Rv1PZgMqq'
    b'GPsbPwk>h5dCFL}3sJR=rpi2hl8^IOJ-'
    b'|Y^w>$}xNZR=F5_TJRji3kuR7n>qFamftJmk^os#bWmZw7S<4Q2V;2l?^s4=L0#xGdl%@h}9WhNdJ&>9mjm5g#U!Ubgz*cSA{A_1Nn`XVpa)%l'
    b'|IXm5`L(8U0aD7(3Xp1n8-'
    b'@9_h)P%Wo2tYLxsC;~``4tAMv_Mx4AF=9VK|%n3dS_&<fM`^oFQOL}+14S$)*qv(S1fL#R#t0APA%(Ojj8{XHUP}d90`1uxGWuafl#myd>i`Oa'
    b')KobQx<F73}!`F33A8~xs128~GL&1d?$j7QfLXiRg2y(m{RYnAjbDJ;Z`50(M)hAvHHquJd9#J5OMY8%PO41_h9d3CV5q0}`RQK2rb=6rSE@79'
    b'x8<}j5|0L!scf(0ab0SJvd|J*i&1plxKyuv`Fl-TGUq<LOgSVEDysYt}vFZ?W^U|RLxKAnv>7?8Ny4Xk#L!E6+44ZnkUuTrhw#6h8j8eM_)%q{'
    b'zYiO-k>m4LhRn;Z8Fae;%k&#LRZ_ifk+tpEmYMkIcPimbX9_PCo&St8GFaGZ*R1h13hhsF>&Y^)OTq}=TNb-'
    b'2Bx8aeKI{)3<bdEa$oPDv@Yw1nprrQ3sbsD2hIg?V_cFt#SBgH$NB6I#a<O=Uv6zOKZ>715v;KdLhh>s=|c#%-'
    b'NLlEa|d0(;z*40U|%6mGVbis_KTQM+J{h#bd^Z`BZPwz5qyoZM5#rtV|oLTFjbV^vcs^DX)fCC3ifVD$sLHx#N!kbV_l=v|t{gO7^0RfP$To9#'
    b'|>EByqudL${s;V(T1yqA9RLoz2qj0hbg=gyaY$!UO9$b*yreXyD)ks#;qk`wE$qGwYaL=Z3i;=4H%TzlUF_M3oq_yb>WtAAK2@qA=Q~i@I`0(a'
    b'g!42!{7fBolyLuj$9k~S5v~LaD2c6xP_#Pd+RWTqi9ka+oaMzM%3?MQUoTAPK*b&&m{7oH42ft#p``EQZLVbXn0o96S;HAJAF9MyqV;2KavcF4'
    b'Z^eTvS)~%xVCZ{$p(^jO=T44OvWHywy%MtE9OM3tNqAg?JYRJrlAF9^wZz6KP^Z_nvPS7hl;7wCJW|C}DD05VR_)K+W;yv7L<19|$p5Jmllln3'
    b'1WB!ARZya%)&{T8I5vS3AB3lS3=<n-z*Sfx=`I~sN0(}woC>D<{pr>KbCkCJ(X1{}Qbp(tQA#6X=Ih~2%@{C%c7sIy9M88)Hboit__-'
    b'2~V|M)IvT?NY#Oz7Yq{?nH*jmIyE-'
    b'<{aCACs1Sn&w(AD!GH?Q79UzjSq^7_^M%s>JjU9hNVZ8wWn9ewP>DlSjL&lk^NKxqo|c2$)&|bUz8SP3U)1fnE~M&nheDXy_1>kFWO?3#Xn;;?'
    b'xPE>P>{;i)t*8pd?zhe%{V*kNYv+-'
    b'LpX1+7xxm8OCNMFcX0USI*_@H1Vy;q(@!%ca&9HI+bw*D^3v30M}t^y%U0gaY%Jd`d^t3apQ^PUQ}Ex@{$ps}!W6p)aY(7Yw-'
    b's&%)ym$^=>2q$Brgvp1C)5WK18TC(S>IgIEIfNzQajYa_O=mr!<HGG_&cH9;awzkDF?JAx=r#DGamHYp@;|L>PBvw*20o_~!lUQ!oE|XDRda*_'
    b'l2%pmCQ}s6D^ODit|IpJ<_rP*m%0=KkIqb(npcJ#c?(fhVDn?aU%}$d{k`j-1u=(k=Ld?N3-'
    b'5?VcFhe=G*FA;k5PL~)_bb#hu$Sw@R2>Gf92>2s3Z*S`PPGxKR)e)Lk?>kRo0NQA6!kAmU}N$q8|TZC7ike?cD;Sb_LWv7JCA?grQF;)_DbVDI'
    b'~=`wF6yB~rG{qjLH%IAY&a$8DTv>odPFCPjG1(Onnn5~>ZQq<tp678q?Ecno_;h-'
    b'nbraKLZY7cRSpc3|nk$$=h`gwe_<cN{23;OUQ6a2!_phu&+Ge<OjF4VxK7-'
    b'UmZ+QYk1{?Z)$A3f<h*>b?N9z${3_AHytAFe%gNYXfb)Bpu`+^!TexT<2cB=;DofrA*PhxM8Dx$-WTa3&goe!5LK<p$`L-'
    b'aR}2@L3`1Y5>@$Oq2w%b>i9n=?{E4pZd=@-'
    b'=In8hV*Hq4)GV@y7`PnzFkU1gqUm7Bu0^TN1WA!bW(;b#On<}){W0XZBO$?cG_HmhGr8Kyh+q`{0XsrA#ew${I#El!6vqTGNsM;?U~WiRztqvc'
    b'O;LX1rU%!R}=-BZHvwd=S=<lb^xf4m<5{|=QMwOxX2-H%P4AVk4V<742dy7P}K-{54yl^dq^ALXv-bFVzQDRlq)u3#;%mL)4j??M@K*E=n98}k'
    b'l3k=UG}}I1Z^$j!zO)_TO6B+ZYdnE<I~&Ay5<L4kw~1o7OWZ3aZ&pzaDmxzCJ8u*w~F4|IOj;{v#CGa<eiFEV-'
    b'n7mN^;27oTrS>SXDtYSl*eu1t8Y~_^Nie0DYm@3dRN5dseja{BCs`JhP_m5xfTC)4MibGyvHVg6wDW5I<7Zv-KrrfH1NZBSEi|M7FT{((y{uH*'
    b'8U@7ie8$am=`@8;aWztxjRijO;rIAR0gq66(nq{TiA0>M}EEP}B5Qmd&Lt-'
    b'~zTC!@wKus9Z7rB5opq>Q%zY)2EJc9CCfJiNBOYaxXx8v>)%2*N^@K!F(BTU?9P6n8Q-mg%q3*Ek+UZ8x`QFFG5(2If#pB3Lo-'
    b'l<$lqIf<h~f?0>Teh>dTuc{>d0s%uQV@%Dvh*x~ae)Env6pWb8#V6@-'
    b'Am$Snzc&RWRG^sj1K)UI59DhhMoV`3S^?mPaUq!!OyK8ssoWrfnj>Kcr4Gy|zci}dDV<lvV>{Y|F#bq5&X~JCe1eUM^`qi5-'
    b'k}L<;Ky@ThZWU!Ew(kMqedGQ;`6&Q!SA~8aoG{GnJ|LSeLwAprAVo;U{;@O;p+HnNLZ8jsh)A8z9=47R+MSa*yBoq=W7&H1dlA(@-'
    b'3E3&;m3<1*jy8O5UCn-dGch+4g(vK2?=tz>xRpQv_{j1XkEDFND!u?5ebli4vEUzJ?>L*^;M_jRzYShr>0F|clN2XM%R20!5eit1=7sXH<!ftn'
    b'=3TtfFos8zkqQ$lg?~+PaOTFr`ub428K;=d+Y9Le4e?ar((Qr8>)g-'
    b'qWHNy*i7OLh?+*SQOzCtZPx3^!vZBoI`f!?I?UTL`RBjB9@}p@4BE=4!Su!Gq3Z=|rk#D7PGYsdj;)qAdWly!-'
    b'QQTvrar1mDyM;!P*eBF%9zhimdt*tnWZxx&bll|>Ie5icgQ}t$ef3c@!_|P;4TYUlMy6KaUCtvF~4|c4Lcu#tH19@50unl<Ah&A@~mqU{V^aZL'
    b'YE-EX69;%=Y_I^xECO@5Y2<;M5J3KcDQ;@JHiGH<xH%IGg_})rC=ll=&zkga=#iG>0PmdILAk?mD}F8C~02dhrh#%;X}wpms1}5FOK0u?s~{U5'
    b'rtpSaFUX3hhTofae`Z^N(jEXMQ$+Fjpc5w&O@&nU=!4RyemWuw!<wd$3m)jay6Sz)|OB&h9*e&2V~U%WYLM{HveVK;;Tavq%gg8wgk(VWD{|D!'
    b'sOTtsV@qe>D?B|Ah|iJ9IqK0sXWP~O}}UlmxmZnu33T(l?enB{uC4iuf8vEUqfMf;+xwv7W3TicW(OJS3vx;r@4Od3%J@|_nFFy84pNVbrU%+w'
    b'e$QB<hX80Y(50|sxd#3$sEo!6Ska(1o_Ea<>4$yCYq(}Jz(_wlsKV7@1&Dq+vfSL<*{;wZ_eFEy1+G>I(mds9I%-v+v@EynKYbVf9T3D-'
    b'@_e})#4)o>MR=-0c&|wXPSdwj}Cb-wFQhmU)ZEl&c{8nsxJiX5^13Cl`D95sj<RB7vY)kexOflCmb^qNfavHu1+KT0Jh+9mV6(E9Xk65?TNxP?'
    b'{-'
    b'=>;J34Q&>Z=h9YeL`szaU1JH^+3ETH{ZI%EXIq@#RTi(Q*zK>8OC==Fz*HHx2_ZS@fb2Dg``F_flj1725!7powLm^+0{Gw5^FwA8Ihi9G5bYf}'
    b'o0H^SLC@1Rj-Wqo@leD*mQ<uVw!MOuLq7GE8p#BTId!^^X+4ICJ+K=d-9TxQFd-=$-'
    b'3N3$Y{*BPBjX0yb+s?Yu@J<ngDRngbb!S7V6e9hdJ(^JZV2lT;ngQ3Wp#U;*jOsF;#1QUA;4~w0bZvHz`s4G}Up8_fvIF@cl%gUT^ad<VI!R8q'
    b'^U|nR$59^Z(6bRE6m=i%`n#<`s##a#*wTEc7XljG&n9Q>-'
    b'5~03Q>*mkD<uDn@$9&e?F9BoD@>ljfxlK7k;98=w|Ck%P2ywM)s?~q~v3YC5FMJDe*Zc8V0<|;EDXff(4j@PG>3P}r#?^H(cU6S!3x5?to0eSM'
    b'{}V@ypwjo*y_8Ny2;~l<d6mz9;w$x-4+gb<tcrW#+%vV=(qGdvW3|`{Mh8=0<@NRG)imCUx(c=iB<*ksfA-'
    b'5{AJaJl?^DTm)|RRXMUc%jt_Ns7?dcNlCxT;LzykkVjj68#>Zn)mTYQdOyI$@^x2g0zo{SB3@ewj#5E>m2nlc9B`#Ni#l)-'
    b'jjb`Et(UZ>+C(|_BeLt5VUz_D^#48u7aXrpJv_<9P4@2^97xN+UfhY|rG==%H*ZRQ3FJYboCxtB-'
    b'Q8tVMko`BV`0C@NunQLA~QP)Lav}DB(waxFfrZI}9t#sN;2{`Kfy=@lT(h9kDUKQK$>xwF8l<$-CswBvYk1gE9A@R-'
    b'S7wC_zIVRtdsaivlg1uVj%|)U+?1fl^E&w=U-+-'
    b'?Zaa!&PN1^;CfR3H>W9Y2XiCvj{^h=RQNk|@Ru_c#ia2&HA(Rp17UW>LrFI&2XrCH7psUQ{9x5PUrM^GqAaawHhL_01mo0;KAara=(QM2J&Sl_'
    b'YWV~t8C@FY8dg^_Cchp;2-'
    b'YW5^UyeVtVQ8=H@uQ=<LN=_b)Wwv^Nb^Otb#o+X)g`w}vA<WWgS!z2u8_Ot%N<50JRw~F>o`Nvapgqj?duf?=z;(N%g<nThyt8Ho&V`Z?nMT+I'
    b'#5>Jb6ZwVpi|%wUk6$`9Xo`rVRssume5bFH69-L~tHz0Ckfpn;@ftLL2f}<t0g?cOy?zm-'
    b'27enzoYgM|f7~w7tn`^Nbw}73e_<7(7qnom<9jTijf@`iD!?O&F0aBLY-EGzY?><OQK2BiOeZnRyinpx+I<I^BHW%fGM{#!i8M#PV$?sAUk){Y'
    b'GSZPV?5SGy(@XE7+kr#3#&p>QlEk+K75hbdRJF=?TdxyiYzC1i7{C9)-'
    b'Z!scFmYuHxJwjprHPRQfitI`w4pVVRV;G+R2=*jKJd%v#HvOTPKl1W=yH6I#?v%GlZWCglXxgQ<aXuZ&1{}AN!ZW@7oIUeTEl<bHWcVucM1YKk'
    b'(3xY(;pBH-g5|r3c+t`oY0i~1qU72l`=TUBZb6a-eajc2YGH@src-3_!j%t)=o-'
    b')6kDihNXf&<ezBqq08;%S*y`2R!G9!`aZ0J%u|WKeW|n2C@Wg<aw2kW>^XcaEN(5Jm1tBq<HK%j2l>&aF{6*UaCuLiuZ_MHqXf3vO!aR-'
    b'%=kK>NB~uY)J|;R32^Fz~)?%TT?epit;7tlw8=Wd!SKP~%m|;JIm8$+KdIGPzZC3RWji=Ee97`b(9_hTIQf;4RR2-)Zm<i%}r%qK{-'
    b'4ch=(FJjVY$4!ri+l4uW3o}XO@uEU`%aI_b^^@k0a+*dSBA@{aT5%&e7n+t*0zHW5+o93wouvEIb3*Imkl`_xuf`7md%=Y#FW~Mh@bp#Hw2+39'
    b'{dxc`bOFpYJu`s@xcW`bwsD3*r9JDmNK1+!mgbGq^N(i8=yvFzv)lCbR_aSuXfW!<KNUQ<F-z<jT7vq-'
    b'0F1nQ7DB(1v*4!8TXcxj<e$np6_ZIDj2yhOmw996fQ`oc>~@-Mac}Y5eoepGgBZfpnUnTQx*ohOQwvHIdM@(D-'
    b'onBtCP3t^{5N`*fM5nUNm>&Q9n!en1roc$bZ#TKao!NBTrJ4y$SBje2g1-Q@ZpASKqpn%?)#b5sV8j2)?5ULvm&>jsZrlytfRm-'
    b'I<_R@#FlxT$=LNye%_(cI{YdA<3Q_mR5eT=KD2K*$Dn#g4tK1m_$>*_6+aezUG1n$Bew02un_jwe_Bb<7d+?G2nYfJcnDE{7^~(<Lp_!@EZY#|'
    b'FhSQh@NwLcT5+9FjDb@s+|n^N8BjMb7lDO)8`s!is7ZQJ?0ejif6Xn-'
    b't_Pl$5GG>@@7bd8R9~#jW>KM`*+*h26u7%{OxL`aC&CUDd$l}=3jpKo$m)TPp?x#5Z>z|+83Zc^<Cw&eOu^W(pLf*D45gmV#?2Lb-VEo5J=#_A'
    b'8*{u_G-h*R%SdM%r$2vHJNEv$VLs$J8Ki8IvaOyKvc=NrC7Ya2?bDQ^Sk)CwjC-'
    b't9zAzp$%Nm`QI5mOYR|HBc%G5FqyY*1^j<U2aue^K1p=E<FYf;pPbhUbD3J)pK6KPUBU`1Qzoo^?v+G9x(-0v}IB@383G>KA@-'
    b'2Oe##UY4phG?@9>Mh9o<Xd@F}IqbnUxkB*XcK*_j%SQpTcdV@kYfl$X84+!=>?>1-M+|y@--'
    b'<xW;Y#9n%B3(Xzh~iE|WCt5j>^iFCm$K}~wFUBDFQoP5TD2g!78$yKDBTKybAv54|L+9Ruj(#`MbuUPh2Rp1xfdS28Igv=W_Ss|TLi0Y-'
    b';WBmIdM`IrMPW)&C=K{Eo)DD7e0uJkmP+?1#G8wjXG%yx*jJvxmg_1V{9yWfji#44agTTW2ewdGr(4Qj*dx4^lcHSNDi4fnq_%+*AtUxwyN2AT'
    b'!gbIogqd@{RU&knx!(H_4>8a2HqAixfcxgpuYlz{79`|E^r?W9Ps*~xW$t3^XGHspR|1HOGssE)as9=t01!>uvk`?+zyOGD)z-'
    b'%P(7RvTP*#A@A+l6p|Zp%jM53$uuUXVjQCESHMdBECm$|$Vt=?8+65`7)7(29)E9bQ3UQS~7Yd30~K#+=PvxyyIytpulPTybcFQte;v^&ccj-'
    b'b4+p(Hvkp9Lg=rJT8P$S&3x<U}9P<4ijC9bfu=&#8C3ghWnF%{xYIYyWgTIJk1W+*CtXAG6*D6V;HDDu(2^EDvT*mLY*^@hT)8*G3#;Dn|NM}S'
    b'xg!6_Bie)y7Rg#!(92q?!{+GAXZd$Im8?_x_y6AinkaIxs<sp?XB8nU!Rhv?vP^i_>v%j<#;`r_GQwAjD%{ON!I&N^3HR1>H{uLrcJ+}<N}Ijh'
    b'=?~bCD>+AVJ|c;f4dJUWDK8-8H!!Bw)@M(>~Ju)@A~Uj0cEK>QJ3<AA;noB4h!bRqIz|pArxn`?-'
    b'ANy*9=6Di3?ZQ6hKc6Y*3}Tremab3c&1zsd)yj?EqnfBay(?us`-H-'
    b'bGF5;JcXlMJwKehKJ`BMkLd{d0%UmkaQY6t@F8#_+O@oIHULHXaxgM$Ll1cF^=3FDJyOyFLqH+2Z>TLv4qJI*}%4VPmTLSZER>3JKM{x@l_-'
    b'?7itIqZ;kXs_~jTy8Ts#UNZu%Uk)!dxiBx`Ff%$|$x16-^OH@3!mIxKuJ<->D1*R%uBJT2>()MT=qgK@idP7Lf<7-'
    b'_C7@_wRa(JE$K%jPdJKD9!d^|lcnx&)}j>|%GRi8_t!7(<;dxJW-Xa_vy)IkX_TH4Ew*hi{w!=Zx=?eOU6k~?|S&d*MUSc9KxBo<+TpLUe94FX'
    b'yy2x-o7bdDy%d?J@hIRq>!8uTARl|gnuA9V;_+2TEz2+ZVyFG!H;^4wdRv(nWp-xixaB{U1CuT5>m^D8A2%fpY@?F;zjz8bi!Xe*D^JIXprBN!'
    b'rAMYmQE0+jF40Vdz>7jBu|f2a7<@$+8No$_Sq+-jtCGy-'
    b'@ab6maaX#`6`^}F9|+SnC%?qCG?Zpp}zh3V_d=dHRHw+sSEEO;CoTdErP9M&Sh)08#ruxP}~5n(TW(tv6tfnF4}cXC46&<*I2Srm22#W{)Kdq`'
    b'W&f9cGfM%zfcCVZNoNhgyfznH)E<@n$0Hcm&FdJG+G%}r>M^>HYMPw42|R)l^Vd3*DP-{ea_jOkUXYG(KG$tvdG1>saBHmCtHi;K;%H-'
    b'NjI%FtEncsvONfQ6%oqHFs#nUQI|S+#>T<oe8U|G}Kyj9we<QL)6$8GNkqdgf?sPX-NTvAx61dmZ!zgaJlglz)J$Roh}?Q3F@;!I1c{O4#%Q_V'
    b'#x_4$Z8Cv{s$I0M~k9f0l97SeVHF6T?=72XLX2o(9sDoRL5Cxj@NFo5Ps6^TkLu>aL>gk&$Hqku|1anrQ~XOGD4}V2vB<Je%k%!rPBb^I196>#'
    b'O|A7B8Mbw9z$6et4isS~--1Yxk{Nm>a*&I4L^5rz#k>g<-'
    b'PXBo8GH#XGO7|MOxkv$#E)AV(*xbjWNHG4lemrkg3EmD8nT0Fo}Pyj_Lid6^SJYU44whE<_YneFEw7tYLDcg5yskX{x6n^n4dDWa^!pG<Y^y@0'
    b'x*CbE1PZ)<%!KUN(l<a_>BgROY;oB;Rk!mEFG<ozKST0qd(B{zh+qf%iArrd;xeL{3hWmLC|BCNJ>Q*2DLV9^!wwLO|T__H5vo*?V~{p6A1_Uk'
    b'p&#V($g8xgrahzo0%n7DDG&*3|Id*?&s_xBfn%xNsyiDhgI+A}CtIu6;B;cLMR+rP<j{?VsvgsFo!g#gFc=CyOv^=wJo$GDcJ0qwBEvgZWa#-'
    b'!=Z?x=BhP!TixJDYdry@$Sg<LT$CHj4L7k<Vt2NZ%N)Y+SazKj4cW*E92WyO922Q_-yIBeE$-'
    b'jz%!3N`bp3>LvIx9R7~Q*+aB<Ck9laAv>7Q9gu;TwxaZOaTVqyz3<bR!SS#7XWhxeV;QIAikHT4<*T(>sYtHn?SdC#p@j~<;v=}6ZQy~XhCcHc'
    b'X}|{lZn^A6cXdX+{wk1m7^uo~`i@ZS%FX~{FDuK{TSo3gXg(=``L`?!Xi6CXYnUfCORdr~0GvA(c%gzGMo_V_b!M(dd2u?hdluWQVehAzMkYpX'
    b'9WVAqud$OlH62AJ7&OmG2@xHEY<bI~pd~@N1}UoJW8A%Jn-BOa;n3bK1DxfX<5(NUX9&h+>B+_u@BBx3dryP$Gms+gCy5TNljuA=8SKst7{}sZ'
    b'wofZYRWA)se+TI0#*yDSuYfkrzc=x$shQDFm%dD5#Uv%i{o#`whYR0+y=P%J#8jPaJHjQn_%L5u&ULGI;bO=I1@$MU^=>dIy^L)x0gk7*z)!hc'
    b'QgY@l-z%Ho=cvSb%LvZq0byM26Jy^{bAVdj0=r2)rdy(e%MDZ`#L+?6za9x5oz+=5Q96XLhzV}QDU_fdX-DiZ<(zc(SjfX7eKqcOwQHlEm1B@('
    b'^d<w>a@3rHP<xZ!8|t7uOM;YopMr8T-'
    b'Vx@zmkCN)0}q2+%v+~s$gEDN$sq83hmuwP|JhPLfe(VrW19m}7?Ed^ZDq}t`cgOl0Ilv5ad2AH35S+@#%j7)tz-LR%&HUb6*AzDtubZMlX2Iy4'
    b'nUw1BZm=<G9<v6!*r@Jd13Cbv~@d^Rfl|3Jz-'
    b'a6YHSt09g7sp6vc!r3x!m7?HPY>`&<UKWrpkj0{2OGb<^cA1ZrcaDAnnWABcF2`Sw*W|I#Y!R-'
    b'ZMf)7)A^1S*+}JFczqYkVX~lqy2TInX(w_?<BCOH>q&jnz<<lZ9-'
    b'uboc=g%qTEOgdDBxY=}A6$o^%W_L(Uap{*sFZ8KPAY)O8?e&;NLi;lT@h@JTK2ZeY16g$h&C#2P=;_fm~MXhCZnI~;pw2rV23g)L_ww^bf1t1L'
    b'o>Gn*!@4U7a-hUwFF}!Lf7Zu+%@s7B<Hoi<&bM5vXH*;)OOj#oi6jH#2m7--qcRzT{tRRL|7S?Ke5?IYn%?8H}j&igi6oEHU-cx;RLyg%<!s^+'
    b'a60sBHGU!RVuj(4g?Dkd16}VsvgbcGT0{-lSf&ECP&9ILrQY|x7Gcb=UafsXbAtogh!1Z`eDc4UR2OH%NeD;JEaK45hkBjDQt(M&*(?O(#>TT-'
    b'!5)k+HDJW3=bK<6*Oxad<)TD=wVepL?UZw-NxVa8{p?04j#s3kO2emIKadyx+G$V=nncP}(`j|QzC276cam$obdDtJTMTRv<BQcE~L?f?dih~!'
    b'f?K&|Kat|{ky8#Cjd#32qNd*te%5Pxao-d>Hao+7ou-qa*>y6I@<$x4Ou0?-sntU7vS{#1m-'
    b'Hj#~k385=(Q#Ry*(stuDJFTQ90dGp{h#5Qnpq?B#I(U|;eaiyp;E6!#!Yjt@$QCm!DrNU<?M(POvG6uD|WaHUGR{I-'
    b'ydbQ@ok6q>M7}}r7wbLu~%S>;Y2p|d6sNEc`juzR}8SRQ8AjZjo=HONpT7xKz_Z5*TWF-'
    b'74HZ=o^`Jy@~<tsXWg*otktG)D^!!Q1T>1udxH+h?wiPh!{~b)hZhM1v+bvqtXu~?k{;sfc^L&dNZy@iqOrdDJB`M3me|^Ws+7+lqZeP|T6xzK'
    b'o0E6-h=y7a_F8?CUEP0HP1|ZXiNa4=mqk&N@={m6%IMc-w9Z<t1;U(BCo-Auy=~(fM3kPWv%)X!9YJcb{eJ>1Dd;>%JH`CO!Un)7!nJ-'
    b'5FX^wiyp}L!-|}0`3rR}`r=|mu=5fOx;)(5ws(IcYL4y$b8)f5Sb(IX(ZNGnZ<2&<9Ghdx2`%Z4->j1c_7T)GHv9+Tsb9IZm-'
    b'#Ii6H_o79_&*=Rwk-jnv6;S3L>KI{dA)lNuEb~e^(1TMEG|nrn7=y6f)7LDKqjZcq#mbc8&BiHppC3j4P~mK+s)Psn!6XMqE-'
    b'g3eTAcw<z^{w6|0CH!u#WlZoP{A)^ILM-'
    b'UMpC_BUcD(fQYr!+cc(?7y{p5X})S%HI4P$MF3I1`)?lPHMlW8ZB&Sq5gk;vPu6xnhRul#QGdG_>?H#YdoBl-jWeA>E#_(>A)vq1vQkYcIVT@p'
    b'jlYUu;rz7boMxA7S>&ZLkg&WE0_{tJ!N_O29A)8=@hKm;U9^7`>=k&8-mSbs9oX6f-'
    b'<i>nUvO?Uh{Elv8F6uvBSuHLB@2gEfw)&S_JrwF#==Gqyg|gD&mlGhayrY?M)u>i_QkZ%l(K9Zz*C=0!+)NE3mSrg`|#zP&zTVm7}4>LM(`|;j'
    b'Z9drj4n-)A|^1dJ-DJ2$uk#R)*ve(@A_6W(ngjCRNF#Id+4=6Z)TD>YGKW09xBE^6;+on&a{O4KjwHf-Ph5(eCZKKT+WDzgZPLvg|Bc+Bg>=mf'
    b'f_i$yObK1@)vlQ?tI608xAc8wzR<xinjbbJdG27tJ?nv9R){8PZmLR(08#O8I2J;2pnuPzymFBE?%b9B9151~WYP9>v!?I$^-'
    b'HjA9bpRbVm6jM|ic5D;yR%P+s#Mw&$k`Zk?QNAtl_HREDQp7glP5D|drWEUEMXU_I(3BA|_d3lYcxWX+2P$3mjk?xdX_1vPwNqP%?iq<Ka;(Hm'
    b'@8U07`IBCM!(hD>BHojGYS5(J_fND<XysN6EYiyfcet04lBS*b;6^IVVXr+qBvEG<gW=9)EH8J$8IbeYfn^C;#&F0Sfo5_|>9Yq(EP&iIwDT)Y'
    b'&c!nPw@NZEVOn1+Y+Pb1}`_^L)an`IcvZcu+hhu>UgqGo;3Tn~>pvg!1IE?F_{H|r7BhilOMMRtXp$3^CbD40Jiotf;@DD}wssy)xPZpFw8;2{'
    b'ajl-E1K{mxQg}yj00NHGaJ&-ffjU2e4YT?KA2|t4J0e-'
    b'@)Vh_41lz@*^WvGLSZkB0^2})*S0iVv;oCVUN3(uYItF>ym+1;b<*$xuz!rKS2PScv&TX&C!z3sl{n=L|>)Vi!X+zun18%~b8_l<~Nc!zQQM5>'
    b'AlHFr1wlxqiW*w_ZV2|t}rO_h5m6i$n%zMgKR0bW#JF54m+5A1ekAf~{~KtNm(Tfsqyu*ba;4EKuf;_eWIV{)hPQhrCMh_vb>&6YlbCIRTY4bl'
    b'4useDQfvz6An+~=y2%5(-44t-'
    b'J+V(#Q#aL7!hK)8s?0oven#O|($<;+X~hJl)Vv=9Tc1snIpow2d!9H$3yEzBcS5`UUHQ__1Gmkm`6y{kc}VQHbyU6v7Lv6317uX;^XFkMnv6P('
    b'txtsmk(k)zPtF=A(gX^ZG$i#6=VE(XdiWn}nRZMwhM5gG2qJsaVCynYvhBGJ$<W@}(Mu`$y=MLT0Y>evW0F~xgKI4~Q?WL<y}hAeTm#<v#1_0^'
    b'=(I?}(8&$VX_B)Dgt$fqYv1$s-'
    b'VSBGcQRU#oI>;ewQx4_Ku;uY;+PxLna`?&@=34&cA7AI6mB=y*14xuV7n*rCQk4_iDOae`i>%Fk~c<=fm_+F{zEsliU+Jwdj4PXu^AU`AtBAOC'
    b'N_)aL!_~Sj*0*^yRP^t$TWg4UGNh<=<wbC&vD-wIso7EK8shq;$p~~wkvIhJaI`w8jRSG^VBz8LVvx7j1)VcL9Q*Ng3H#mcAa>=KDgpDbMSrNY'
    b'+Td1hZ+LBFxaFnk}^o+K4I96x-hkynBrCC#HgicNRYLN6!m`eav#@xGIs%nykg&0aq&Yx2c89$Q^iV*y>wx1;#(I_3ReV7WoGP9y3d=F~@%m-'
    b'f*w6XI?p#V}@BdZ_j5Sz48KLT}Ad-'
    b'+d2@yi8fjeH8#>D@lXtKXzhDNxFk;jLam2*DF;JV!?>nLTvxPWOoyVt8i=G;a#)dzb|YrS+a`qzFc8Z3i(OBrTpk&Vnt@IJuh1IeGFX9nWk5Rh'
    b'JvABxa3^4nH9vT~DEf7CEcWBoiXG5bfpY(Spl*ep*CTisEyG(4M;k%I-'
    b'`i<EQ!5$E1jEn~gGBd#p1#e5nb~`po(+0|I4fRrh#CsC?~YdK(WRT&HBuc&5Tf^=@54E>L=Q4Fry%@HIJK7y1Mw*zmoPe&#Reeu$oEe^R;*yTN'
    b'<j-{?RKcK%|~^oeY9Cs;#25S^zsZqJMMCTcpuVC?PE*rNb{%4`y6pgxwqVFl}08Ws19o(}_c&-'
    b'Ln}gP^ew!Q}SI*oy;DdN;UA^5WCeSdv3!cj(s8nlQ%87gTEhsU?$_MZ0NOAjG!1N}Of!zS@K-1!MeZ4`>;)LD`KzBj=~xy<bHuKB}J-'
    b'Mkh;a_c)BHWSbJXT%Q2YcTD&Eh6fraL;YQ$rk`vSy8KE9)if9SaZ6?VQ`Qt4h{uj?GiJ?ZU-P8)3eh`3+z5qf4dn`nCVx+$FND-1Tp2wER!fW-'
    b'ML74gc{F-x6Skha$F_vEWeOyST4w{}i(%8hE-'
    b'?g@0n%y&xUt%rcQO~Ks2axm3wM;jERpnygsw#IvVa>=r4U3TF&BaxA?E+?gT6V)L^XGzTXs@0u1N(Wfw1`wv7uK||BFVK5Cac2p7q-'
    b'f>;Q_55TOGWF}34^)3$q}h%xF?gskK-yK_OCL2*Dfa(Y~1(<VEO`c~NR??LSq23XX1;|O|LDKe*<szsy@9P(t!8LWM30~2IMFA-BOBI;?sK$4<'
    b'E2E_FZ9Ami1Z%~by>s8~ki4ZfoB}F3X-DF4OGK-x>a>Mv1Pi?yJB`qkGA%kftXy%jI*C&1()wmN!DZGv-*!<N~w{rx!zSg~jE_7L?cX9IPV6-'
    b'xXKLKepfZ+KE+!*OsjP%KMnz_Z*Da~j&t5L7ni^1GTIC(F?fdt+c<x~rC6)$|`GoMNlR3eL;!`?FVN!Kw<e}zRDR}h+DQUkW$7`GE<4Kw(N1YI'
    b'|<ygEH|sQkC^*@?}4IBZ+Am08N5PcnuKRGf|?7n`NP3(dpE)-'
    b'~+G!zx_kC=qHOWJxY!W=+9{MGVOzHlj5b3B;GTX!m3~SgAwKUEaUAz!_Z@8#>M0viVs1W@|hl2`v@3nNOj3`#pFhC80+Gr)l+yd+<ks-'
    b'}s6>QXliI#BD-4MK<*74#_Dqg!_K=fwll~&T+ps{kZm8---wTYfS6xG~=FY9Ur0Y6viU9&xLb##FEOg1geCuAU6AaCnifrvSWz6H$0N{+Xbubd'
    b'p-V8W}4n)2kW<w>!JH<lO(yQvBV3Vg6ti)E@0iS_A>5oZ`*Zcqj%Q~h6^(d$@@C(U#Cy2Q;kw#$On6=X`W9Xd`E!s+ze7}wcNMfM5zgdLobaT-'
    b'*iLS3Puy9sg`)z-)eoWeP7X^F|w)hQ~r=%Vutb!2%Z)Gq2~rbIDp4yBW#s@9ABhR&G9w%_%QMs4gRIAhy;RJo(KbiYDAdxo0LFgH?^-'
    b'fxV`&vZ+D=2Uix!}v9#oY12cj&Or2N=9)jJ{pMQ09W5oZ0n<3As9LBMn(c<K~Pa;tCE<766igeDSa8{&eliDU_^OX4oZi;Syz*L#*Fp$Yu^Abk'
    b')ht^%EjQ*wY;_4SO<Oz}g1;@X8M1KFrQqV%89)_N4taC@|3M#=d4UuM%*K*YW1yjS<kvVysxfQV7QVzFrLKOAH{E*D-'
    b'aCp0AESaedWEkYRqJGvv^wFs+V?$s%KA^~d(h!MPKO&uvYac%=r#u7NmUfmL7xbxwv{hQnK~8x@<MN$`cqGe{#aCF^>wb6amFTqAm`-'
    b'`7^~EqJH&bEyc^~i<)^QRkIAFLqxSie&d9H8xbr95Z1u9eXTRVw%-;N`E(#M;^lP-'
    b'(+NwiObXI?~If7zaP4uvN=WKVfKxRMqX`hXoeLAy(E^1|2LDZ=fJ$9(dQgXD-QM#t>V9$mPDV{zm};OC?vLAEN~VUlCg7hVNOdQMoA9+W5p|41'
    b'1iwWWr!p3AdnPeQ6kp1)a&q_Z#t5d&|v>1f0yvL2P%{bI&YW*I{>$%#nCAQ{7D0=u%o5n@>y5@&bikK9ya?*@3r<vk7UIUt##*$rqUVN})h$F{'
    b'T^uwO@~4@Doz>L}qaZSX%K>M^Og%dVN=(oZ-V+PZN7N2P2(9w0%CuG(D6L_+ThK6`ybn5*I6cVQy7B)@=mGO>%R$hk7&z}M-=Q~+;})*7y-'
    b'eY&O1eb0ptd@DfgT_Nju4wE4n^Tl|E;p0;MB-*s$w4K`Vhnai#k{C2UHFCDuvfueWx1MfMoo4QNlvDXC_j(z#L7;#)0gy-'
    b'ehbDN3k-KzJ0u{Dis5<{v0COTBKmO_)eI4P0$zZRCty2C6brn3pk5FiP8wi|1+U;dXqdv`6RhX-mqp4H%0c|VPb#U=+xrt%2ntbONTF)L`F}#L'
    b'^(<i&_eqS4<zOA0_nBF+um`Mq?Wk~m=O~&Jun#DQpzZ>+n_g^N}qUAIZSsRCHw$BG3^Ga59?lmib7V3G*Gx%K^86q}#RbyfNZh7MaVCg0RZ*{d'
    b'Si<K)j$sL}zuW@>~R8m4D_R36;A8Dfnc!#Zu9;7!(^d-I09)>nP!O%>*nvL9BEv>1hR{?6c#T6__Hr`~RGtkR9O)=tQ3*i8)H9xX|OEx2#yW4-'
    b'Fde8tI4T-ox^P9h>-Rti*kKf)38Kj;b(R4-'
    b'B@Osbz(GpF{6Y%Bf1@m5?ui?hx81%`|p<KjJLu}`O)pL)|&094g|7HKCBIl{5H#Ggbxz~|33G`;rHWRFmVieX}TuHUe1V8Ml$XjT&frLHM65||'
    b'k+f1l_9U5X-xQs9Y1OF=-'
    b'A~4LaV^5f+Zz&$j27j%9J=&WQb0KKET`%ACS(coUzRC|A4nU3Q70xLJl7?pBcwQA|VSK*Fq7rCSd(hHzU4)2P=Fmb-liuz+h{qbZiip)bCl1y~'
    b'k@ZNh&JZ!d|JN8{9w-'
    b'K8JyPp3G&C<j_t$(c(EX;miPh>;!X3W>?4EE`z0X}&#rZZl&>1dEJ#<VUz}MiJ+=A&Tl4m3#8Ki**6)#%`^eJlcF)k5I^|3jEjA*gUil%W@lPY'
    b'-qws}sR?QMa`xz{Y%#q487hXd!+3j@=Zcb+?=+O5p#h^ZP8!nd}8KF0q6a<$cUK3tn$S4F|`$Skj!F)u;B5|jC}s|+)+8<zR6N<t15@E(>1V~*'
    b'5;r$iczRvaYZnxNRYz^u+&S8K>`2>EIpg{|JS;izhy+hlBp$hGU!T~&l@aPc3;bsKW4m!G7Lt&CFm>4#4OdN8!uf=K39a(q$kbZXweIf`8%ib6'
    b'7olM?~c%)pjoGmf}-'
    b'OCpsR&1LO2FE<JdtYhyy;5hwqFEEg7(*Dgro?tuAKmZiVNFva29Ciuv?ogg3H>=q#S4Fws^=*JDS10X}B9;jA8!jy^!5D?Etp@6?PwYVWVH1Y}'
    b'LQ@&4DfsOW3>Y8obN491IZ~6^ShEdX^^QVdj3AL$YsvXPzDXR+Z4`c+(rWB0mdK75wbfIGB(yYw$m&~e100`1WogNLi`)MRs5&BB!)0i9lIPo!'
    b'+yPBVPb$K=ug}#G(YQqGWMiJIFmhpYs#3B5k}*5SRTW|gpmaP=!P3*}jnp0=se($~)6(xMP911PIZ%syV^Z8d4Hm)6x(Z{ptT$mLE!bfzqRZBW'
    b'ri1mKpVH=|VmB$NV$z$`WH784TltV{G%}Y0B;8g*GEvRdCwmZ-'
    b'e{H{@Bc?qQSkL*TjyWRk>upzA*G?&k1gWdSJc9i_MXWL%<ea`#f9e5}E_y&COxqK$Dd+@R68P1LyjLZ6O>geUqc~nrS6m(|lEO52&u;IBK3G9M'
    b'3f|-lF-ABt&|Y2AZAfn6C5oO~xL`cMSyJQ+=gi1d;955&GQ=;g4M|N*#DG@DeS&Sds<?w7Mx;ag&WQ~$$8Zn58hU4(;VB*ZB~ppMoAr2$w_>oq'
    b'5FcTljb8%yXF;H$DHZXELH>O;sSrq`*aYBWRcW0G9v;@v{E+c6>Mz{>=&oPUq%8$jUHr4S^h1OT`vqHM@z$7hN6SsRX<s=QcH;8)gd@pJM%#@1'
    b'O%Im&x76vMNh<J-'
    b'aW6cYl^W``GgD0xyq~2!R_vQb%=+QSzcKpJK)mJqBzn~L+5pprKG5griG!E<4QuJ@JUnaGjPlR?f?8y>JpEpw(VIMOAXBe0fZ>sSu>!xW@=%!i'
    b'N;~@UWTE-(D_H^C4bt_JapVbt<&hHzAX~%$I|@Z3Qe(g#Ll5-'
    b'sl0Z)bB4eBWowP)$`6sfH5N_crj%hci8z5uAH8d4eN#tSkSEgIeCH|KJL|lUy%N9Vy12lUt@H4(!%i$h$Vq{yOR+}?&X+=%}%qzzV{=l#T6@V&'
    b'w*m*00pC)~s9El#)6%5BGF|meDWJ0lwCk;7L8Uv_vmjKU6#UFASNU)avN9vWRT;}v8yfXcPyqi@CzR7>IJ2o_@7wfHKZo}l4M$p|42XW}x-'
    b'<YmaIq@+LL@oyHG_y8vlVHSurScOV#lDPv_6Q@07b3=O3uB!pcH^sp`<l;S6o6})twdGBKRp^yfSH9zF_$Qf;y4aU2_$s^3cY`xcO7|hvk}?K@'
    b'!F(fOUn(%fmq)20zpm>JwdAm1tuj{R%h^)%tM{{=|~;Bja3F47(emEory{J3BZ;M`Tp-HukY=z(7{Ssbymr8ya2B-'
    b'hlAcb2S%T4>jUA~`PsbT$~p2VZxk#&_vw1W^LrIHmgVZw6xBT^NIZCYY8|RAv*&5aG-'
    b'2D&4hfOZ5OpOhzf*lh!og(2k(i&440OjV)^Mp!yLm;r+(DqU^&`0ST9~ij|Li0_;NtiMyzc1_@K$K{y0?VZBX|kFl9iZgt7X8Qn0EBDH5@0uM;'
    b'|EKUIwu@tE#9;ixx^(@pGEsDRttx>a5OccX6?NYFAqk9Y}13Ks?MVCsSQ$30FJ+rMe!w`c3GR!o5c?q>Az?YRe}K*fAVNl;P<O6D6`v@`Nr0Ye'
    b'xql$0`HASq25#9{rHAmAeSZG55%>eOt{=Z(U=;S?`d)8<Lm#441Hcks6B(s)h-'
    b'*L~F0hEk(2jx7oQgRc{UA8z^;ZmgrE)d<>&%hrq8hF+b9AjddMCUoG)6w$qJZ?_pn!D-'
    b'mhak@Qj{o1HXp?a@fX9l@D}K=XKfZ|xNDEd2>n#Eto5*SBa4a?Q(8B_O|N7;|JyB%j}ydoVQqmC_CfG+jhWKuKt=JMgeX2LpkfRj{$WXWGP34L'
    b'+RVPrIodg6f7l95&E;{B@E>x@b)Ibr?>$oCSIcwwNA4SBSD6w2$Abhs0N~nu`|?)%wc`{zuqj6t8nS%~YhLi03`RexSWj%+G>^np3|qI0pIlbn'
    b'BcSUgBF;dE@l}s=+?p5-!lZ!Mt9o1>Jd>4NeoUK=ivS1MCFK4GuUe`Awu$_T1%4oQ2IS2YpMAF%E^m5~(c=MhrFkz`kWKkVO_vzlS?a!Q5B9-'
    b'Cit4BQ}EgzM>$InMZO3#tiqJV+77BY65l$`$YRuSFXI&%yPmCrOMt6@j&l$W*1jHw&uOWIU)UhqXQv}!y&sFes%2IUQu8Tjo@)zE|SDGMc-'
    b'49LFcq~M0?y!ISobv^YGO~tfIY}gCcyv!2rD!O(tz~zE3@x3lF4taPXL!YzITfCj_yNwM(Ykj#(m?;Fe21OJ~ZlQLP5c(iv6QPNbAaXCn_zVfu'
    b'ju95cRRMo|2v!4W2!MQG0+%Zjt<t;P?GE_yeeb%0SIu@X}5-'
    b'TzHQz4k<GjS30UYqat#Gy+kumpCi1EUjt2wYU>*E{H+4!^NXi`&o}~m(DOkuZYv3r!nZr%*6e!(x6&df_7tSfiwDpS>g)bUcKMcd<vYJ^IynJ$'
    b'dp-P!r!wbQ{MQL2owO-nk}#bMCOr~?FcrU>DDC}wh(4YDW4Dm<k&`=s?s`+175B(=kHN-'
    b'n4bb&3k>g*0aaWD9Y^T5(STFosmS=E`6S5niIP3O#(TT{Q0*obTX6S|YLn;m#YY>`c_C0Jkx*povlVJ}&kK27op!naFZqC-Zee6d+*@rICh5Vu'
    b'KjBhkgcj$zR=xE0)Oj}Cv@TLv*PXtH&G<$t!VYt{xtsddrog}>HB&!#I<zO;QA(K>WO~__T^RCK&f>=5y@hMQJ;i1etVhG9Ya5>5m-'
    b'H9x_bJB&<n!w@+_DNpa?Rf?epCnNh8~+m@WuP2ALT-m1&i51b`xu1xY6Ix|M2RsvI9q^38+Duc|EZrI2}Eg49m67|99r-9*a|-'
    b'VUcVA<X^DsP$KmnwhFQan;Xp)pj5eN|F^k$Eh3K|3WPSC;9b%pDpzHVrWHvLU%tSq`05cgh~V63(u<b<)Th;FY?Lc7K%{b$?-'
    b'_g7p#i2ff<EhRssGH@?X<`?v!_d%AB7!Dj=;O8E+ufz-Umey3Sn_SiN>JU_lG*$gJ=V)(NM)R0M}3@zg3+o7TMe*r47hx)+95pSrZjkOr_IS=T'
    b'(dH0rpQnp&9{;7!ZG{H_v8=^YB3NH`Ay@#UDRcO047>$-'
    b'H0OA6Rje(DKbSCt`DO*d7fpe*RcF>1E%8N<ZHjE%wz;J`i^xB)1ETPY~`Al?m+9_Y`ld^`!;wP8$1-)oCH2CGD2s&nLPEk{JY4E%RDGqT-LR7i'
    b'LH722+`-Nh5JY<W=Kl1W(ZuLGukIsRk~I$G0#&6H58IG4H@m)P}LGvIXpfUJE-s1x_2%h}99syd!~M_*`A~bG5Lt5uY+Yqj^d~5N-'
    b'M<oFUiBl3R68(Nji4DV<zx3*RvxR8+}RB-R8gKI#wDvkSbqSfb9Gg!DIbdo0e`ygSF=oc{EDR0cp*Nj%lPUk!AvlCJV2`AvyL8)-'
    b'$})?%6O?PbfI4znMPunC+}>Kt3TNffB2NGqkq@rhoOo@}cv+~g8MU6be~V6Fafs2hzW?P8c+t2ttpGqZ0o4j|3ce27%<Rs~j^&smlM!*q@x%1}'
    b'EH3QulWpTEm>9@h7@;Du?a2<Y>;k8h`S@?VMeiY{XXcm)A*YI5{&BnOmJ5+{*7)DYsfrUW*@z;U_fNSy>&+FXLTOYz<Bt&f6n?^kmYA&}6y*UL'
    b'INs?*CBQY-'
    b'|>&V^_8t3!e8AY`=DB;=rgFcZ1ncBGvpY+y0p(8RwnYgMcp&lFX^%6<PGuT(2gOSKy94gqH~f0NL^QmOQrEM|@*$wG{xUAkxvJ=Y+m@=P!rJ16'
    b'Q=oqzB&8iAJ}Ix^#BA`y)GMt)DWF>5@L`LoSHYylme-'
    b'>H=aDnY<IL7mKq;SdEuhwvFcK5r1xGGvy<mt^<3vsJg9)Dsg9_vp?rOVoOSm{;IL<(Ueo-'
    b'2Iror!Pa5ogtn`Tx%?=tQA!UKP3qOJxW>)p!I2GRjQ<y;5|69sB;G^#PHkoo~ZENXbYH$ho}^(%t&-<DAYT+=?={bQeZ7n7L*TzW;R-'
    b'q6V!KRW|g5u5XR&J8VP>MIgC<qX&(VeD{te=(mt74#vhJ*!W3H5l!$gl_P?7X`MH<^lqm%mzzP?h|Gkfcw^?J*1R(^=b2D7u2CiV2UP1$*0xTz'
    b'oF-S!DY6eJ(RtJtldcGWPc4}HA-{=|6^Cm@M+iGN^eh5}1yd?+^McyC)unw*A{$A*u!3A3tJNK2$!XK-'
    b'#`xK{eXhD_mYo|n@Yt>7L>V7XAc5ZMh#EQe$4}n4INbs;U6gZcoqo>G4t5%+JAm4G85QGTTn0%LlfMy`?@|VkPN}bIC(kq%dY7aCB?N*7(8P3&'
    b'quL)_#GltnWu3(A)!GvyDY{U}#=v_KR2h>P1(QA=a^hM|9-'
    b'hGi1?00&?UFUONIBvRXlzj<I=BhhUfLSA+4lmK=`SUZ&3tf_^wqq#GHT}n4xWqd7zeVwJ#biOw@%1$@_!(x8sC0V_9?!upzn+JM&<_v8dgMb7q'
    b'?70$U$Vmgv#MSS^wM~`1%oK<J3NHhF5d@VxM8X^7N3@Pw!b=pI_4kmA!Y)LIEhSm^s%g~WF<UQQjeDYUcSVv;}Hv<=^lp(jdI0|O3LluY`9xov'
    b'coBfHD2ti-'
    b'i@NOx7bXqE8lfqQa~>AWt*JynM851UdcW#@S>id$az9dT#Rs~Esu={WtP#je_*tScYwNHuvV8Lg_uSeY?l6gIg=DU(8A$iftpB#FWUoWM6QcMz'
    b'8M>%NK>_z=Q0Pk{Gz(!I_&ISrX*f>di);xV3~v=)S%+lxOk}9Fxx9Dq^<Mz23xs6qJ&wH&U`^erv)<XdX1z!bN4j-'
    b'qS`{Cv>WmqJXSD(2Q*+`1e3+Ao?H<lnFH0?B0P+0V?C=>Bix9s)IGwU3qR}8vn8wQK_fbTq|+Fu&pIn(DRU3KXQbaP4MBu}sW}FP=`8a9O85;y'
    b'rwoe`!#DTy6%CVIvv@(h#05qoJ6q5QUTfeX*)_#CUSF@4hD$WI{`PfpIHJ!+Y%;SXT!k%*TX=;IY-jOjrV^8#(@MTwC4!q+M!gf~6-'
    b'Jbp%eky#s>5?Xw3>E7H?n7cIVq!fX<KZ*f(O4%9VF*<EM}AvFwNnduWTaesCXPD@SU|GGsCagFZ6<wn6vXsV9ZIz9!osIaO}S*JKD)X4b--IMk'
    b'wK>P9G=ZLL2>M)B`J(Yhr)HD34@rf-L#eq_9*-JT>OMw4wp|@tC!9v<yd=82JveoaD@IpE1?(rW;8{0;JV?%&|-'
    b'dW$zK42A&@%{11XtkE$_w_@QVCpx$^*ULPYh(^jK{SKhio0<CFlKg0JG@ed_bSZU9#F;-'
    b'UY8%KX6DSTzKJ9FP9mT%0NYVPt|Qomd)_ThXsWXusLG>)KraqvTq&o|aYU|gr295@-GbOyW1{gWYV7svL=-'
    b'fNp8KmU{ucvIoOMGF3|d%w^TSnB_Q@Yf|dx!inDk=CSfZ?mpvkun40tw|xNVGi5PpQ3)>1;v9IiaG35&fS1!1hnKJ|03&uT1*#O>g*(oWB9DZD'
    b'&Z`8xVdL|!z%5|R!cOPR<SHv6@v1Dw4!q^>95GXGT+fNhgg+dDkt?cYSIv)#cC5xFO`G63=?9__g7}Yb4GPQ<<FLA00xp)Qu>!(K5XJ_lxv1&`'
    b'Gv~?oi4W7Ct42Hm+n)H39cq8e?TJJ7^{G-g*M4A{Lv_ZFD#Ep;$-'
    b'8i$lQI8OYDVw6{L3O=%7uNDb?d6Ix1#4E_Y#H&E%(KXGcWV6oUM_kEXIFkm`sw!bbr^4|PzG5%mB+%gL#lkWg5^3Iw|iV#LT;^HA&QWXxKg|9k'
    b'|#irB|03ys>!@Up{<IsCWE-OZVngP;n-kD=K3+l~$lpZW)8lO-N#U9y!BoXh%b1$|DQOqxy0mI?YK$?go*GP=(HF?t{%sM_2NwnV-'
    b'^W%on=Y{@<Ugu~k(h=k8ez<QD%l9K`8KZHIIogsSyK^%==MV%<Z&6&cks@2IB6^-'
    b'Y3^S|c592%qE;8q|lB2M07bs(@`1|p1T_MdO$H6!0W4K9=)7I8CEZ}<%Bp`z!%?9mQT|M15qO4Hig_%+0I_HcFSX0|!$OW><FWjx#0$Kd!y80J'
    b'S2N9{$+6R|nlz8CgWI<bJoJ)yN?SqW2AD3Et(_3_PATYQ1S{+kXfBFQY5S1!^TUbgi-TCF6HuTY>nLPzPeAB~?~J}L(7*&-vp;z(-'
    b'H`NauCrxSHYkMJOcU-<a9D{g7xGOp$p-lIG?;O{}Mv6ou0KD`yl${G%*`?c_!CsRu_tG_R{C2YIpnGY?LgMhB&w9ch#wCkGEr}M74n2_>7-'
    b'ULr<e`R4`rvgUyzar|}A9*AwS+=<j$W2uTX6aIHv!+x~!j35qrdEjNObiJEw?-'
    b'KbY$bnD75Z&_x!U$MT<skeKY?8NWHz1QQuu=Rjo62+rF2#6jp~afM08T0O!{H1aj7xMdJOjOW0XRAbKq&Xav8a4AaIF~%E}Vcb{Jn1sNZtRCxG'
    b'DXq-k){H0Vk(@HVRCptb%+9Pdq5BECXfY_L98ea39~r_HT>p@7fw(p%(KYHmf*K$`ddDbl8#O$OowZI6=@iDp&~qQNZIu(1U<gN&8Ku-'
    b'A##?vo%SxPM)cT7~(l3H@cpo)$TDv0}fZrw-{-'
    b'IeB(Suk7N9jOt1}X1kO9pu8T$N`R&dx}}RTvk(`W#NY3_eh<0l%SwnSWpZNwI|WibA4n2%<rG%*`@0{l_TUN1k+`PMopJ;d3n#2wM&P%r_h?iq'
    b'zxUc~xRv#_%!;q@uK*zDy!kwhkrT3n(j?Uq0Udeg^esm7>g}k}j>yafPbQ%v>Na5TKXT7dx#a`|0)nFw1`B-'
    b'#;W$S{vd)|QNuZ~QkzUtT+URZDi0ym8L&l=~)Zl539WM3_>8hqq5D*68Zzq8)f)3)7uJ)mtP~!Eo=3lJ7UDOMa<N0jDTi7<TEhLLio>=_xRAES'
    b'^ZiBbuDl*DcglqUud{vl|nB|2*j#97;qvDHmn1$-'
    b'VLSF}Jh&gF?NY*+SR5yWGlbN+9{4P6_!WqSYWfjQGUt9dV_9@zjEFAX0DUeEJN!qFn&4@Crsa1it?c*IT=O&?LL!*}_RA&ddlY5TQT$8g+flzz'
    b'O?&*|is38Iwv6h9-19axnI}HL-Y!LlAx+U<%v7a4P<R$pHca>54t=uZMAvs*>ySixh?Z=VUk#^A+j*=$JU#6n4@8PclA;;ZP@iKaD4DsK-'
    b'5D64=Sb85sQ#0o=x&k<(0TK!WFe>y6l*=}z`NzNKIUFWxz~`|<ad_Q`u7HYXsLQUnBMG_cRs3lvWh6eNy~5z?ZFb%rG`L*_ceqUUY!%`hEE(|T'
    b'iYbOS*5Osv<G`ETL?onsUe1o;9lT1hAP(B(klV~i$;YKoJ*MW;D|`Xec*u>80tEBQ$ID@^0sj17e8y!lE1<wD34ID%K`98Zl>Q(f;_H2;{ON*?'
    b'ZFxz}m)2Xs>~&IgKuMo41-'
    b'n|U;&AOz7hoGwIRH&W7v)5u=xkn#H_}UaGrQs$)vEUo1I$38_%MMyUQzK$XaF&l{WoFD<RDwQ9^?eaFHsPKdh}|1O06vwjE>(q_?0YfAhO)#(!'
    b'9@)h<e>dX4Ck0R=cMc^1h>pK|jmyG;-'
    b'&hmFZlUJMUUbcmdnCz2`5M%I}!~l|3iU&nsb+^P#IGaD$LiiEr0@9SW0FWK|j0UX?zN(F9Q;;Zv{90>j@%_4h0ae`N;ym?ShqToLTxXGD_Z?KR'
    b'd6WAinl_vr@}Ga~@Ijr=wsUX}CF5%a9(LcZ@NssbbIEQP$M)j6oOr?E;$%L*L%RH~C^!Wm&+6ufAHd_ceUKF^5`p?NGrV5}5ahu1S}MqDou#pR'
    b'GToOe~%eHl6D_W79Em<TPPWLv6i&2P9YWXf;w@gc?l(MBgKhJ@c+8hd%<FDL-YYXW_Jr1!r~En*%Pa1Y|~`^d0Eyg4t(b)Ca<ca5;Iw02!g+fC'
    b'yxQX<zh&3Cpymt$evOy8{ML3k9sc5R1wb+w<<=aPF?RUrN`*fV;@QFtAu8sYY)k-'
    b'MMTOs+?>)old8?|f}NK}Phw*nv+YRi9~zvv2@Afb0MfbPxwIvE?2+w_!E(Z>7hySIVYYrI6DsY+Z5Z+i|<GgWbAp&x>eOq-'
    b'{5_Y|IseVij7&h%zmSwoM6_m6tB&vprJFUtwkM^3tpi%Ta7O)q1Bfm(HYKJ#&6mXk2(wSC)w3qn7v__B9UlcK(w<OBBj{Gy0^kvKTn`7H0p(ra'
    b's<ZL=AEE`rI%mz)RiDIuukL$_-Z>*LhBr>JhQ}V%F33(>{zCMKowztP{Fe>)|PE|By8StEAL@OME~bYe}LRQG0>1jq?-'
    b'*1MirD0eA!<x#I8X%ywdM6cprp0{s|3v_<^0@5+xScO0ERN1G5PhjF_6HLq7Yj-H%Inf)2*T<Y`b@WoI+HVWGNQe}U-'
    b'r5r1iJcuJ6MC5`#aeLvcy^0wevwsU)d-(=tb6oL%<u*`!1*-'
    b'e`X5;e#dqus?E73ML(oy9?`N!n9oU6Dp728%Wrh{)s0jT1qP<k*D?Xhf8b=+fd04}I{C-Kry$9gMV*5vg|mD-xdq;e#~4X&$f?`&ffwMet(duN'
    b'yTd+PJ1zea1>m?=vMIJ5+>+4q^(A2wo}3k9@w;J9B!pLUOvPrzV{5{GXg9yb{5&n0lF4PE}Mvc=HN@@-'
    b'1sM^23WvhKS=R+e+L3uc4(wRI<e+|*S3B}1AQr_WN^9o#IF>@Vli@@75`Sfi+buB<|_ctDN}_0#z9bgHF}@-'
    b'nKo<zCzM{d$aNQE!9y5F<E=<>A(JP-P@cZW-eiW>&c@#JD<#%H!Rovvn*@%=@f{Mr5gAVJ(#`BAdxmjrv<IP}A|=nX{h624oksY=<(MUmVqh(p'
    b'cb>{F^NZ`za9e)z%F)cd=XdU^z|GrRm5n+IECEuQZXeOh6+xV>lJdUlJs2d#QrEjw}~jTQ!alVN*as3)CM!!ixNLZztPZ3tW~d3#P}Y>tZI$M`'
    b'P4L!{5JC5b(y?7OE{We+lPsNHvsMGi3!rBif>HxAfOyg?Rli<0S?M|1caMzAb;ta35@AINznun^j}T)Z?4!a9K4Zhv}Anu(RC)0|vGLp&@6#8d'
    b'*S(EHaqXcUu@gnFZhst5HAh>zgsEzfHGPyIZ|$(6qc;0RWR8D+GSaT)M-'
    b'SEosG_0Z6lo(5Mwr*cGeX!u!ucu<cqBv#cDI=o<4f+m+gZIH0=uoPq~l#JuzT4=Rfo>MDJhL1QgS&zrP2RV)79wQd03NxUcX@MTS<tLi`FfP1j'
    b'F8ck`zPP<f1W-'
    b'l9qP%otG)tnX|(cxE(OAkj<hJ(Y>&SL;}KkhK(lNHKKoQ+=O<3HJ;Cf4{W$7x>+P(ufM?veRgTy^*$t0Dlzm^m)JYl6VI*9$+PXHji_O+uzMOZ'
    b'r|DfsMtmWa|gH;vgPGlvK5Q?z29dV4+u}7mpw({SsNk6ak$@#7*6k@MZOitssQOjKU2G4(@_c(!wUN*N^1;XjdEB#Z7k{NjJwqTtG$M(XzzU6{'
    b'VG*Sux~P<%JFAzB=^a7TrZ&P>`jo-gC#`Wi?I#Y`);QcK{ipLjy=b37aFKe$eWF9UfyTAOJ)Fc3%(MWJqF_zl1x<&NZ^ZiYab?Sj>;ajCC0^0a'
    b'uMMYr&om8EhN5(&hN85`!U75)-}52=2KG*|ci!2hBYYXuo`b$x5N;Qj7B!Q(6jC_A0304thmVxY&8$G6O)K0Vx8LSUd1{^ByLIe#C-'
    b'OW>H<Xfk6e=Y8Rf!B7NvGeX4W|6kCc9kEvh~)7w56$T&b9DuBtO0Caz{AL!4A^al`hdu{igO1;lE#=#Nq8?9F%&oVeg2$3z1Uqj|g@7Sys9UuU'
    b'z_6K@+FapZyzcWfy)}Oxb)lDd=Lg=TE2bVN*a_?|_Y5@FMXx9|c@k-'
    b'kuRrUp)8?f58WrX*2**;y+5A7!|MNIOQs?8xJ89&ePXxo&aR9TC0czG>f1bL4>uj@uS(Cvqs>Y~|9sJnkyP++e(HS}k)l3b4Q9_8Lv*HEe-'
    b'LRLtj%5q0f+|01aIGL7>j(-%_-vuLz!d8D00O4QyAK?aDHhMU~D|><cw;BZ6<7g9_dI`%1+)wsWX-wYmDF4m)sLO!>9IbhIcg7`f`%-'
    b'4}7&)No3n61A=CN|X3)ff}@baU7WHUsM2L%$31)}<>D<NnTu)49Z{eBZJaUVr`qiiE)6XAWId5Z?Iy=)LhsbZm(6pVAU%)XwMfOJx_^q~{4Pdp'
    b'I;Cxw<3hXUEt5g<#UCg!<$&0AjAO52>7Xyf_%&8$an16ao7F0YnE83xG}Pn~&x{ra^ofL(WtZ#G6CE2g-'
    b'4?!iWZW_v_aAQF@~tM`yhFT*bM8MlDwVQxoRle_h{xjgTkMLB@cfAs6xd=QGr!+Z#jvwC2;ad&y?7cMWlh>4ZZ5OKqJDj2UhnnwfGSXc;Jca+>'
    b'b<}_R89W_(JDj1a3;eGg-Q6cG|q|3j%7S#{aVA9<~2hxJap+JEa${E0%-'
    b'V|#j63W*T?URnN#^YtiMA{QqkYF%_9MeuuVGT%A)IW0jK*=P$@HK(~$jg1T4wJ~n00kVqM)lpKePfEitY$zk<lB^*cG6I4o2qH5$Y?z%`~jEEL'
    b'x&TSgs=%pB{~FiiCnRhJu0<S9&Ki8m90b4Y{VNC=oTkk>TuRVV^wU7W?5P%=gFShHzd2+Zb6_jWfYW4#?S<hOyvQ>qr|%n%rAOrJ@v=OQPw4WD'
    b'xj$(X*i8R#FLuZzVvHGxd_Z2Z^sJ^uvIROSvlrg8@lim$bXF3oE1_er!#MNnBhK@>XJy!1t#$D^c6#;9tl(UUs2z<<H9|oZMIKK!dt6FTiHqtD'
    b'DJj`!WSn__^dP*<7V&vRNx!n@~hpUg_V@jw#tce?q5}&td4JLejh2NlZu0jMngoT)=lqn%mnWO`L(vb`6g|SkSeOKePsljC>LqwU_^RA%!9Y}v'
    b';;3kaHh)r1`xGOd;Ylymh1_C0K3oSx|Vf)<Yb8G@#p<Mx=x&dRg(w7BWw235*<Hh;TC8cU+u>0aIA$S(fd&vpV8A11_t)hcl0PpZz<q~9v<XXr'
    b'uHUqwvgoklWz`u|556c{#+G2*0K3Q3rTVZ+M1pPlW$M<<=F!DqSBvx+ko$2yUvjh3?7kvK5v$dyn3D*9N^nR(Gy}#?6G;%=hu%m;c$F*4_5V(^'
    b'I-w2du6y5zIbmE@1U@Cuyds$B~HlMdA}G{(%JAR?lMATHt9x~^})-0E+Yney1*2`%}E87qp@_O84Lk?e-~h&&2$A`-'
    b'Z%b^p1ErHa>eg(>t}Z7vNMo=c0sK&_*ipbz94k^bN-FxIGYZ-'
    b'1*_Z<Uw!Gm4>E)|pu{OK*ML#X>v}D#?A0jsAjBOP;sJx`914SnGg`5nsEKt|NPulAe=~!iKr?AId8f1??5?$S8HiB$Yg5Q`njexTw<S?;e>ha7'
    b'jI!nS=k}E-s!{4}ZKh3Q#C}Hka1ZOAGM^T?n?G|^zmcr+cWoaTg(@YoBi}b}o7rO8p`Qj80Ccl~9SY9I(Gjz!P;$_{bY7SGwTGUF#zU+A?|-'
    b'G)tTk1XjP*GtmRsb$4r;YhUDW&SfTsyjvJ0+}N5iM;6h%q;+$%yvx8q33w_%pgCgEDZjo5HYU}s}*)SDH<uAR@_o8Gyoiinw~<DrbW;!|Y5#Si'
    b'1eZQvHwgASx;oBkx_QTbl)MOLgK`>BUFR2$n94@ll<!5g;H{txLKx!i{dSj-'
    b'OgQ?>r12y_b6%@AF<;Db!_?$8}>ZCwr!)!0%CW%x1Fp=;V&%1IlNmwn~pm1Z}M#qOpgD(TkoPv09OVlcm-vI&CTM;uvpF^_f;+#rw(bdoBbA*H'
    b'Fx23M$zc5%vA9QXUxtQO=Jeb2YV1tCA&Ndcdz@_Ym$bL{j-'
    b't2T_>X;EhC)(*yG7)^wiUP6#vl@5)c51Hyn6gF$P??)1$_;Z!KR1LaR5c_qBy+V~h-'
    b'?6o`%iw97^0#4VK$#VYUVLsQ+92dO9vt9CUFmz9xtMt7z&>mE$)dYPIN7q~_%iPW=N;{I%(v(T4kJATb@d{*_Z+Vj#C?^b$LlYILo8=6npwm`F'
    b'37*0p0b#|=$MQH$QogXn3VA=?gnBFP10wH?R-qfSxd&-'
    b')9(E55n|xk04|QThpYxH?tbl)tGMUmmrmZWEnP5jgAJk6bR|o)u29SA2YwePoY5#`aa#s`f!3{hvgXgFla$(1eDEdL6UNiCjj}}6Mm|=~botfY'
    b'+9?sDqDfiyC_UnN;q#Bv&7XbyBd9qlBA3(d#A*GQkVl(z1Gcp+;}s^#@za@@?K5&Akl!#L4z}r4VQOd?#Znhjh+Z;Tx~#ilBtVPWZJT1%t=S`+'
    b')xA7UIwZn>xN)Fjp)o6nZI=`lhtnWm%VZ`99WrnRHNj22gRH$Ck6w?x&g-'
    b'AQ0>3mfVP1}`k;gSfjDe@<KmHvPw}Y11FL6_pt+XK=lAkBMuo8NMgN?6jT)L>u;RSO}nYIroN2DimXKS(88?cQjOci(gU4OK-'
    b'6nF_{HN(RZJ$j>&2TSiAafa)*8hb1>Z#Z(4`bnt$b7(tai;nSZ!&0*Ejy%b2<MXa)N>tEfv=Hr>M7DK)rU;vS%<lD8<a~JgrFj38ghpLC%dt4A'
    b'`r(<#2mLGol2NakVMo}39@n^;<Br(OkO{SqEOQC<dNIk)Upp%OC+_jA(B7t%!EU>z*|V{(6D!#>DPAwl1f=RuUJ2n5%DVvWgG9-'
    b'|I7aG1X{{#rBaL<_NHw?RajUG>!6USeCfyu==w3`-'
    b'M$wT!pzk`cAELR+V*OM!Z#gumS6?4gLMFvOfK{d?=mEgJ47XKJjLmSz>(&m#G8^9vzr%&h`wZ8C(t&kD8}H*&*}&?qP2QW#ru4gz76O*nz)@-'
    b'jN-S|{NEGZ_2OOEkH*QI5Wd9fLd&h#sAjPKFWtpNb)y5}8(;-^hY)s2M+ID>jyMhc@hIlj5!mbG)Komw_v)C)GDs5Q=o||J)+r{nvl^d3fGU`-'
    b'ZiwmDqz9q_cRpPFsO}FMWt4sH#Xg6%RMvtNA`Es-N?pAo;7Xnm?a5D3(@}ZNqVfe!y$JQ_DL{mHp?R$B~a`=Mm4O3HR_A8-'
    b'r&AI`#qy!zSw!d6qtdbUaJc?sxqtpA4ss!R3t~I5*m?T;sm@kIEA~HW6C}Uh{%Z`|0{^<^2#~I<p@k9S8#;z@}iH?KvdlHP`R5&Qa<dG~Avm0C'
    b'7fAv`ZC9v`nQYDy{sriT%9(9{Z7BM#~iW*v(#>bxS!8g?aKuN9urT=)?CXF^T9lKj`RWK3m(=$lpJjHD&)%MR%QSjz{w~vEVP<j>*u4^76`1A1'
    b'j|LnvC$QH+uCNODp`=d<vB4ny=Du78wHxaMJ1wnewZq|GHnNiIIv{W7al6bPP;GdPO?MTKjF8<B547{)ou%(DtAbq>>Z%i>?@Hp4rD5kpbFSsI'
    b'J7nLHRmnY@5PpOsu*+d0VRJ~`13wWhyKXWig6CehWJKqJP);zdi1zLc=<NWfu6TkVl#t}MN1e1anLX}@7tnB;Z7RJn=%Ku{W7MJpT<GWKlO{($'
    b'cCa3%_f6>CQDER&@08{a+D&K82ZW&Sel3U%LZVX~>-'
    b'vD_fD*qi0TSH=Gq8!FU6CF=3W)2JtQ3e+dDEj*PL^bIeAMf5|&hl;ed{)_R&%I4=jmfLr2fdx;6?SCA$5;dtY4aArGnefKOf(N%b3WQa87O=L('
    b'eI%OKdele=oIVK5*u26k9VnEUa&;VSA>*IF5VI-'
    b'qD){i<>NcHN{)1(Oyo=ZcWehg?sL~Qgu=DUB`X+$dg?Nvr4%P>6g&IYoopjS3Z=9SEZ&UQN=O$LaI6GZDviDjFXtgmF~hC@NsbA>m`OyN3Nxp-'
    b'Ak(11JK-Evw9n2b9~qeGD(RIZ8|Dx#KuUvdM>SBJNr8Y03+q&PE|hGsqE<MXw~_A}GWM2Q#YJWoka6a_>HjCQ?4LNx<XmLmOjnx}g$3@74+C8f'
    b'7$f!^@P6WcYDhwbLRTlJ_GT9jZJu6e=g|<xEFGj2E9;B)f?%M*PSkW-'
    b'W)Itx<lbE!4g|mUA*j`>CHRMUT_UBB;uVZzj&PGlgtH92oVBt#a&7dUT4yE88~)sR9mhv0I%$ji<EXU-'
    b'dlyooUBwDTi{StH<p5gdNs?1RFoWJ?)ZYylA5d(fj(aBKKP~ckJPqrAwGh7UaEv#~*?(B=!ZQ*#)ELh+N|Cx@x?!2=aAXL-jer(D`$-'
    b'xuFv6F>aRA?lEU4Cvy?c~lSjbqB0oukYN2>7vYaH{b{l_SUnr3W)Nd2Y;l=ID05n6w6ocnRB{^M?R1s#u7=P-'
    b'jjR&DSP^AQLzWxjLlz+y$lnN!cb8QB~9hFf-l=u(UF*4+wS2qNd8o}J8n8yT=-'
    b'PMigVU@*kgycLmXenpQ3L9;ve)1n^&_|=|*smKY*jIjZKhptvZU>V~DZJvfNbEP~^;UYe9=w9lJ-'
    b'u6mAZ}lQurN}Jq)3FH@#Ny#lXmaedecZF>W%l(q8|8*t(rXVAq_`c^fMj{g`;+Z{)1Z-Jkzt-'
    b'N1TLe6%70LHWeibg6Uz|8OmS*E69t(;AxRT_Y#N1#^q~JB2?Hm8XI>Mbq~?x_iUcxoXtanPhJJ3)6NgjI$mf2B?b?zlM;=(93O{yyw9ETZX4$<'
    b'%3Tim|FMCA`mVF0ASQGtsj%YIgnlYZIj-pG(AKI+l5>Tk#FX=L0)d}sf9yDupv2vZ|Qc0`bRfthW1IM=G6YX)C0H&6?6=mh?CvBoNq1Sp0mD&#'
    b'W47{m-'
    b'dl9R~qUkE7DYCJP?s?7NWt6Wvv{$XQ&O~3DUHNa=otIQ(?~s@XYM+rrUT;EMW^&HJtlU>RQV=jc`AzCzx3c!16vQ~w5b!o0xLC*XU#XRh*OH)l'
    b'G_(7E;B)1qN);3~k0YC3J!)`EWg8Xs9V^v9e@Z(vgGK2~=+5v(JKUZh^oUYK<`TkB9C6&Ep=^H=T^V;lrJM%^myWiu#iXV5es6I!P}kN(xJG#f'
    b'l8qx^_RB~Uod1HD|8#_p0`WgF9WhM<-C{+DJZ|+PrTbNMrWjg$OQ)hlsczyvo4@-'
    b'Ib~)|Y9F%F#|Hc~OcnFf*@UhX`GE_GF1g*+Fv=ED6kG{;3*CFKKgXAJ>#bVS0+`QH3sy8M%?!pr;=(aBk0Z6NtR_7nqcVUj?3>PpXqON~tlyO3'
    b'sFiAkED&MHox6a~VXmGBS!uWDMAYLGnJL#F7!giIYl)TaGT^0ysDLWSyf2iDwhg>AU4Af)Tj{r~!4Cw25p8!U)I9FhTWDEmSGqF8gfo(67+y9s'
    b'5Vs#=wP~wKtqizE9TQHhM$bptsDBA`cko#iaC(Ik*>eqx+O36?_NxL__5F}-'
    b'5P;k+ADR?)Q){X^x3Ze|^clw^}zWY`aKA3LxPm~tQr3!oFczs~SPGRb%tqBA)>tM}pU9QMtZ><vDk!*Ds1l(0jFG0iHo|CQy-'
    b'4!@?$!JOiGijs!vp(_IUvVem0lQD>iIIb}S)(*Oo-mAUN6<&>mIl<2=+wfwa!GErNR{#-'
    b'0)}9z*_te<1+Y!h|2O{)!b+V@#J5<X0W%w<Bob$uap_&{eO`gcxRZZ6awX$dUuT~gG&V9=POF6T6wir>+jfOpjehT6F772~H?J>N3N_2kRIGPd'
    b'IKUclqyUc;qK9-!ApYv3U8zb+4c@A!Uj#Ul{XAV^seOQeraOOh%kxnTw9<4Arws05w!@C8NADOl$u%V43lk(GQGnyRbXQSBNkiI`-'
    b'R^3^K*$+*?@P7FG3K*6$T*M$=dKFTAj*U7{G~{$B1MxY)DxX;UH2Bb><$CMQ?*yttN)VKYQ7_)cn%Pf3LmkdbrPnK(-'
    b'A}mSfT2rHik?W$<|@DK-F*4Si)Aav1n_1Z(#Z;ZA~(dx9n7<yD@&8A8yxyzZ1-uW?51j;?({SVUe~tV6|^i3-tvfrjKKpxrLk-*e-'
    b'NFWgT3C(~oTRk3=L*Zc0#tbT6rdjcqk3PT{1=;pldA-EA&Pvmz!+^SCNuh?u?7h@Kg7&g8^?mL&Q@hAV+}3AK~w)B*8D2|f)tx<A17w_#r1p{Y'
    b'KI0fMF=yZm(BVm{59Z$@|63W<FQ`-7am4Zy{Wj9-0FVk#pW^ij;UO+wSgBtRmgayS1ih%eW<H$PQat;wGv<!({oShH8-'
    b'=Q8(rgxumOr4xn71rky|Rw@|Cgd0Rn99VYIqaoLWzx3M<qeWt=vx*+bUz+EYkJE~IF?1;(E$!l7m?bHoDllBA0}Uap5~&gun+Qu^J2gqN;Yt_w'
    b'rD}|ZYv~b7nYTTD3Cww&xEUw}_F)~Bf8f-P5`e%T<1?jax<Q-H%ku-'
    b'UP)=mO#-nsE82L=Ni{3v=!j@Pq0C*s$hUD>Ki>4thO&0BxwCEUL>qbi;{TqyP-dlLK6E)YdNLjx2e)VECcIxJ!#MfS{KONAzm)wllB+K+*|Enf'
    b'25eO*08Zaw!ib4{uB5<z9{g8)sph#aYz;@x3)v+8-zxXZeDWF%gky}SK{CB}QY$On(=wbPXvk=gxGt!X5lu4G07dn8YGA8EHW+-'
    b'3oHf#i$GgI5jMl@QSZ1Nf@rKX+H<m=V!UJG6HCGcL?VfoIz^X@dA4_%{+A@sBW{<c%y%gyh{UQ7AtR}3am+DcBRq57EFRa9PAuDcwDstNtX>jm'
    b'o~=9&6lR$L0u$v|LDg2QOpJ<tw>T)a!%G~UwgBb`6M2#93{?IMeT0K93(<4QkH^Vw#;$HfH~R(m6LKp6sAz4Lb+rZ9G@O>GRV{Gn8;vbC0RlSk'
    b'(cH~-oatJ%d#BZcwMfE4|BD)BS_)b@hRtoN$;$#C#A)(3px9oN&@72HF*Pgxa@G{VzaY9OAdqqsahnFr}UPvmk?_3-'
    b'CvB+A0Es4mImITh^1T%zLvsYwP|So-'
    b'{KTV|stgVI?Xhd^A!nWz@9jtNu3Jogb&f2trQKFZd<Obh7HzL*9%<2Ol*$wecftF1ej*@*+uS0}o9GWkHF7H2+HHj?W>-'
    b'{DWgsv%)fQAV5B$23=e^8z|>r&%>d!|ea&1p^iIfw%gK#bFJhX2sqVBDK4uIwyt`b(!;z=@q1ORbC7!>Z{v1Rp|VKcrH#B@9=m3qn$6ZUP&dsC'
    b'=H_ER&5Is=5}veB)IMTLTrgP;gTqxU`%!r__Dlhgjo7m%5yKap9<mt{70c}5xlGkbw6*IS0Tq@HPt%i8`liPg3{!bVJ_vMX1AfH=)A1wHCyGL)'
    b'Hg%Sn2sY;^kL;qoo#dmP(~*%fAg#D+*;N486p&fXHy89e(cs*90pr2QjXFCAO99m_+c*YJgU2zd;CE;y&$rqD@=AQd6)dZ9mOPfWT!3g4ub1Ej'
    b'9vngUA_#P<w+_q12XAGO}FHlPlt@_p5E}Z(^j=jfPddOy*|t64}89LU9!?31)Zw6>uP~2Cn=Hv<eXFwu)9gs)pwVviGd5qt1@h4F;mSY4Xvten'
    b'gJ?AwJ}$cPynAcxsXHzW3k~OZFy-'
    b'`?#I`z6SNzhcobF=*_zB)2fT?&U#p@icIRrubFw;bzxYTAxbEaCZ&VfBc?LTfQP_xR+M!K1=t~G`ANVJlCL|gAuhm#)fIWHlV8z|_0E^j@ynGw'
    b'B^IND3NmhH1W;O4TM2JNn?4|-h8NEp&ekWY`>vL=H4aHG~kc)t~wKlh91PI)}5_%tSbDJ0)j_n-c0r_vOUX*-g>-'
    b'OR5_TA<~g+ipLhpJ%sM6Pz|cHOa%V}qC$@?4p_p+zK2rXsVKMpMeB%hH2fY*7K7M~d5`9$V_07Kx)`Og{V#r*!%tz-'
    b'*K&Q3G$OQ8lh6C1S$vtl0m*$N_CMh)0waai)mr<-'
    b'EetC1xy2C<pu}!Ljh<QVjt}H&}$waS_NMqsJFq>BNm=LXg468AT6J&&_YB7h>daDU5hBU}LrUHDgFrHBU`$f$GWbB)^zUtap_l8RM1)_l|^k0r'
    b'pY$_;1Finjl9|vuB`%Ss<Q@IFj?BA(y`!O-CdU+qdbL^C%Sz1c#yk^X4riqkPy*-T+1I=6RFbiAGTbRk(-'
    b'BV}cQj+ls0RS%@rw%k(u}z%F{53?yYd?x_pA)uHg;KD@D9R-Ij2dFMv?kJ<T70V`*80F;B27&-'
    b'>W`9C=&e|&>_0zuqlLZd56**ttB(=e<YyzlMl9Z!4n@n-F5<4M+FG4CZDzoC-'
    b')lB_*1I6CVur?n0Oe1IamV6ivIPUgL}K*=Zd1HxXK!whk;fOtesZj;X?m|YYIy3ZhW%n}=(X#cXGXG*p3)@Ts8oO{579|rU6WJzG)e@7%$OAK@'
    b'Cn!W;ik15pP>V5`;>zL#(DqC&o4gyUFv<$D1VfjC<6JM_4Kic$mZkO-QeDzS{{ff2{!5m}DtH3S#2*tiR$hy03hOUW(ro8yB_v{s%A490895&c'
    b'ATViiKkMvmF`7BvQidz2&g`E4qt^szbs7VR(Npq%Y(wE$7J|B%fuehUAd6*g?Voqh<aA}P71J44`aO^p~IjDXS^32oC?wRk9;HT<w0Z7fS&X%3'
    b'1HzR@_Z_v+0oXQEv<6Rb9FDy8Vq#E@}`EJTUTmN!bNK{u#L|P8F82tw!B;m8#?nOH+HldWhiDh`A&=)IZc)u*KAE>0b{lWDHS~+Yy5L%e=HfvV'
    b'=yURo$M;%nIN3ehr0Rbe5S}I!YYpn_F?T%~!b0VkjPWcv#<*B83())JVlKiaXZkzX^q1xk*;wpMujaRCYfVjoqS?87>;a3V%)8RzS5nVj^w+xW'
    b'Y1!?)Zi{^xa!3Wf2M}DIB;cNxVF&&(}0`1QTE8qDIR60J?f*OkIIZXrpQF`5NkduVFX?q>TnY`lT#+sfEfI=r)xMtYQAX-zK?7DJQA;RfKk8<n'
    b'ZG;&Y`sUk5E4sfO2kxb0EXzzCNm)v5es>|^yNOiW7IPn2B*x_Z!G~IGVl``^vx$uB~=HK@SLE(+e8T&V_;aFCdv(#p+LZ3IB*7kIO>}@e~POvY'
    b'4LSu0m%nVAM27=N);Z<sn5sM0W#G6-&MP_Cejl`WmNGPVPqB^K`NL0yusg)}S0rq&mEMpdG0a^92OReKts}O%r6wK6(djW-'
    b'iGl(L$d{QQek|%XGEl|{G0n0oHh6y43ZUPMV-pT6QU-PXS17;n73L*{XTjQmINj+Zk-r_DZH(MD5dEcbJS1(3xwWZ0`t3^^!ES(~b<bB5AkYa~'
    b'>O1DSQne3v~VT)$9;YIMIG7|h@^!8Y4`%zQkEl?M$R$9;{ETPkDO%N2%e)#PU2IVw#pjHC>L~o*%>Ga0B1Awe+%d$8|diZ3H#b8gwb`|w9&&~6'
    b'Gij;>ms$>6{aAzDO<N*2Y5=pawe9TjbDZ~J}_rcgk$n|KMrB~ySL3ZXHY;o3x$Hx~FQ*fYT(YtL@qPx;^IhmEE+y6s)3BN(&V6!1Rb&OGNNL~q'
    b'1(OIZ<<3D9f=`aF|&V!>5)_l#ax$f2VaVwmg%c7se%X<=WZJaSPX8KOII1{(_gxEw72A#A3>K|2SOJJ@Uw@#7}Vm<j~*T2nC?p=7jkxcV2WD`J'
    b'TDFWc7?S97|kE8pfTWeR9&akyj+{<~XNI=T>K8^FK+X5m#6rlY8I!1U1t*jZzUB<Uco<w#7K$VHX)b0ANNY)qCZRL4ZPCYSBeK4x_b^y^WHIEn'
    b'1=`=gC7iLwI;Y%ogX@Oy_XYHr!DT9t_;2Deh1z&6F@4=3@E`NA+yKqiJXE4|n>Kf1Mu!3+~AQx;>ezDlQc?L9&HrN0Ii|e!Y=OX_YJ+9-'
    b'(hSA=jf<LGhTtpDVZKxln)c9TgH0c)raqHnn*^Tk+X?uU}x2s*i>-@OiFcfXiS<sgc2QDs|%|2d67;IRt)={e-'
    b'O=W+srw7@RjybQNJvlZuab56l#yxYi$|~{g@iJ2pwmOJ2b8#Y0BkulEjyWLSY^kpStpJ;=Sz7@v4^)R{iDfn8V5=b*o0-'
    b'9@zW*Pe4g*wL%<lly1Tqy^M?f^uc7|#%H@o}>^W5C&8rO&sp^|7iFef-3H7Qdq1i)}2%OIKpj;QJoax+N!5gyKPj{r_}>5Zf8-'
    b'b>c~5Ja*&R^5y(JjCch;)d5e=c%6$dsJ7~(6-nw8*d4cqHVJ)@*IM-'
    b'5h3Exz9)d~Hia`n_ZU3bP*cf2I2QPO*|AGWO_kV)gF%uh^B3K})@?DFj$`5rp{j%4vGkhk1xEwq)ZKTl1I}f^ApFyJXNpK07Pt$-'
    b'PkaUo1bMq~8%e^QpS*7Jn^6S2)-'
    b'U^H8ChFWc>mi?(jCfs0Jk!ryj>)mmGqZgKn9ak1!D+GQCLVIa0LBLPj!;WYriy5+W5|U3EjUOxeqtJCgron-'
    b'KtES2m-41I>wu`epNTt(cIrrOi(P{hxLO>eRhNO;vZBxP`p<pf_w^BR-wRg&9Q4!nmOCfXdF1Qt9P?b?jH`PhyZs1;2(C>y#wWzeL$9o#k0fzr'
    b'SdsXPv_$^y2tHVaieU#l>EME2FWe_Lk5smdC+{lV2z(NZHEF$Z!e6Gn4Uw_+?bZWP<6%t)We`t>ic1PAvY?>e5L(a95nIV`1*633f^Zzw0Yuxy'
    b'P88kz`f){%}VwHe@G{T;T$0$L!dODtA9Zt8XUEIxaG7-'
    b'V81zp#^%k<Tl_W&UOrbwUDtH?fi0JljL$zWRa^?Y(mk6awzaZ%n_6Gl&RuVq7k^bz8sbYpc&~S?)X^ft|Fmo*Rm5xDN3l>~TbV{*CeV@Y%Y(Aj'
    b'=<K-cOohN>2*d%dLHHMsDdlZo2rv4fc?#~=9KKyudK;43S-'
    b'DoV4qcl=nHD*_rW>OUl&VBfbZuUXkGVu=agH~6D&l3{&{|l?rY0e`!l6Oa#I&V4s;0WNmsYkRq|PdlqZ83DhgA27Ry$FM^lF1`3=&vRrTz)kOe'
    b'YHbC=XVLrCE10Pn_e7cj7d#Et?AZa6isZHL_%wy6Kc86o-'
    b'Xk6_$?H0`q(DoW?37wGqi5ldo{b31z6+<hbCsptQlqT=_`U9~ihuFnQ)3UMvhFLo%?Tlnr&H%%lPNPBn@`IYt*KXkudU75&pTo;Wp+tkQ$r)Z&'
    b'a5>w*cvX1SbZUUbV@P&zv&C&EdOE`uUc#z}+(&C+bqg3{UG`v<*kHYJa6Bx$tC+Coub1Lo0M`9tU)P!aP1HQ3b<aRa+>=&JE(t6HU$>n@#K7up'
    b'S1^wIAHMyoKBd=>e;v2Jk9_PEN7m-*k_B21ha--R<Dl^qqqGk8DaW4b$HD6YB?IG%GoLW~TfDEC{8({;vYa!6nL5W}#8&6tM!#KX3Xfy%96QC<'
    b'Rd3~tjkWYNlAslYz(0v$VXPPJ(|`{vY0P-KVW%3AoSj*@nW`6CVPM5qsga5}4!dCR-aiB<h34VlhS`IO8SnXm?(TKN`c9Gg}t;l|N5>oV@Smi^'
    b'dsj3|`J95N=}g1KLm!Y#X$!?po=6e?$&ZyE7?ATU)$usVSzQS!`nbBx_H@Qg^5O@CD@XwgqBVmP)i6tFeFe-'
    b')PDYjf;7L3Dy0vgB#qc7(`Trf%}PF5K97iA@8oG3Y+UW^UDWd2DB~C?mBZS(nW@a#5b)-'
    b'LF{`Si(rpKXN86npwP9`?rhls5I_)CFS|WoT!XkN(#a5I0+smXh=<O35O>h`<5QU<V4V6?u};)+_)c*0FolRb#SOZQjjJJFH5bzlxgG<2Q4)SF'
    b'@J46_xwquqC&y_OWtnUe_=Oey8WBNS~5m7HDmd->8h0XFuDeCR>D5OI9;zj=L>-'
    b'e4cg;Bd>x&KSWMVP(mJ8TsL+@mmN&#20fG@b;+F(8UNL8PTxmrmxa7vd<xwpm*?lYh{BzG|!;WlvHMj$h3$oj+4n=rX5gmtC$y`HrAFK<?Ovp`'
    b'&j-'
    b'0CjKYbSuS&x=@0_3nj!DykfRW?HR?OOom77l|*zXU#m$dg)_f(`}i9YFV5*l=ZOcqgBE4hmA}+qE8AB^}%}KtMW$2gK&jmIzsOd@sMziPd;H%D'
    b'c>`-K&K!^ZE({g?$BgcR-;2nx4bllwIJ;Ag{H>;xe6lx~ZWgb&`GI|JIjo-'
    b'1u5C(<PfqpFn#+kLzwOP_$mIA(`FghhyNib*9*9KM>_`V#oL1ndB$}>~4>@86bkj7E*V3=goG=Venk98ci&JnBa*F&dRG|_@gMD3_Eua0Gn+sz'
    b's%d4av@qvqwLRq4oKY#*8B1jtGRezQMbepj>*p^z8`g<4r<PN;yPHgWQ35sQlxR60Wh7qEU%04?mITflPE#*l8%Aq%Xq=5NMK51$$Z({lDzyf8'
    b'DUMJ4-oxa-gj}l#SRHwCwm|dWqmkYZwOe!n71{g5SHw>7XAt{>F~%QDF}ENJ(Sj((0V(9^mo{W?-'
    b'a$XFRJ#39;~cDcV31<xAs<N=l34b&3syBmFO{8GCT|lrvt?fQ7ulpyANfmn4Ru!n=@ZlWg&#vAGT{b@^aufcAH-zvUw`r__f4eU_s$-'
    b'C}vy~PMdtzvW-}mb?vwF8a77}&BbFmLU_m!Ob=%mu2yjr_1O2|Lgch`paTDUx!c}zLc-'
    b'+F>SP+mu+^{^#qlF}6)O9Di)nG{c*6i<F2{ehJval;zf~0*v5WIMaf$Jj?ONB;OK!zaTAqUIG)yRJF0l{b1)il`9>T}^DMk=j;gBnxxS<ZYH<c'
    b'!pri<zN+k1t|0rQS-<Szl}+0y%b!i_gDPo!K5f|rBUi<G9}&rN4UQpQU--#uy0L#NBD0zetk>}y(^cO~c-E;mp>33^KtHD{-'
    b'vhbojD?QUiwj3zkaec#x9WBuTrw}?#WoSdJkVr35H-'
    b'(c7PI2fngF!AVhJEZZgaJcn{O#<#Vqh`mkCdY*I<fOg7j>NOnVEnZrL$8}RV0D3Xv6D;1H#CUgr^wvG=JApgJ1E&zqr^uYWn?lm$p^1vbf2<;W'
    b';NhW`>NNP(%bI5MNJ}zVcn!a&;%bDFM#HzaWMc6Gby@uez~v7cZhz2qt_D~D)|p|h_N6pGC&4~-'
    b')oyrwf&+)DLbhx9PjRoZOCmdB%t&mXF@ZrqeRcuUxQ!!XE0>og?jiC=90nk?^RUBx1{0JD$+suHF;`89Y;afrhp}+gxm>e1K3oMgM)MfTGVxv;'
    b'h%&*>FyWfrpFSQh@vt`dFOf!gnU88{v)x=KX)i%^4R03?-20*=-'
    b'2xHK1+q?{eB*uGh!B77;%B}2tOIJ27NGDoVK$0q;r19+duTEK`Skvp6P)3CPZhDE9*vBR4ZJwl>r{>eP1j){1-yq-'
    b'M(hgc<_HhcS<h)EJY_zejnS$eiXu10Ll7{#KLIo1A3oBh!_gAMgG%vynZ07g~j$vEB);hEff2eL$1Ig4&i*^g#&YPoPCQ*CX(+V70@YeigbaGZ'
    b'dLf>hpzB<Kfyi;y-vU7viaUeZLJDLUkVD$Em!f;8A$wf<U^<Tudhpcc*_A$TGg1e#60LRgq^^?rfolcr`%xbkD~IqFbFK-OU;ucJDp0xXZjP%5'
    b'qZ;>`&utum;NmVK}O51f$>;x`||W@|24kI1o@N3k}iiOaYf$*r5XE%3w~6ivemIq>;*jLhyz-'
    b'=GwMdcwVHlWKaq3Wo1c{+SrT9Gnu;+%#9TAb&82QStPy!jIvQ*U;#QUc12eAqk{vl<Y_QOSdo>Gjj)?|Tbj9oA9S#TcTNWd*ekG5U#FD=yPZlo'
    b'rw@>7ERnh8O{Q{mHi~&r{_?#sTi2z>9LWx1BO53{4<Q5dh<??9n0S_3QlQ8;{VmAS`Tr4-'
    b'NDgi`rY!>S|(x_wS^<%4R4a{t55$U(X&Y|30H*o0eh#oKsqF`xKD!XN!7}hQB?#@ND*E_kW`8!ckyvF(0VdQWE2|2V+i^Yow)*I<tPHX6D6lj1'
    b'j$R`NHUx_GG-y-6VaUKF42`Fm^G<mR8oumsn2|xYF2D-'
    b'!0`2iJok(SXsF`Q4;k6vp583Arkpc>{Nn9emiz(uhABxab{{R}YBnZ7xUf(m0!{bS}jc$h5Z<mlnc9QSua4PgTX8QT}?nZ5o)%!8$>ya&?yX`6'
    b'1E+RE69tf|Pnr7vl1B0FHTY>_slFj$W+CQHHg91bZq*Jqg|!l*bAf%(XG8PAWmhiO4!*+d=igyiX35%d%$*u5V&usNKb@qkP?jonaUa?vBYsNk'
    b'Ucv6C1T^&@ezZZ7L_Kyo)Th+#y0v^DKGNzpP?G_LLL?<M}x6$(|byXl&JL3Fu=arDG#MeyJ8?p+>?aynpY*Mh-'
    b'+O7hRUW9UMCmZbQ%Ynl@M_IuDSmfbPcNBcn}MZ(cx6Pj>{gtS7@H9cY?pTp$2jie`j0^tCBi%!m;sOzR`>Kz)m_}6s6W{T}fn^<<V`CbF4obnZ'
    b'0VGZ>S7fwJHLz>GR;-d0(D9(waNUerQOu?!GvFc*Vn5vtY2B-;1NrBC!Y`-u%i%c*v37@JqrZ_*+p#$@*r%Hk#d(mNf-'
    b'C%*)3T|gfbp3Dh0x~r1b5J_IvyYfhM<c8V<5RX#=72-'
    b'4=mw|S&E{9_aCDbe_)d}+FA?ve{7~x}mWynjJfS=m9;50L>;)pWVUa(&pZr(7u?DMyYED<c6SVB7-'
    b'y%cyoWH`!>a2io{<V}#xd!V)=pUT3Z0y(GGw(@7q0i%PsbPB()yJ6%x58OF?ca?fjj*vD<M1)!T%q<BtiROP!;AF3$FL_V^Kp>D*iY{8=r@P^G'
    b'@vRrJP!Ibb+v?AOf0$Espd&l>KsxOj_eMKA+ma1U&ukMIF@TSW%{U^Vp2-ONSggjV*|Rhx%(0l5-'
    b'?IsWKj0^>hq>@a_FRcl0JYd)dpA`I#3TX@gfI>b6<RoY3ExS1F5k|Vf)a9X+~G?$Hv3g1?QXUZ$D@p@vr8x=iM#5&Ny$2^ec+&hu)M;0a~ZQT='
    b'Ft54f$AnTI$T3gDK0S?4-zvD-X*?s-Nv;$Z)qG<~#u@4{&L46t^X<N-'
    b'&S)LM%QZ67ydD{B_6|C_|8#dfP1t3KVgNOH4vzq}%NL2?}!@2q6zenkT)C1j`E3bffbXe_>643>u*Zx5N77ro=0qy})YfN2Ru@I|%~rx0T-'
    b'*SfJpA<>FhFG7k*zL1O~<Y-93zhC~KHn_#p%esdqYQJ%E<Ra*RT-EoTqZ|lEO!bo$|U+zM;EiCg&ds1RZt7cDhm5|H<A;*5yx)~TM`-'
    b'APYJ)DhksKl1D#1uYxxE?BXr11!B9>LYtyh(&C+?1=l*=GNsJPy7EgSLvP6ZmgxcZvYU{N^8n5biVpB9dmrA=yY{U^2MZ)xu5SM?|e6Xn2~_hK'
    b'6Oe2^k2e!d)OE^_iob=q%Fc_xf-'
    b'+!<%8CXS41Y3C$uKrz?SSd1OjFSKKX>CGYo@23I(<pbucmG{sQb#`^rp^ml)rBANrJXS*$K!N%97nDvUY)L8W5{5hRC4A8_GIEegXp4iM;0^$T'
    b'z)jZ%6Y`+G@%7KGXjPE2jy1Z}(GXX2M&AS)crv(1^UaV6?33M)$MrtF>g{$9`nP+(xdBPz4b;kqS3Extidte+F<{_M+H3E#kfzc;?R$M*C68%7'
    b'IW9h4NYb@K_lV8eNd{GgZf!~EyuUTx)F*4YC!kvWeS2m^64cl0B7iiYHw1dv^thcX^w>76F*uI&CNlCM8J&@Glu&^vymx6|sJx^w}>#j-'
    b'G@}898qW%&mMj!EDr*Ky}xJJiPa+#j;M$Rg(<+*%?nu^!dy5i0(CoK$$Ey^?Ihr*@25;NaCd|42|bl!D+cT$q`e<F&=x~8M1z<)T}6KtY$Ken&'
    b'YYsgXQ9;UgVsxl&dO1SJpg76tn?2=~M$povdV4FiMljz8X5ROsTQg;yU?jH9$8kIm!Oy8JcYT)Gpqi>YJdjl!<_qiuAZ?d8ijufPoaD+mbH%Qj'
    b'UJfp4unR&<0t<oBPBc!w%HtAJdy?nd0tJLmHW%kO}CWox$AP`uOr}afz5{YtbBK(ll>_RR{|7#3mlv<W3R@7kcxY0QAzWm+($$&%$GznZ#(}dN'
    b'!qEsGA#06@-'
    b'AkB|g2^e^|Id9J8nBfHFuPQDs!|(beX*ScWAPTLFh8RN~;<PkN_?Po3ZwWxngHSn(sCuCpW;$?K6bR9QdgI|v6yUOP&THR44}uj#5Waj0utK`y'
    b'u{*N6Zt~I3n0;M+ip!Tm{~<RqYe`~I!DDA=zY$XQC(rAB#J4Nem_L;3z29^+E?|5Y94g6x#hIfdsfr1eBY@}&k~{D?6L^aiT!iH)z5xmL6b!vD'
    b'{sj<(;qCzAq^XVR?cQ<vtZ=nfTB<nrpTJ7!e?xhOB}EI+HSAS>cw;i&!30-'
    b'FVnMSr@m%I>2{3B2g#MT4N@L8pfngYIP1hwQE3H_OV*g=%O6bfh*Tzm_+nRr^pR`*4vO8C*GI^XW3xwNmQH~EkERt;Hb+^eEue<Jdfz|j1=!V`'
    b'4580EW0Sz%VWd-q4$YhgJr(9K2Y*p)5^&b!SfDDQ4?L1>NE2(pwL<mED7RB!Dfc*Fk-'
    b'Z2FK&S84b!#e(b4PYv_%$~e6_ERsLvB4e+etyA=bwE9C@v@=g-'
    b'Cw8L)<>eaGZEqWXp2qxO;DJdkI0ZE#UIauM=idwaT<@S#rr(n(p>&d!_2)gdoy$-'
    b'W|p0xcexnw0+F#wRIPSk^d&PsY;#$p5Wn&J1v)LLc|WZq^<|ty2QAQ3l{q?qSb|$dE<Kz`l3B^|rG4=tPw*1dPopl6ken<#*j(AoIp~hJLObth'
    b'zN+?dPzYPUn2Hl->-!aT0rq-pf>Cp#@ymdGL+N^auOM06T_X*-2~khBBW|B6uSg_!*PN#m#(p|TNcf=fMI^{6-'
    b'o9BKr=z(B;1}<Xo>w?6N<S>qiG?;1Ee#xbsK>Id3LVn*YT)Z#(Njh=5p1K(1ptIuh`|8t@DIh5$^SLe4UXfi_7VQ{po6XrnW=+YGN!kd@V*Q`w'
    b'iBb~(!@qtwTo#uqcIg!x;YHS3nj%a|G<te=o>^>jdu|zz*O@C$lCocrT0Rb*DR_=-mhAmD-'
    b'A~L4*C>{pes9jpejSI={dvGHE3GWM(}ymtaB#x&!izSfZ5lRB%Sn0o4jm;k&=^ig?qY2;p4N7V8yNPrhR?l6;SmK6O%94zM053)6g-'
    b'<rj<j)I&Ce}U=t6<O=|zK=F)4=af;E%1io}0v#x4D;|+Oco(iGI1!+}mf^Y{TwOE4fNr9+&*8NQf`8}S(u1t3P57<V7sVty`B=a=XY9fQibLLB'
    b'3Lu-_Rq2Z-|Q7|quP>!}V;*b-?LlcfG=y!t~%q^#@LODT8Iq76<xGvl{x-'
    b'?s&N=OL6&uvZJ?)8Kov_YTWulDTr@vm<`jjJvLeXZ&0g)A+m4R9;#lC>pIbT^0T2&;~?o-C>J0WVQ+c9<tTI<Q|5IEkmfp-'
    b'Pu4VQW;XlOx@&26zC^$*7`F?|=s`s)1_rULLeY!y0TW+*WAq-utkI41!gi0zeji!7R`444?0FifPo{cVH0B>YY$t(4+eA_t!w6L=LPV^&XHwNC'
    b'rJWGheB;97x9sY0H#vQI|wfn6}W3_DRD0F=lRsD=v6QGW%fn1poH02}8UxH*@cG{eRMZAJT?r%h7nj7{NtMic+=JHW2xI<1Cibg|dwO_Ou5-'
    b'Y|wxc<8-;A3;b9P`TcL2=C<?}mrL<bl=t-'
    b'rtphs+hO20YC!UWfE630}u2mrt;;AjxIcTrhy*uc3#s@Wll2B!ma`5m2mB9}FwBNMXaIgg@3;QX5$}39GgGcLi0X;|`?HYgPuJOyK969}N7qif'
    b'cYGQKjYOe40Khmy)X0ee|GA!GIY`kj_f%|(F)coWt{@B#uOn`se4>>U%5nO5GLOH{VTg0SeJfq?_S>CE@jym$H)<P|oqg839kVVvSRX5k-'
    b'TJQM3!G@j-'
    b'%={?Kf#X5q^|K=(lNKm5pLpDVJ59*hcM(un{3x^0^Op4$1i4qvG0BwyFt=4V*afCv;mR_&wcyBv!Yz)4PgFRJ%$2B1DFHX6$5rGh4hORVlJ?%f'
    b'fGavNasG+`V*4}C^|UF3Qv)c5AcfKjl=0S$0SG6$xj(1{QM0-'
    b'l7&UvW87UeBiH!1V6E>cnl361w*M9(m6F3W?ByCf_o=eK00TVoebsH2vXcP|0ym5=Us!_n7*>025f4eM<DiFFL=GLGCoZ|}?&EAO?7n>4JfF)h'
    b'cV5#w1rC;rRv}FXBL+r5&A9Tlbo|sn!gE9#CmU-10uO~FOR0aRzU6D{}cX;8;$Q@Ez?>4QLesFpvw-'
    b'sFv%CymD=eGpib$DXU%&lu0lMjBSv#k*js;i@|@}3rg7fm&`R(RI=7wUh0U7{Lst?u7Qp-Cl7UanhA`h`9JB7B&H5{<r^C1Cb0qC<aA){Ub9^}'
    b'ZrOs0HXg)hwU!N%g3P$^hI#U~F03M52@SalkxDZ9AqKmc1T3a;0(D0?B_=f7gj%0NL_A_u-'
    b'W)*!3_~Vi_$%fMdYZ`X>$Q+eq>T99XMrd0sMWeq$l^1?_(vv=a81=m~&2nq;tbX>iS3^h)UhRh&6YT3ldSdGpP}PlErN(7#^FjCev~BKjMDyx7'
    b'qA!OH_Q#7Wf<BtzHw@LS18@>lpN;2b*RZj=bA{G;#jG@>ueELsBuKua#SH@ZQn{uSJC=Ht5Oq=4Dr<Lj!e_nm`xodv?HLONT*-'
    b'h8RwLDj_qb{*i!CoD|q!_pN<@8GILcWYf#B9$U=y6rvz=)de|0(a_k)7xXtCX8<~Rnxp2%~OiQ{C4&*3FFHF>T;n#zFkc1NRd5!KG<6mv*o+UR'
    b'Uv{Of4ypn=$COqi78v?!%x#4l5)H4nUw?;n}>_5$FFcmV?S&#cuXA-'
    b'3kI&{9XRt9eh&8Q8^eLFb>E=ke5!fxTF<HXwIhF0AFSGDT>u>5iZO3~ApN4k&1fp!_GeG0HI1)g?=K@-cW@93v1}3-'
    b'rLyz2u6w*jDu$V#n6niH$-|&id0}8ym5-I#z95S=;ELPe6**`7?~<o6-'
    b'uOVbqsdhPkES5`g$wYgvCjnB)cdNj?H^g_lR74uf!N%V16A|aSY5#r&6P?9>?Ah9{UeX4l&wy!F+?7XID;_3Kl+<EUN$+*dW(|=V<-'
    b'GDG>;h$EB!a3XJvxC_CczWkWnERNd3Oq>GRGKImhh2&I<1D%wTRQJ!Qq)aR&<o_srX0xB8_dVDPn2+A-'
    b'gZo2lrw#)8CbV`2L6{WZl~T+cod6MKGRp6Zd%_tN2>bh`xlj${h7E4Abe*GzD$5EqokONt3^8oK~mjig}Ei5eO9fYI}*PcUCg-'
    b'z{J|h3Bt;vBv6KNrlzmwoBQOyS}7#7FeXY;M8JcE`8jy|HdM#%mLc0I|8;1>`jK@-HZP_^|=K}<HyCXe%-'
    b'!583Q>es^}=(_mVPpXQ^90^(@ZEac+wovB)|XKzAZEhYVl;0*sr!cjn!-F>*B`*Nzd=>$$edR?9I6WRG{qV0;K_IkNL-zLH?zF3{f;>A0XJA>d'
    b'+`jE;`WN3WhfnXle9wQCpBbe~Zr9NlucEKWg=EZ%~-'
    b'%=PF3yIJpQsJ7{MVjY&2md0^j)WF*=@()YPlc=y&XSw>nN#uf_E%yh9x%<M{+$XLsm|=-'
    b'Zg;{vS2JaXwu?P1Q;~=V%&(W9wzwEcquwG*42hxSSI1Y0Nh2n@VLUN7C=p(>{4}FxMH>Z9m(7PL3WZHhSsm_P|MiK}s4c;F6G8%{ZKnMf*e7X9'
    b'E7hGQxuw9kR!McI?`7+)-cC%B_>#ddp{4G8qET7yR%Wxj1$7KRvIF0$oGdvx3j_rZ}xds!Kw9$~eE-H1Tx&LGd`S?~)oxRxx-'
    b'|7qt18^w$mHf|6Cwh^k>jen3c@UW!gq&fzpqq6iU4c=-=K)ZoOyq-'
    b's2y4?}p{d0CwUy4KUi(!K+vzQpG~uHo?^%(YW2K*3^2N6znPQO|0wiMsb%KQ4e#(u<2?u{>gURt$=zTe*ye`82c~Qkaf^+q$rkWb3;b{Q&m=+C'
    b'6sI^&{ZI9>I!w@eo$hDv|)diD#8pF<c4(xHj5y5viILE0Dx}H)Jn28FMwO5ptQN)hVO?~2>$FSq%C0=?C#acL7mt(X$`n_GQMJ{;ys;IhxpG0c'
    b'#afcWhV2@nBR8C;edbNo-'
    b'?(o{39F1w6Q2MCuEu<pm3XbDkj09IL_7TS;2J(YiScxXZR*YiS{GuK)xBGPe7TGeTmETP5KyaWYCK^{_)iwel(>%RrOhZ|9+<T?9>8FXGf=8%z'
    b'j5r-i_kNRDFYpjtgv@Un;(&BKqYJ3R#1(>AEj<p?Wj(ipqL`S1q}qK>C$kyF^EU5N$>%yPxU$<VL#KW{-'
    b'ndRiDYO48XxWZrCp%F&xmvJ}kIO>ZWf~HXbE`-+C^;BXtmn$FBV4;I1*W*eWfudtO%>bWRak-Dh@(OaLpYZDHrWV35+}pp0vZLQC1;C>grNv<u'
    b'%8`A^b|)KyL>05$R%$M@a!9Jo3wONd}asgp+~8JnPd`C65G541jz){G%yIXlV^Yaew6f&sQ)wP^0_p6^Pyy=Ct`v|Lh5zT$V7PgK+*}QF{H{pX'
    b'R_ai%H2$imyTt*mzDVX7aqR`via@*XJ#qhJUAH}wlo&c{yIkpbYD9yjgSG&@CNMYljzes2GCe~aR$Bt4%k{JFc22D8jP2OU*<db>+L>UvJ|g`j'
    b'wvC9E;(xR=qfZ}Az)9|`&3QxM4h6`LG=8Um>R7$%c1Cz*|0gI+hfr_%;?fTxnK7cbo%M6gqOmYr~_2nd|Wl99mby%s25tFgSriXrK>S+8+J6kj'
    b'#r(;f(eb{e}7~|L}nIT>_7nHFQs<=DnDCb=er8H`a2IuJ!1RJl!0i!5W^9i%nTIA9%;AQit)W~jzqTHpx060v&2+P7xy*BdxB;L4Bh@z=6P1K+'
    b'tMe3QDAWIdERHy%2L_acfs%8iZ7ov(tyea!Mj;PSMoTSBQ2OTY6ZYIKI)cR8ljXN@uD~^De+?(UR_1oilFk?$vEvyG&I`*8r~{nXL9=%$3{|r*'
    b'+1yjNyCq7A?~olWlf49^3-7WqsORAsDGTrT}KN>Hk9{T^DhB5-S-'
    b'U6HLB%bpc=bJRV59o3Rt^qo;8j1OZ(`AK!72Nrjt(~lpUc{bq*VVLULnG6Bps>cNu`f@Cw~qtbGteEig)<^|{H%z`_XJE%NcIK5B<{Tk^h}KN='
    b'p_XlaZKtWft;5MJHM_mFnzmwmeHO#1sA!WRTv<U2X76ivTn(E4xjyY)j~&Jtd>rA%^vGa|j)soq1X=o!iNu(-'
    b'Pyl9sWMkCJ`>dN;!&Y?DK4%bv91at$K|P4ux%n@mDeJl7&cQu7|J_iRB2=S$V8sMcUrThD**-'
    b'2I?Fjo97OjLtt6Qr^rsWb%X^zFKGY_X89ylHuQh_NVm{Ccua{wXBEs44iE8Cce2AhvP^@nf_9_mNq|!(52prx&(_x8^*dcO*OmQ41%v)Zrvm4w'
    b'4@38%tSLP48bO@ZA>71?%IrtePsy!x!Xmuw9C=EJHe=z+QGW!+>oT{qDaBwOwTf@L}$;a{&FX@_<k@-'
    b'i!69LDRtS!*A^P=bx?pGOij7n&1$O10-G8=rgN_*;QV+inTT9p4jot16z-uRpbGww9b@`GL+`mowH_s+Hs-'
    b'i>cJyP+r!r6NkOiZf7#og{SCR8Kr7F)X%7UcnPf4#^8*)VW-;7PiPzG^7(11#Q-'
    b'>fJW%rp$QnQUQ{yq<oNGjX?MGNHg%@1Cy64T1eFz_nrAhxU~an%?Ap1BY-'
    b'u3f!6hL(j?b5%G!#%$usJt}!u^rI8)bPtH?$H72GWJA<zLzT2BsAQ_)a?)EcW`-'
    b'0Zq$NqxhT{kTjq19<8nkIo+g9qk*1A$W0L$WsH0+Q1}$J6D)>I0}nPgM3<gbuX8ZKm95o=<tVXIjHp9N>ds#>3&Ch<Tv5mg7fckY!VWxs+CAFp'
    b'*WAR%6kUp^XK2wSGX1&JK6=;vUlV4c%Vv<e6>o3k#nYQU6-'
    b'}Hy6}nc|JxG6Vlf@xQJtkLtC|LBjofB7aWE0kg#n6?tBR%P*AwQ!VuPHVql|(0#=lrlGa23JNAus!*(x*a;@*-'
    b'YULv$fG5>Q53Da&_<iyjTIDQt^eDCu=YM$19O3Aum-'
    b'}s*(^s^G=4qGBGy0&BNmDDsC`<XmzKrq>^njoYa0tvh?>uBecR(bm2NCDE&XaDj%fX`+IcbcbbWjtEgZYrWljFo7_GBq-VfsC>^O{YO3%6xr!l'
    b'@vIUFIdB9D#g*V|CsfO29=|rlcO^g+|1@_s}h{g;Zc!kttm9fNrY0rne591~?e26Fk{J>o;>o`++2!4jhbE;bi#;tR*v%aC*k7)SV=Ob&zE84H'
    b'V3wQ!M=mjczT*OWmedvEXD2pu<W7L<HQcKdV~YBUkM-M;M~dmV5GiOF)Mv#H-8$V@s_Ca4Q2-x!iJ0??)|r^ChNNnQO+<c{Zf>Sax!C0%{E-'
    b'QKyp`^hrftrcLDP%1<2gi2Dya!au)`_%xXCW)NbFBR%L*+aR*1K2K|3b<-6X892`-#6!Og&-^|N=b9zz8@wsRpg8quPpz8fjHyoG``NZH*-'
    b'3BU+ygZ@#Vv`Ax=fq_e7umGF{Cii<chT=z!m-H9h2U+i=JiAVvm(j2UAfRufo96rQF*rZ-3i$$vt}-'
    b'0yxf}At6=TRcE@kGom5QqMc&jV3{K}oDW0>WVuKS5*_~C2PJqb`y2R>(Pfb#CTy9a)!Epft5bkfw}OeN;Jg0TJtVwzbHS8n7hA?I!=ddTa{<G$'
    b'WxEehmgVKi4YCf~)Kv4$ouFk&oup22HRU7o)j@JookC}qVri0Fl#2x?P=~;8u^qBxCH0jplOk*I(i-'
    b'@hTHNYcJ08}7RQECD!TDMKz0P@o7Xk3>cn*uI0|L&Yh$HMx3k$G>fVwEMs{)-)Nr{P@WfVRlr?v?7?Z%yU-mb82?&5Zn8wvEu;MMZbv6(C^^O{'
    b'CsK*5ww7;e=C>>Fm7x&SX59|tqyULoI$f{(9gFaKa<EdI4;Y+s*|iN_UMRn#m|X4Jbuc7KNp<p^cT@Yd%h&oZHo7L_iC^|tJ{v%NSt@S_uteA;'
    b'@_9MXdnJbt3nf<s+y(`?6!iV7g4fxs5gEWk`HqJKd6_?I46WHuT#6QqhBkcR%1lWFA!lbGL?^a9ma?L{q{H&p~H>Z9=Ela~5NVABO(QX8+KV+A'
    b'7-'
    b'BRCAFyzZ049H)b{BW{iWg@D=>sx+@g;o0fKB$NMQTztZ>e6$pK4D!gq_*w`^(Z+ng%zYkc8tmBjT?N)~O3HA4u8=>|s^5T%rGPcHQpbib_eu@4'
    b'B5=W^syO?WBgvPk0mBiZT})An<N4Muw<r!$8(zFIJ{TtHG8&VJ53(Ld{hZs)pi&7&>u3|`e$7HRUjWmWDstm%^(G(}-W14-'
    b'$akq!2ZYmdOL<VA4_sc+vW5&YeV+?Z6`Ry3>}}}0xyc3b308#g9>*zu6-'
    b'Wr*>K!{aZoL|NjG`JSTI%q^!jmK4nCVr4CK!IxHVrh<qE**bO)YW=GV=??S1EwE=W<SkBdLIziDHV%FCaGx`JL=%(!_LFVH{>0NB4-'
    b'#<p4cJ>>QdHN`}zk2S@>pvy$QO!KGzH(FX9MxyCLz61BUL<WIh2B?S2?@trG&B}H(KEo*!`rwZq_(az|(=Q6bw+BS-'
    b'S1$A+cu!Ed(PhgF?p#1SsppK=Qb$m!t-K7{dD$*5FuR{?T`@v|!2ZsEBbX5jRglKk9)j**yBg8Ivt-'
    b'@sex2eUP>(xoU{adg<7T3&!ZiyB5mUA3{PrYpqHmOdF;qKO>0_M_F?;fSy#@8Ufuhkk<tkek1`A4|I7?7|!YZoBuVy-'
    b'!zL3r5Idcnn2VtvL;U??zh7ldhd!hQplrYsTbF*^a|GU8jyjq;sH6$Q+T$eH0xmX&B|t^(!&hNWm~s)ZxFM!IL%29=rroX&niGo}sSE>LY^N(M'
    b'!xOs6@fyTT_qx%#5i;sq7V*}Hzwy4`+IiQMU|PY`kWm4;GrVu~{01e@PUfoMo)x*?KPIX&M0xnA9Sr$H!Rv^lI{io}O~oB;(B$K8kXe()1#?DS'
    b'HbUrS{kqsH<@8k2}*{BvbB7P5n-t4Zq0Jm~y-'
    b'mqFRGj1s;Ci_JVU?#H@*ZtyI8zD)iTOeBztDEj<(3}EpQWM%+4Dp)L%gW)Sg3LEvDY7zWq49V~jE=Q)|qzkq?<vs#t%ejVagD_Ke^w^9Nyj4Z$'
    b'#EYBjQ)A*DbS?kCBaI%fvJlL-CRaB6gD5}7g*uG7N)!G7l=1|&CqsR!H@Usrb1rD27a$2qN6<TkoZ@W_eU~{29bZ)vG|-'
    b'{F{={SFfM*X1<(Lg<Qo7HDFKm=8to-#6I5qt|MWgRiEq7}q*ugFr>u2dAd)WNSa?rR`@yx!nat=+K15wB%Kfh>1-'
    b'_`aP{Z^*J)z{NR@<EirL^V<59kmQ6lEdmB(&&vw`>5IVv1Rk=_UO~};(N+#dv_aWxMb4Ih~@jn<IfhD4Y)IG%#utJtvt7tPx0!~BdkkXiI^_ZF'
    b'5)e5lf$nYZ!{!jaosJ;n4^ne+8VQ#)i{a9Pnhn6gS*?%lF-Ua%*OtWZFQHRRtX!B@`{!IrtE9y?R8QS$5c6yn#<q=mb%kU96?lZRR!R#Ccv>Fu'
    b'|0o}1JN{-'
    b'eSaG^q#R~k&ZNr)p6Td=bK*02`%tT{SpRK~*v4FCd_A@6PqNY4H{8@ZW7fPEI)j1G)kQinZ?52&9m~#r;s={q<Hh!KS8f=jpH@V>;WGPKT)F9Q'
    b'y+n__>4t*8$TMKTEk}5A_x|?9Cop&jB~VHCP-r<|PPbRog=pG#?irf6M%S%5@hDM24=p-'
    b'hOl~?H;RJAgf@=&Ou{SBp=1>%3o2Gr45d|A(WYFl#8j4<8J}=|gJ0$nw-bzO(^|k+m6Y6!|?~s>*@cO?W7dIaXW4sI))r`g$!r}WhD~Ymth&E7'
    b'cdze13=+2sW?9oXWD^N1~)b$%B?v`V)Y<TkJQCnfj%<o)6!Z|tI11NMQ?BIx_5Qu&EjFhVrShA-TBc_0ZN73JGCKVJ1+AAJ7Fx*37pfrJ-'
    b'*UQ$VI|}#7v)f8CfvUzymccoLG_^-'
    b'9>kNsaF(Yza(5V`2(cblmG*q*$*G`L2RW}Tl2v!{JpGKz^D{!`())O&&s1dtS#5qy&#(i9krNVA51L!cMhZVUg$+X%}jxYDM@vIBZ(3{S&3Yk7'
    b'I$WOgt{0Glgo2e*7XZDB)88(l>A+JRx#C$5D45yqwstyLg8*=sB&T-?H>v`<>yRH2)!sIX&l4AnS+I#Ti5i%oz@2y5ksut7#3?-'
    b'g~Mf033TOb2iKfr|gl>VAM)d-JKb89yPBC+8-'
    b'My;fy^Ke#g`onVbt9PGCU{A}I(|!#+3;t}=;vk%l2r$>l+se;WDg*LKJ~^>rFEx8Rp8d7|v*H=E^qP(SYCi^=X5>bI9(uOr>WZbsnnO8G+-'
    b'zmW?=Ozw0)O{$Fm*Z=5&e;Bi0ae9+d1+oKDfF84vl4uM8jd$Ov&{1V`TLLtub?9ET74y((1%dMY#lJAFcd?BM_3|(PisZyw|uvBeM<lt$T!_*1'
    b'JnO<{cv18^6=i1&(e~&{$eRv74+<0R&x*BAzAMBX5l5z~-#?0n?bb_1X!c8Hu=`Z#)G-'
    b'tjv&Y8f7PJnkBV;xi+cT4G)aO?qRE*hu1&a){Q`<5!NVaody$dLtjr&EpxK58C835p+Wo1%--'
    b'r?E2@Tv{%e1$cpCA1D;TIGkXeKUe8VNzqX&eBC0$K%6S~0;;pdk%0_G-#$2q|uR-7!s0IB>)6my=-'
    b'EH>N>O;UGC`)~EzAwE|`R^TTOKcP<kR%?Z_F=__*10Wowdv!?RiVZdu1;<1OtRm(iq$c>I;)2!ic2{4PXvGU!W(b&q3^WaJjVPN)W!;w7$>4)8'
    b'?T0%zC!JqWl7PNb80+~51zBQvm1#YcMU%^Ld%^y>Rsb6Zz0DG32M;+Ie8dDNw9nqN7ep|$ZvuYK++j5QoalmZ>$qJ3)%vj(_YI65xf9sRFrn=g'
    b'+LP7ue!l-'
    b'bKyW9{R#dx~VIi4H1Ao*sjNE}sL%bxA?xD2LSJV$N{1EaCY?F(ZiDu<53_w4{EgbA6mqU&75I+pDZnMbklB<i<O@X?>HqVNV?{Xct2S)0sUAHE'
    b'HB+I?}>(?6A2SAUtUV4ru9DP*9G~MV1qqwpCtM&*_;L*RpTkYd!l0w`&tGZb`W_+0h!^1;s#8JS(1$ZTfasi}sASwZe^Bekt?z0F;;cMgEzVo2'
    b'NxMrA^@$SBSZ@VVfL~CJG!{9`lcX{pwa-)SwQeDS)Prh5aBk}Oi-c<r{w4rp9_acG;b?3J0C9D=|WY~Y(sO5)egSr;)W-'
    b'>$UgCauy5f?kU7XP$jFOO2_>o|Nz3AZ&^%o5pT7BRX<l;=dpv^e6bX<QxUVAD^+N6WRu9(+Kjo&VHz?`pH?#RE?39-OQ#eixtb(f}C(-'
    b'Tyewok5Fou!geUSne}zw!;{!QSAp{Xi~Hv@TJ1)$yYw2`y)+5({R3?%<&HHv3*Rx-'
    b'#6o|RZt%pJOr8RaR&0!Xq>#a%JfL*I6xIVW%c1_uH{7RCj7V<(S;})HGtGB1z^UM9T$b?dpPV0UdfQDL5MTS#PEG@XbxB|TVTeCEb(rSxWM@Rv'
    b'wwEU)hY#s6#NB(1Sc2@L&L9lKjWaMoZE-'
    b'1Wj@B;Ubn{m0C*?h6*pvTAxXN+Z3|tEi2JB0*hx=th<Y+LhEDo^G~fdFKvdqUX0KNHe^eGwTS?ht+fMWRqV0sH#cxZSAS9QO`6`IW$2^mz;?@6'
    b'q;*Is&Xx<{$RVN~ps{{9LVRi!84uDx#FBXc!K0ks6Rx$O#mTWN#yYI&ogla`;3Ev!*$km>9^RZ|I%K3N_T2J@{`ZMFMJCYN*x=!j68vIjKhItB'
    b'oZWiYvub2OgC`PQ?kDf5?K(#I@SkGW1tErM8$qP~7WLSJP(K+A$5IYlzsRlV6!Is!O*hh)t*AR^p%G5<>c)W57@I!QAr2|q1p7AEto2EOlw@O3'
    b'K@@(Dy@xYHsxSr_qET|I4kaN_Psh36H48Es60`UuEi^%9qPXwZ1-9}&M0DDKeg14r0p-'
    b'eKaV$hw0GN%dJrW!oPzqI&;RV#`Kl)UP`RL+R)1}5J?;Q?}%{W`1yk+$Tq-xy9)sa@Vp8ywnZnH7vSEfzsDLTYWD>Hru?i6iNP(n3H>Og#Mq#0'
    b'~!(CazwHX>_g9@m>=+oXajA?f7JcDk2QFg>uR7Q-3LgIYST<#-H@9w(H6*<K<<S-V~Fbr|@%F`YZ2G+z|U3QE-Lx+Rs|n0XbeY$bO=;EA4YT)o'
    b'oa@W@7mLTf1Ai^~~Absz$tb$k=?*0AC^_D$7g}eioqSDBjA+k?J_^{y<Tofm7*&f$2AF?0E{v>gjmspM_nxgHxJ`1kDx9A;71?HE*nP&QBT+k)'
    b'fTbMljPecK)WSmxIy}!YEVWPblliZ=<rg$gVgCQrCwP$RyLq07$k<{P!lR<-'
    b'%NZ$I*wK<4<>584_p2JL|WsF%)@<d<SB)a@ZlDvuuoVzt^%n{gA5pXV{Semf-P{rR-Owt7C0jtDE2)^*9>6s%t@noSOBpD96K$^Y3IFL7*n*!@'
    b'jj+NnHrU{~cWc2-e1H39Ugx_>D2nyks%!L*Y)I?_Za71+2n`{4UC4Z8lH?%9L%oz(r9tStmG%QnM`jy>5~-'
    b'(hiEr@q)vE%mq0`ZXOGtNF9n**KC;>y?{-o(8!>v<1Us^vBu6u2TmsK)$v-4XQq0?*5y-'
    b'$r1k)LUwsG{9t!9(%y?r$YnMg?9c)WcVrmS8dWx*{^$ZBfgIlZE@l_yC31(9@tAeoDwS9x_1h$;-'
    b')cMk(g^C9Y%e2pUINDvnJoyX%5$AuzHDdFuhNngSE0n;R@RM!$8Y#kea91*Wz~f4oJ;%DkrdOpF?Sb3F;lsB{^b@~(qtQu@CgW3cpo$#SOO;QZ'
    b'bGf2An=1grI+~h#r$g$@jVSB!L^Z1dl+Tg(cx(KKyLD3%e$^aZ@)}jCGcfn7cE!o7=a}M@*(K5c31k8XCuhXnr}+ERcyeFqy7HBRA+FI$%dsGr'
    b'yLaYXcB8aV!87<ScA|wCrY3zM9`P4gw_-YKh4zq5ZJTPG<s5T$_eJXywFG2DKh)%Czif+I?yoLN841rpLBo%dZ?~Ij56|Me-'
    b'?V>_>O6G31}WPNUZuH+U0AwuOtP^GJv)(d$%Qe$H7xyp$`o%Gb!hqYtlSHJ&m%9;>9uFL4rcJ=-'
    b'NESME10IxixH8sk20{qPH6l(zXEGjri|0)8T*XyWASAo^8I?Q#Ijrp5m|5kLEDed>J0sA%2m=mzFv6uMvmKQw^#Re>0h?Atjk1$3GqGkBaHj_?'
    b'Rokgd=MfL=bxia42>D(vt~qNmaU$gr?BT>4UW)CP9u|l9<Y#EErt7n;uerFOK;4`FE^U>1Dl69;yGd*RP{ZX<*XPD1<wm%A|&$hgxfdtT)lK4l'
    b'G^^{&ug!fe^IE))EJO{3i%MA1EP<Ul8rJ%kbvKAW!{;rOc|i|aln$5SHL3&K?|Dg9I)YEZFlpB=L_3lxb&Cs5f_kuf|`Z5ndFB^R}cz(OFjl%f'
    b'^x|<JaQWc_tT-'
    b'%oqHXAKFiMZzv>L#1}@(Y+%wd@>{W7SEBPnnv)$4wJrEMDUdCH{K6M5PAeWP3arITV=e85dUk{IPOrxTc6;GCtKDGhd5@$82*9rv*hVV2K-'
    b'%P~xNoTaz{>F+`%`;Zj!si3ZvfYF^YND2NWYr{wH*?A91@*91^L5o3iHin3mUQhWr1n72*?quL<nTW~=5}wpve#%-'
    b'5b%Ga2?eB)e7@~Jd&2;Zhs&bOeltl38FHh8pJjMtzus2zpXrS^0wi3U%cY~>`%BcDQ<W(j-'
    b'CV&uLiaA%P(^#c9}<k_6NyTBrGa?I9Rwy}3Z~V((1Xn}+kQEJ9jr6~mAMEfr#NmmP$}#Ltbh9j>@pky?VRp1Xw6~2z!p?G(hL-RS2|Atvz~I`N'
    b'4rfu8CbeLg;f6~1mA*W)r80`K5I*HcQ^j8xcZV0RtQ6oiMPp<XoTVvg17X7$aV6OtXe)1bR4spjS1Ez7F;v2{Jh1U@J4gA9x8ZlMBirM%_!HTf'
    b'!WJ%DhtDW>EdOUSkM=|3;ofV6jVXIg;%r(^Uw-6vg|%Re1)wCX>)*MoS?IzTGVcf$WCD_#YF<__-09-'
    b'KHw9kcU$&pT<NwCe4)uIz&fg5j!dA2>8`1`RvKDGk$0-XiQ*&5aP0z93l#2YF5qLex{4-D3Hl)xYO#dJ{LB?+$U)_aG})<#jk5;-'
    b'<!yKDqV2}vAUrUwIa`ZHvXv0xRHr7f!&lQGE;#P1l7N+22<(y%-'
    b'grygK9Q<X`GmGf8a(jpSiRBOv8<SRxwhd0PXO6QsClJQOg$K{3)sL)=ux;K{Zr^K5F%Gkq2;Std*oZfuu^g|hm=?#XUZf~6G}0BlWv1mUtW=9j'
    b'VJD=1f-CSv!o6<_GiGSIacmCbfOTJp9Id!Ar3WwN{RTj9K(je1H1NOea>~h+zEqYXIVR=-AdexGVj~}lwR9qEE8rQ+IXi#R(0W-'
    b'_wNLlnhadR%B|=9(O0GIJ9rP7U=hyC>c?8upgVIH1N7JEn%TdZGTgeOP?jzgqpF+E+W!YAuAK*v^PM`@dwrFGNdL`42)j`GShqiPjl)~<fNlY1'
    b'PDP$%`&iqC^O2sEx2D27C%`f^AtdgG)ZNa$IaAs0JuT769+<ohJt|^{)N~Ud`)+eymFfg@HgSg*_twy=U)`I+D8M5c^q!F-'
    b'rd9Wl>=Kr5tdMvxeV+Ty{1VSl#nX9dE2Tm8(w4#5ppY<7-'
    b'QviKngdZd%yfa;UyxmPT1Cf+f`o_Z)By07DT!0vo3N+A<t4bqKx;xFH(Kivh1vcDMT3(lWMaX^X5bz_2r?iVo3$QSZIWj)ak)&LF$pDeb}A&CI'
    b'|)*9G_&WSDMYYiJRDLT8qJWZgC68w1>PHoT(OgVF_;SpMp-yJuRC>oh7?anL)vB-aWgw>bjOY)Ulvwd)2#~>eqMMC2k?vISl09t@I#L-'
    b'G1#4{IcPVit5kWxOF8-'
    b'TEptF?K7RJl;WJaT_Ox#~k(ItY<SCYBRzy!Pw~eskQ)@=8z)h6i%8qGUbgirEj#nq4S?yrWcjRr4)RN2gQE^cubWIfFw?syFp?cA&@$yO&GS;o'
    b'ERC~aNzca&0!C46>TGUbsTuE?#?4PempGFIIUe{<wCTe}h+UQ4EfJQ2@r-5MKl&^^lf-mjpxr9AVj3dXdMs(=S_Qfl6UH)h6pRFh(kBmKj<S_x'
    b'|5+9b9Vce9)FRbbVmn;WP>I?4#9`i>^XLPpf2}WJU$XiG~LkCl>f9#q*+c}+S-+#XTRP4vB&rbL|v(mf9(KJ1Fa^$l;n-'
    b'!M&!{NJAL_kLr98DAy5G<R2K5O;3paGsuWr+q{qui~mBVW5WvZic?N9;cz*M%h}lu?Vx?0Pr~^5;`l-'
    b'3Wejh;>V|0biBu3+biWu=*g_W1j+rb&^5u8MTZ1Wn0XG!3}mbX(2kNHJ^&=5`_xR*4n<!Z@y_hYrenQgF#CzKwi(DZFihUj$bC_(O;g}W4ha?R'
    b'>}MTO#;3zo0oXowuXrG!pqbh8GZ_e8Lv1g`jHEowCBvm8<jgOu8njes>&k<hoAQmbSqzgO%@I(s45Vf$buvedrDPbwIS^Gya)%NwmbHJ;=gytF'
    b'mjjwTfRf^0;auAIPHY!zS)q!Jvg1K^CufQBjg3b!(ipfkQW`AM*F?l)Kw4l42tP*yEzP5KwjB1fomw%F(rTsKw0yxb_h(p3kM{G$ztKB2qDPU6'
    b'Ub(7i?gBL<R%^YsXAq)sh958m+1$B+^2!(Y|c_#o3~56?Du1j(H}WX$NI@4a)xgEb%^1u@pE&N8pi%*gGH8CccJT~g>0Mo^P|xPlR4fMT{tx#+'
    b'3q>sUF=mOO1XGveZcvo88c71%+=Cl>{Vk#!YZDz`>K`+XRa-'
    b'V`)6YuJJ&8AWCX5Ljy;&^7i?iZqE{XEQ|PYtNjOVUltDT@Z(z8gs<K{{)5jatAFXPUMy2sf-'
    b')yrR*3SEvd%gSk#SRshjTAtRW95Y&6AF0vi{Nlu@RiXOo&5k^aaO<1t2ZZ$wrl#!9m~2`nB7+qA^3yakEsj-sX?OrBig5F*Je+pB=~t=1IaFZY'
    b'0HrG)wB6f8~O|v^?^`MBVLV;vOy|PB;$7aMCDDXB?0BX%OzD(6)~OqbbwdKADr7@`9>^U=OMS(Vz3C5_^^~W`@t#tA*m+Tg^wnLZz(#p7bd!ke'
    b'0wY}F}U=Txcoid2#g~gI`{njq2JM%fR`YVhkW+u(iqy((iaK3PElu^&W@u95NG1~6m50_0+;2`)TL|C8d8GE(Dt@zhxysb`kJ=+5Km11OYT1Hu'
    b'=_Q=9$QgPfLm=e(65tpb}VcqKsrW%ertdk;4=G@V~^?po#=MDmaKUA{{4PI_JipogkOnUiIy}Fu{-YO5e=V!E6p}=NjZoQWHh&fc+M9e_F~-'
    b'vS-'
    b'!xyz~@J7JOkK4ogiSPSMFLqJi|8Q()HF<#(C_H`_nvsDiCA3S=N)x3`r3WMEu<6U|W0hb+3g1URls!<m9P@=j8l}x+m!RPf1vvEv$!BPY@|oF{'
    b'5V;I8oMju(eY4yvm(k_8H45wYhN7udvgxCl?Ut?t+s0Tx1^HSXZs>%u=OUpX9>%lhUb41xsIOC3yL=++F}bT^R#HzWl~A9};(S?zV2?2wPT)Te'
    b'eEd$rf3YEgFXF8S|(i<^VWgIJwPIgGN)qCFt!&1g|aKA*=1;2%Aok@Pv<k3xg{G{q;ED0&+VxPJv{sM6{?-'
    b'MEP}Ls5xa#vV<*+;tpb(jD&R+)yQ#6Hwc|#jmITkPyj*e#<5LDmTI61Djbuk+&B5bNS+|NuSAco-wSlve}rquWMJiOp)}nMoC{6Vq}|cBBSSc`'
    b'p@;5XS>9b`;UTV-J}{9VtVS{re*qdoL1*!q&Q``hz*cRcTfP5mN_XZdhSyrKj;{H4(r6#lO~<OytwVg&)}qqCbxI$1sd4g7<^r1)Q-'
    b'm}?Qsm{DGna&{bZe`{!eCX%uYq1BPWqXdRJy#ruk9A|8N}J3#*iQ!M-~o~Tt-'
    b'|o_EE5U&h;10P*LYDV43yB*=J7cM#ygp)A4*{&bTRdD0s4@(_b{;G>F(d_gXLH&s#=|om&W~dQGaATCI<y{vP^Ct4^h_gbmzqJOg$UFmUjLX)!'
    b'(4E10>R8_Gq5o1q40CTwdLGnqBE+*ne!co6xH(DSPly3l$wd)=K9GB`G}v2f5Ibdv$e2D85*4qYP`%{wS2!yQkT6lV8!j1T?*8<_?q^M!inh$l'
    b'+7q$);$3-'
    b'_z3Im2Wf7`!R=hB%aajq83gh^T47VidS23rpdeQTkdn+C3M`=*jX>){}Z@c>HoKg!)Z_sBk!|vGGsGhCD8>ZrLs+=q7VgWxJPcM_`kSq~cm-'
    b'N;{+EAQm6u0uD%11qV+S`42G~Y?X6^Rms*bDkYm*sgP~k^LJK-Y33Q-'
    b'hJYOwn@j`k?_F7)h>rs1{Ej=C=>R^P(X`k7+XstHW*9dvbj?t>V=3C6wIycVWDoc_<YV<u66KpB&4%at3lF_A;W*gx9lASWyUv*G6Z{QI0SW6s'
    b'o&eL=)|4lzQv(%~_{wv~0J(i|@xNO2`uS@Lt0iU4feT$kg8J^L#LB$Evd%eyf6?6$fMwxTktX0rUqV2>fhs?9lwWp1eaVFw4wu)v47aL?!CKyn'
    b'nDJwusdy6&$Cmq?c4*i7V^%Yg;+g&x{UPB05DCH4Q)glVr+Bqc+{;1!4i7ZO7cJND>KqE6wO>M6A8J9_r-'
    b'u~Nq<*=nh1Z?%?1`?vA|~G@S`G40N~K46@VyermtM2I(uxn|tqT{AZuEUyvE!kx1`t=?061)$D+0gxv@9r#MI^>VA~aEAkz%S_AJk}6h-'
    b'}QZGktwRXzCgXZoHiw%Af>_X8p>SoIZXeVC0%1lRWFs#r0&<`lbL@7mUM00ZM?qXvRsW!MW8fp<ZVKUA<uGh)<z~9oCRVcXcuK>k0punYs>N+`'
    b'4<BFhtV8f^dzp-'
    b'#TervKLUDv!VxdH{VbEvy$RLE2z_W?%+xq{Y1~hznveMs<W(%DL_@q>=DYiz)qgEK8*ZDA;Dn}h+F_ds(iWw+SWYS3&J{{v02g@h%t%E*PL&91'
    b'cL<EScLG`OBGkjUcHgB4yqIE+X@sY)Jnw`z7nw2gG+H-'
    b'<+mN;uw#DY%x}#GTamrLrdfaw&@S5G1Hp}I9SNj)*bAT(fjiZ>Y7{x~My|Y4muaK4lfGg~ia&ff2Xku}PR_AZXe|w7npM2{(@`N_&GuVBY=cha'
    b'=U3|A@m}6XCS>684^1uIci3#3)crw`A48e@8c!=umSo6^$K0%V5qpZZiq$X@e5$Ln*~AbodFU$uVlVPR*y-'
    b'%6%2!;1HS~K`via*?Hb;51=*W@R<C=P;Rtd?=BT~{|$yMu9;(sd}AgW`AbdA?MbFIO%jh0{{DBOYwb~LQ$v<P+5G#JHKCa~UlgT;~nK$IZBcGy'
    b'owK$uEic6T-^QQf2yS0nk!YpMEFWk2&OX5pXfEfPb6&cjQ>rJljuS?a6;)@J;X)G|rh#f>zWtyX2(AY$Zr;&_A}<OPe_v^)fzE-'
    b'T}r&~c{nCCmRLvCm2S?{|Ind3Kldyi`ay2Na2_fexP1;4)oWFa+c3&2!6rCGS3+km}FD7;{6bJ7Ay0tH0-'
    b'8=ifX`@sI0NWgpLZwK(YIz(o%HATi(MorG}6fac)<p+jmz6*%3hBmvlT&&n-|i%ENp;pri5x#@b^Fq-nf^@4t@ogC0)ITd$$%8v2tod~3xi}o~'
    b'OQOhQ^U9Yx}LHPmR$chaMSce4oaklm`Q5@ELHPKy+9m!MTBS<9w%X<zYVEAksmZ`Je2zhyx5!$B}SX9i4N+J4FhTxwPK{02ITUM|cVibh6dllX'
    b'jhBc22WK<Y@0?!W(9~cKWH*3&^C_imN3hPAHBE0Xz{-lSLhfS!=&@}M(zRuZ(a=%-'
    b'X6M$u{qaDK{A3B1%{ms@b#HSCHbFLR=bBS%*qAwbISk@<=U-$h%WXE_dQn49E+wCBNW6j4P+m4DmM7ZVF=^l3Mrr-'
    b'{&rN+38+QsexIjSj5b3m8SG{K7qHAL)@)-rqpT;g>0vIRva(8fcTj+T4p0fQ>z|3Z+3p6Jq3-'
    b'>=V1F6SrE5eri6J3fBfn|f*&*$uGogth%okv4H`Ip1dPWb~#ga@tkthEyEnT%v)KWM==0l^3re9Vl_}vUrtS6!Y|#Wlb6NsJwIP2Rb!0%$zDgW'
    b'~0voL+naI^T_fq0rBV0>T>7xTO@X)Ax-cAlHdgshR%$gfGefYk%yT(mwMM0zp@}f0f=!*ZqsAAuiY;WV5#dPZ*oQw;;){c7{|6OCH*O`iG1nmE'
    b'a`I`L+T{Aut7pfqI8k;zww|PJ71vX{zcxy37neFBI@U4=SG@p(;Rh1^D0tJ9u%kn7U%7o_X4^vg;WyJlPb=8Wa8WEX{j@$C)-'
    b'QZ^!Of0mkvq<L0p11ve<tgfJNa6DCrp-'
    b'>`kJD8gk5cTiBk?fVP<MMxd;28Z1<CT(}7w6WuarAw~eI$*lyGVn72~hUD}NgGE9p&dX*KjD)0%g=r`IA@9FyXGyvB|F1yPK3FQ{?+JJs1y$qD'
    b'8X6etB4qQI`UOUx*?4f+lI323we`FESF&vE6D`%WOlO_4I(g~X0DXfgyu0!6>pa0h?%Y4XJ~ozzp|Epl%0GyrGqs1lJ?g{a<1xc16UqOp^xm_u'
    b'cDcrXk37|x%YYJdiqsb!{)a|Lu!rv+$PcmH*Y5+QcoVPo!8&+19g8#fWPW-'
    b'>1;Dgeaf+(<gBo>OeK}JoWZkenEMrK}6H9)6mNfWRvE7zoz?`blGv5?Hk{v`5cU?T|81Y`N%&vOn7M#BPMp<KLE2~bfl)0`vAj8-'
    b'Kz~UrZBY!7mlz6G;CW2ArTiKY_>ea{({sanObWVG@jRJ>PtZY2qQc}vcp~jwTIu4E@Q838*$cWl)s6zdoF1dkKcGUDzpzUbbjz|5e&5@g*!E%r'
    b'IHgA=TwItQ{y~^yA7>rD_g2XW+W^%<B(U!vxS8-iRhpt<4!rxL90o#wa-'
    b'DdK?0D5_fhDO*|F2E16ZNoU1&{0`S$J{c>5uYj?27=Rjj{yrfuocDVKZouEP)gS4xw+;KV-ETjKr>9vajogn`zDLd#&L(7QjuB5Xf-'
    b'D%{!L`xOO`GDND8WVtH}g6FI0bVb&(duSwyi-o<V@_B<i+g)_%Hj&G{C(pn-C%2PgE^2}y!|>~jQ4ADvYBr7G^58=5Fjeuj-'
    b'u3&pF}>Wj}5^mmf?!u{@&Cf3iWkO3~ZgBa+NZ&4P^`>bWL8l=O7;7#pP{y<HBb)DBSu{e(QgX48B{6#6)F^}eYYGB%M>FVl~)1IEs@^F_I+b_J'
    b'})2aq(3U~j-U)&GhgW{=^l2%Tljc2gPm6`y#LQhU5sXlJ~VWuDcKZt{YkHN*)|J?h72dwyJc~ws;(wa9KmbeV&u_lN78)jkxI+4_5xngO2t-'
    b'_T`U*364a*?}KuBSukS~fSj4rc3mSW?aTn71_zLZ%vX;5wQnp9_Q}#l3gt(|R6px7o=fw=QWo825F8S|Axv;QIPNS-'
    b'4TnP96{RVsjQQ#)&xOzCtabU%sv2GL>SP7qsb4Db)cOj>G3J;jh1dt5^na1{|EH<>!(;6ktv1s_U@eUyCYw9B*!*nEit(Xh*w*Fri_8y^D9Gp#'
    b'@~TqReTSWX!Iq!z>7P+*#>-<>x)TIRGwJAxcWXg4{pZyCpp2c4kj+1WD$|9h$-'
    b'?ua7g2v1G?iaES0FQi4R2@d(y;boGa!_WeL6eswIL$wB7cuB;)h9@miI77EwT`f$k;Y`fSzleK4~4sa#*vSabs9V1<uXqN8%3z5{f;r$VtLVGG'
    b'8YbOcVE!A7}3*<t~oZkTtptTv1>X!BzMKy8mF{Q~P&CmPGolyQnwIi5+M9uE|>~Z1ekdge^?8YaGm@mA~7F@VJgnMip$zQAbj97lpm^3)$pl*D'
    b'iaHI|{xc;jQL8+nM1TraB_0f+eHk>$$*DL5OQ^!~pS8|i?a%-w;5dFe<c|A#*|Lk7{FsbemDw%hv1ai;0-'
    b'cOO$#Z~|77ciR|3ekB0B6I&%=s__CP8wx$C2R%FbTXX9gu=w}%c?R*h-'
    b'?}YnK`BrYS6IpMK@(R|DMnPn#X!MQ!MIo#O>W<Xo8=1N(VAF$lY1&ZpeY)kw@N(2%R}*Kk)pZF5;37MTY!ydkCYp`&pW#b!_yikqOsudGldZwe'
    b'?fj7Knq8rT7bJdSKf}0@ks#Mdw*|hBwctc#MPd-'
    b'=l`~yVDO^xls?2eUuhCoG7ZSx$*Eql+Fx}rMYb9@WVG!YVwH|j<skCI1_=9(Tr?$wJ2c}(b5@L_Bve(*a?xG#UP)CIc3OKjn+Y50-'
    b'g2H^C_Ak>bN6L0Mz6?ogyixS6D~KIT5#>q2tY**3eJki6^NU+|yYuwMwu;;JcgAI39EK)vM)WQX$kLKgsBKC-'
    b'6s^@dcl6?nOM?#e&S_7h|l^6D_ckvl0&&F&3$9q*ekWLVrHJp>yQbk!akC4Y!}g86`no0v_E8<_yMsZ1Uj>CT{}wh2H2^2u=kK74uQh2Gm(zQ6'
    b'xZg4xz_#$9|W_tXyu8nPo}zb4LJ}EnTLJkPIw~&v;KS4~COcVks_R`f!M5>)KI$V0QCD*i=0!A&xttX{hqpTFF)8=bakSHkK$(&)%d3Ie-'
    b'*cuPu2M`SEb}L+8u$CEXWwybQ)(FJ>cQl=Bqge{MJa($F+0^G&>?T3ka={e-'
    b'b&a>B=Mx)keq&hXg;Vr6=SDXt?5ec_vy>d$D&$shinr!v{;UsvX7AYi_?|3@gRrv>e!mryS!(}p&A^St}XdiB*7pk~VUN^oeUNo-AfVGjC-'
    b'8i)R_F$uBLg8rRSWNFC`rTt`y8a3>y=zJ{C*G#&?j@A-'
    b's8)u6KozS?_|N3rRqBF;BKz_#tP~%tfjE@8vkmRKE%fULKY9`KnR&jhYuUI4)!!Id^h4eqHvOW3_116>&&CRDH|GqE#W+|>eXbr4_cyiYwM2M#'
    b'j8a%~E$r8+i`$_lHHZD!F%^Sr;Sru#rUcz4FQflDP_A=cGH>IL@47$U+`+2;_zCdFD?+7k?F{L+osSg&h;F!<%*VTRakWRhY%pL31N9SyY3P5N'
    b'-Z%+Kd5m^Z6_1t9dT8CN2!8+pvb|X!Fu;8`myJyGT5FP(@waC&tGgS!#1vi!BP|-'
    b'DUx$eO|1E(pG&Dgb1fj8PLBD|u@EKZV+hzpe{q|3o$pOi%OeImn_{AL>lD6L<XXeYwY(mz*(<bO!9B1avA)N503v1t&?-'
    b'8ps!V(dr?r^z~5_bhj;SELch>}SBrHT@vFkA8x5kVaGX;I@`tuFQynTW2vcC`skhl)=isI#E5I**(IbnD>M<wbbbiETgbSfz#w-'
    b'N&+{)pY+}NkhvTXU6xjP9=Pj{JYRk9ZB|tTG@qnaNT<*=Y#NRtTD0Oq{Z;4a^TkacPdqlt(?|Y$5^iy885AKvy2K%VB$-'
    b'1xJFqRS3&WNi8*q9I%3i;uW5rzKkmF>EuwL^Z7*vW0E}b<W;n&(PntUT|6Xvn|y2X;PN#YLl*<>V9*y{geWsm4!#@}}U{8Ux?4PV~);ZQSu!6d'
    b'{dXh)+e(QF(I1<dM17FpufDz|Ko{>2$?D)JkpmhKc;nw8B(hG-|*uiPBY--E1{_`}+30tmk5W(83M?G}jO7|P8ugp-'
    b'5EBr51j%VAcwA<W>;nu(|X9mQc2U}$7$?J~6{hQit%2i2i}j80cx4s@`UA?F>*9o|vn$w7oar<GMiVwO26QcR@EPcDe8*)31fCA)cW{qS`PGG!'
    b'Y)=8eYb$gyTDvsmxXxH!)8fQ?z#?nBgkSNTW;tw=KlDNrcG4ScQ!ItXo*L%k4xNrh5O0t}h<Q#QI7T+Brfx@JyhrdZzNejKq&!%@y^@yxMMcbO'
    b'ju9R^t33w|BQjW^<R=9@7|v+&%cy!IQHi@5{XL!v@^Ncs1YpQaVfZpjO>15#>b5URSgCw&&$XuH%hy%e)t0U(F=WZix$Aa{vSv9s)ro>c&~cYc'
    b'n`VA*&(b|UK+a1?NV0u;p(@Aa}cs2zxOS&mR??s14s!k|uly#%6b0i6$pr=UH9$C6@>N&T2@KM;7xQ0*7(!lINXHU~LHW7lbpsCISbzSyvZHvW'
    b'x5tgv(xih1;y%q@G)(pEX;GffFJ()K|H83&0{s23oNUhr1?#L!`cM{^O<W%p-'
    b'fcR}eNJ5QQoUDuMbO_Xr(YwlFkeMMLLX{E&K>+eX=@3T~MBNqIJ7?)iyOi_tub^@TV5q0kbK0GH1Q<<%dg$~-'
    b'n@a}zI5FQM2A3BJ<n`R^#=VodCUH{%QQk+V_Xfcf*s^XBaN7Cmg&T)VxG_5Q4ZgmSnL4#vmi-kwWVwQcB{y|%|EC4&g#*oADX7Z6Lva0J3Bgh@'
    b'$dVEMtq<kjeH;z`Q^>|d5s%#FGq`N8H=%27%w#?#hF*q_nb37c%r1pNSZ1=Mhl~liNBs{#jm?Y`V?G<jIXpy8hNyxYp)Vtk3`*A+W`TW?QU>_|'
    b'ipA=|S0x3Hg%9A*r`iB7%GbQZL%p@QJpnr!+@9V<^#W2g#$_fZ(-'
    b';N&J9c>~4ywGdmf(q(}e<N#n9ADw0EPuG!kI&wqkDE4E`rOr^a?ibDG4M~A-'
    b'L2o5#w>aDx<X}}o6u~b+a=90RV8%dHe`5EnN5IiJEPUla2BG^OKyb>VmCqBU?RaSe}QE|q%DW?N^;wcsNHXi08sW}DbxPDCEXw>WFAQd#atcDr'
    b'xoJ4pl{Wq9derZPePDi%=v55yz=J|AM!vaR9klIHZly0Wu@2>3AoOMxa<Ki1q%jpz*D}4rqPvtJcqeqUZ4a7hUApVf$Vs}J*t%O?wWFLO)x-'
    b'(UI;l%B7i*%TMea-mf1$Gletq&dA3}fh>wlgGemRDLD)(=n4jsDTa`r8HO_(3$at{cvkq{}Zva7w@t|ECszWcA{z~Int`pGDe(UidqrG#T>c>u'
    b'PdzVRVK%aYz(I2BBvDLXNEfvExD;}jN$)lZZxxp6)szp#91m-'
    b'rDFZ83(l+kdcZzCK=_Jo`^`R?rl^)|MZrMF4dWW~AT3aZQBV|Pz|s#KHZkJXxv2giFL#>6_pYS?BiZc)zuR2Eq+;xn-'
    b')S4^lRz5e^VwI|;cwEoh1QahX;WgJy`gs`$m%UzeE`&$p>^+8@0@f$}p;CE{&GCPFuV2wpL#Q4_Uh!Y0?MKAcsET}I9aBIj3Ox+n`0f=ay!dv^'
    b'q3URCl-'
    b')INhE{QfQeJ3ld40_CNH*?;+k3&JW3vyCZn6uwMdUx(HPFvsj8u7Z%ZM~9yNr(<H_E3mZ1*@(=!A+x<3*De^#!&Oyv$U}j%aa;Ab>NbfQ;H8|#'
    b'^Q85wYo46YW8g~jK}p(4nvxc4R^ca1k`s40!bKMHq<zX;=WC`2JrUI#%?@COGRdnlY?^GU8?L9n9wAqYhl+^)?n)HdRrn%ygx)kpB5L3z!KCnb'
    b'xt1kqRCx!&rg(S$UEgUUCsuxaw6>7wzEuBPE})_t@#Ro$QFd!s>Nu}lU4F*_d*(Y`^xd02Jki;Qe$BGne|bKR_H8g`UmWUyC2B!hSCke_^J-'
    b'_Qpb@p!p!)z2~he<<y-%YemO*o3eJtQQP4xL5vwM8o1C$KYGThA$`I^Z;HEIoK#$<3-k;q54UE-yoS`6Es9Z<>yj{CA68?&^Xc4m2qpeq=(h|O'
    b'|djnZuh&oKd$@CVcUv_X!QPb(ocoxdewD<J^K2U1xp5BdNu*=Hnx61gU)=l;nLAe8_EnP#mNbUCW!KWYQ!{dy>GtZN-bSuz3{-'
    b'%M9+D4pXGFKsv1!uBd_uW*IYS8JY6;gnnp2E+pzrgWhPx>FGqkMA2Js*Q8S}FF)--n+gv6#_Y(|(vnlavsBoB8mKq_+S`NF{`|-'
    b'oOA`C|#f$L)|HK6+A&Mg<HI$O7<c-HOI23y%52eCNpy0Lq|!O-fQMXY^+rrT}7`RR>gOaUP><-'
    b'MxS*8k%MCNwUvg*2Pw>^YSQP2PFdyYIEsl<@gq>Q?EkuH<!bFYNGXREt09oI<?_tbv-'
    b'ZqbQyx5_5A|$e4r$H+l0!V&a?N$L;hk*xj{P1TXC~DR-LP)C(5GO5bk|To2F?BqBY?;pC|~WAy~cfyrq<3P8sXsZ(gx@49yT3KfHo31lkI`)7}'
    b'WXxT$(LCL1BJCPWN=Ek!PwF!;SlpW!aPk0I_{lTY|xCMf3*2Ro+&94aDq|00i*z+<k<Ql0OW-TqYis&hVp^qAKfqU5i;wVtrVqROOpQk9bn~&j'
    b'V!zpwCnZ@lBRj7&TTwwC6m(b)aP}imT;TZ|lf!4P_xH!5a{thT+-'
    b'XA$`bce6D|t)o%$Aw9j<|2U!aaqu%E0=JBZjl=UZLDH^q(wR*>V;dI!c#S=X4+0Xm&v>*`zqPqrX7+Ih&aKjF8G1+Ev`6<P~947u==IKhJaG$>'
    b'IlG|mv_Ghc3RsoK|C`6S<9R(?e?uAO@ZFKP;w!QGI7lk@1a}TwgDzss+LXhEMnbaI|d6tp_m_4L+Z$mbgC~s6j4B&v}XU@k0S<FjCn${3dPA+R'
    b'b$~AFnM8|Yk$WjB6RUzfUa--Eg;&CD6(rkb$wx*wt;A<HRh{nUQT(~gcdU-'
    b'k&I+GxC7BkN)%d!XiMdNZ?oz`*wRiyT4IPT533B<`(JwI>cWsa5C92~kj(iqIYSP0J%H@Gu^<)&`{j@~MPjykbwtY!`Y{VvN=Z~}6P&*(5s;qx'
    b't@@4tph>sZbzxF@~Qb0Px(Qy(tfXx)`P0bk)>Scx<>zyzAZ&6|7(%MKl_w3_X%`T28eXVI;&9qEZJX8-}R#M*}JW{{E-'
    b'`!lE<7Y~^zLR^UEC*d`&8-'
    b'xKE54F>mhNtRRmpjE)+Jn($#+S9+%vF=w$Rp~TqKxb(nSi(68!|9=>m$t5cbYL|h2*cD%I4}N3XcAsM>3SvSeen;29WhwHT9|XppCZ#VVoIx_T'
    b'PqnK4~iKgeF`8uMASBLHoTZhWJQ|jJCuZ1lpStg{BUxdT;BCSJ8X(!3BDuRqWkIz7l>dCd}FrAC?Dl@Fx+ISPj!4FBUD>0JmIKYuoj#;>}kY=K'
    b'n**alArI?ljFLEHEcXxb#P(l&Y#8FIWbDc;Q9$7v48KiJx*#*GjNVEv68>To^XtYl}%cOEFksBw&&xj+T_+x?zIC$_1OQ9WUD@vb{y6LGTn#Kw'
    b'(|MIZX?;PR<=DFaUlSUeGmZm-KY*H*aa{Oo5Hg(;UX}aaDj0!27mb<pza#{+y#$fEF-tO$(Pyc#!U}9PDe|`Mx`KWVW%KpmG@weH{<)i^veO<)'
    b'n|;k~PMwv9f%5hlVcCwrD<Zt(+=RMvgXW_OauG1t-@ok)4O2YRyD}ip919&%R~7!xoRo3DN56_a-'
    b'?J@IGSHS?@awAp|B#s~`)c3YBzJ;v!~>{oSTuquDERCZ9Jzv`xe$6-'
    b'bOZr7all+?s!#iMb3+Ns3V7d~cPS8l@!eLSdU+Qd;l+F)exAr2}co|Iyyd+QM%FFlR?1H{G2XH!7GYlF=s%e>7Q;K>jEY!Uq{<i4D3mFoA+mPL'
    b'Cta!5VqasL7hvO;B(J!kV6m#$y`O0=jHaz-'
    b'7JRMosUHc#6*Zt_l;kz?8KOc|z+sJhKG>)ZTQ|z1M$<G;`kKz}~{PW9vWI>N#Gm#mLzh7yX6Yjmt(x8*#UBIe61o2ZHDDb$S(G#)F??cnr9nvA'
    b'Rz#R8ZykOv@8d%cV^(x(Xlsmu7ul(t~L<2)3=5xvaeI$&B6sFVGQVBDfD-JwK)$XHsd4qne~tD=BZhw&dfSmrM##(Zo)LHYgM1&e~A(kZc-'
    b'R>s`a=eL!}_52W6GGMlWepYhg2$82uupD5D-qFj0E>T-rz?)<jL4lB&>{^ZJPHPPbyepZX&hb!gbL9*DG^?Y2#fyh9TuL~vN<_k;v1LLIk-PDz'
    b'>nfN;y*vya>&A%$GNXPTiOC@MVtBo(HWTYqMxYxzo#lv$iX=u9)TZR`~{RE$p0F5DB$iJ{T!f(|Xr82(vMg+-'
    b's3#uV}#am&R(|ztUtRUdirwd)wbW-_${=4!_-'
    b'|YOQ7|e@v>{w+NKeEzGMquf04gQgMA~b$+_6GNNdBsKt&NNXB&i_=d2<{+CoacS!qeoSGNx)0M&%@k<gM8cAM4^P-'
    b'd=;KzQ_owANV$CTLbYfU>SfLr<?XUdhQcHn3?}O>-'
    b'u4=<Bst(VW&#hqJ<DJ>{UyzeDT&ic0=BK}NM#gUO`q)gTYIQD?2J<L2!kXg(aFJ7M+RatxzH_Ihve#wcapfzstfK|Yov1U;-8f_7I06Gs&AVQ-'
    b')|RMZA;-;;O{w_+{ADrK3f}_84Aw1EQXHrwIynBaYNFJ5ASn1<#&yHOc&Uzj*|TJaeIaRx1l;Tb4+Q+&y4wUSrmrUr-`3JCchcSCg7A-'
    b'l5dU0!C0(yj25Kk=8~VrQ3MMJCe=+m7=ot3%J28Td$2lBndoil6*%CwWOzE0wzH6UJ$3HVYX-j!7`uZt_5nFDJ8B--'
    b'!r7F7h?Wi{Wspe2DvF9}&U<6fjq-KFXEw_mGCHQ=Z5y`mHEkr<A}f?gjI%vl@KX=}#~U)EozsZr;y3bM9{zGg$3wkuBGDoBO)T{UphJI;1;g;3'
    b'ztnDjrxiP8owpX_S45EPNEZ{GZ1L9t6Gbt7q`n<_RO2#(Su2J+mG%g!knYegD+Sc(*zStG#yLJQdowh@(Ih)@m^WJnN(4eNw?0`WbN4{#6~*Z('
    b'!G`7?X~ZYRxrhy@PbHu4kvphD7Zl6Yr|%q#u7P{rTuOrh^A3{LKdx%nm!Vou75qxzaS1_nQ4a0TOI1Y+-'
    b'7w)@bWGKk7nXzG$g#fv1l=u+04^cTfc!6n`k$q|%jF1uU7k$HTb3Q|;aQhaR)ZAr1v+2Rs4@h29SqUH>-;}S?sfNr+w;8I-'
    b'tVsUO7xzsng+kBnw^kzanV1s)~LM*rR1Eukq;B7KdM;~OOg&L@1CXgt#&Vk?VK7EMFxV{&1b=|Kj36*6dU;qOs~*4PNtt^U%vx;jybjHzHH6ib'
    b'7Lms=Q?pXFg$Ob;B8gS3Juw}IlW;g3@RNzYl2qO6vLl4ziTAQLt|rhQ0@`FoKfD6%MrsVPj7l~@i@S$=zswIXi3J_l5dQ5j+L#0Vunko1f*0JQ'
    b'+k|Y2`hkw&mm*sbaiu8PqmjPb~dT}j7Y`tdB;h6U$+Bf1XsH=nEB}lnx+~B>Au6@<~WWVxvYtU-wL;ugKs<F1BRs=15)*N^PckXzB&#!#GB2|X'
    b'qi(TShusX)=_J;g5AB_d|oicTVNfw6wc@!?!S{Xf@9W;JHR*u_3*uJ?tvYgX*y#3kmaHoi2jiFC77l4O7OK6lW*t#wp@P)2$=9HPE#r6h=Q^!D'
    b'&>07k_Vi&Q{Rz?#V?RJ-}sFH>Gh5}RjS}P(X%Fx25WFRl3qfNl4-'
    b'7=_#4jqe3&R~(Sei!?7iiTmXY<29rE3Q$d+lcrBytSuNbA6%LHC>?krG%*eBn?M4}K%gP46?3H^9%q+eH=vRAJGZ`?o|KC+H)69!Kif;sx!mCd'
    b'87B%;k7G~oA7YbtQ^T^t4^2c1Vlfn+G@yez-'
    b'z`Q`W%Fv2hVHkgySHK`GN!d$q%TIB&7954y+Hmu$=G(a%OMPlhp{yklW#7cUeC)F#adW}shprx}>6CLy_2CT)LJpx|a$wn7B`#!9G7U1_8!5m0'
    b'rjtwQwT>+s9VfRk)-'
    b'^$HZEV8vUCcsq$<#+SKb_}9nw`2=CSa9+_<?der86J;w!Om{k1v!vw4VPGymH6m!X|=;`p)XKN<_f{h(GIJ+Kl_n96>LB&HO%~onz<zYQp%p<x'
    b'i95i1*O27`_g^pKuF7vk~cP*QB8prq6ob{D}&mIR_*Y0l}lqpUd2b3`7{WCEG|YF?O&Jtc+kI{Lw4X}FZT$O#C2MD*{cxvo7)KRb|-m-'
    b'@ahmPYDlgO8YNiVTvV_HCb;E2`1OZ7z0p}u>=Ydz`i|ju;?WO-FyT8&88WwP%2k5LOgyk$pZEPXtTq%dL?IR)U_2EjDwP#-'
    b'LyyOgGNaXO5P;RqX2F)i`*FyZh<cZ-'
    b'{Dcy$;gdE1He%PGt9jbv7e1J0OmxC!T6@>O#}*2;q_7A=W>w9KEvz9vIBdOPSB2rVlBoKszDA|gm9EkpM;$>Bf!4P)^HA7gINLE`2d*$L+3@v3'
    b'<;^9e97p3o_HRo5AJ7V{+Bt}*W1HB~$P>?SUZ%TBCpPJsMu4c*!Jt$h?93ouAhHsV(FH9a#(AB-eCW@t1NGtoTHr8k^Y8ji$v$ZTk$MreSlh=}'
    b'vnJU?1uK>Z@JG)L*9Bc*l%FAZbn1&D;S<Tky$L#;#H4!@e*ekizWGdi-+jqLS5INzK@>oPdADN^jCfL-'
    b';kl`{dXZ3!cOlDW2PT`FYL?aRZJLLadPYc3xVtmpMn58Y`B>Cg5x-'
    b'61Q5uP{uxk|DquPV^Xn){qr`g9H!1X(F5`z_8;5ZHZ<O}@RgK&9TMifE$!%K_;i2Pe30BRLTr%YI>+Vz95YuWSLTFsVwrTuvc$cKt>bK67$UYc'
    b'@#40@CP>oUVcPPH>tkepjq2HWp~1tL57aT}7WJ#h4fa%b>8zC)L*tT?cto(i4tr`Dr`HIk}BYg`>_HVe&Hsi=uzOXPF+RVwhsyt4sxf5SPggl8'
    b';!L*v)|At?@0`F7v7-pYa!>&X<Gt}gBn3Vhbz0X5*JJpMrM&B4q-'
    b'<QmQ#1sSNM)6(Ag6<IV;=4`7~((R2!19TRzEtuZA9CxT@Y?$>UYnpzh>|d+O5PRChGvN~<hgLe{ibTL1ufwa7wn@P(^)nX*tFi;TaYl*c)DL$Q'
    b'5B)c&wI^~3@cNGQY9pifL9KihCkG{2XShK=H>EI^+1Tc7tfSBOXmvESEq^qI1zkC}j~h<4GFNGC>DBFV5Pw2x8?6#xVm@RFPAAO}(a<oiKC}?4'
    b'@;L0kikeiRwukZ^61cCbeJM-'
    b'<J;inUUIsCQWIMCYF9z5}2D5kgO@Fn;IsO!}J%H;mrDW8HxZT_5B^Mt+*84(JETfNyiW@_2&#F#~%n^R)jMa(=rlI4JCc8KEiJp^cEf8Q#TLmC'
    b'Slyb3fAzR#&EW5ba#F#FO1z>=m)W!7@@9D5NN|Rd%Ul)WXRPMc-)R*4qJ!<^oFx_W&Gq)+ImB0_DrG>d-'
    b'!Akh=N^n}=*?hDhNd?eM@U0pjMKLcJ6WPYWI#%Mdg4NFvoN)y>$<rdZ15vcw*#YJNgf@T$eFic~t^<(uayosaS|g_>6DgHus~F6gNNs>)@`pNm'
    b'5R>!EzOD`0%eG6^Pt>Ba4x5Y=@ZRfgJaw&5j+>q_x!bX>ZWjF8Jj08c;J3RNFU~_7jY(asp-EQ@dOO=O(fU~4fV;nK%<USfR_K%o#qf%hXelTv'
    b'_&D_>(_@iT%KiMCTNz#zcF_PmB@t1AM~4|~Pau8~_JK6cllT0?-'
    b'oH<0y?_kiBykrEZS@P_%7;J8nQ{4jgPyLkWGoQ2NH{OwUppphdxEkLAqn)uz<1%*YVjKv`KKBLZETgOICud+MeOl0eoBg4{+jh#KbR;0ho~eeG'
    b'q!(N>nQH?1uvIAz6o7Ir<d$d|Gd4F#}Azs2pFn|-HslM{+5G8@ktFUX87pDLYMQh45$~9mFL&QjIe_+22Ogjb_(W<dfi3v@c|0-'
    b'6WIfnZ)YO&Gf@>i<Jb6Sj){yG<|dAN^QcPVT>q<cXJ|JM-TdfE?WO49jy?~b{FU^WuDLPH8Jg~0bvX;+>O)cALLB8Qxk8m5dK}pHfZUQPxN-'
    b'^rq52()%)1V)3uzCDOr1Wzhjm(+2YMkX4^d8oHHnDk_pUX#KxZ<T1f{7`=t@+~4#jiqfciIEX1QiSEHl~1z=A$z&*>DUn)|A`$WzS}ndLuD)X?'
    b'Z>PTU$O5o@u5r!o4&B{gg12HH`E_hzw4+MSoCUw?!eM^q4Kfi=Rnh4Q0hrP{>-T>+LpEohUdvx0y%3)zA@g0<j!$FCDka=LAy;m~ZUOu$K<cY-'
    b'C1)^ee{iuo;oI!$hgeKn5GYkskg%MB)3*}=7D7Fhf1C6h+vTRQpal&!p5(jBW{-'
    b'<FrFfS6ua7_Tj31vD%|!!<S*UNJpd9mwY+Btgn98iO9!!@ReQhJb&(kh(W>!?Yw0F7!_%cTW$Pwb!mKCurN9zzx#4!VSRsc1{~!Ha!T0eEs?2a'
    b'!XF1-TgA-r~Ta)CZ*G^hbj|Wy5TQ)6}0Ei5;y{~jCW;}-'
    b'fUpd17sYGangaJTtTo6wqgu&OMsvA<tRHgdg2D&!7fd_N!Kz7NAW>Sx)8Y%i&&8QzHUyKtxU_mM@T8C^`<xpCIlyuCB-f-@+tuCx*2-'
    b'2Ww~WicWOhf1CH>)f2g$2K&;x4A^cbd!ZLyXCWFF@7u?WYyR16B^-feY?l<-'
    b'xIB`LZ#m}^6CAo(auHFJ!OAbzXpB~N}TC^@P$AoR8zwz1S0(_=z%@7%FgQ7Vu-edGPAlU_3Y{)KtI8tXH!O76K`J}%C5Y*cKnwYC9kZy#;pO#C'
    b'#SvAjV2`^oN+pguY<ubf)2pcgu5v9vCGWA!;dymuOt0F>QU{FG%)N@EWMm+3Lq^Qjm9M>c=PrrUto~>6YG_bD>v6<0J{&gb^bBuVt1E&2-'
    b'#1$*Q2~#5XY!R}Hm&liKwTHR6bc^98CigaCvrO*&G+i{cH3>!Pm(%*tJ)hfj;NAeDUCEpXL8#*R57%ZmBx)#keZUk;$XAjZff~gHf~0%=7BJ?X'
    b'n580WqGM#dA_Ol)fZ9qcqe#rBcKjo2C@(;vW0(2Gq@MR-'
    b'4wuYSpitP>+1M=MNIQ#ka12$pQRbK_9zpk2gqat4#c>?!{gblB2o*#A+lt!X>5H0HTbdokhdH#NY{YtY=_HBWt5IOcezm^HRLnyc-'
    b'K?37O}Ro!p}5C4p3{gXz2XSsUgb7jwHa2AZZyGUkOulycYbw+Wd({idm>Ef4~e}$j>vvotS>M~uZhzjWRCkmH?Q1d5JsB7`y>IVW^8E)YMSY`n'
    b'b(Bg=P5_d7cO`(T*0DLmtSo4oU75_0Y@RJX?k8EF70pAQrnfeo8u>B-c`xU6WvFkT2&!^kOK-'
    b'>aP9*u!qiW{W2=NL?`YxL{ctBnxJ~}q`ui^kp@}Q}=6%;*XtW4ORUa8bT9%3~@6Me~5${g~^%G#Xpwn6;2iC)_j<dC-e-eW|!^2@=l_)s0aPpu'
    b';fTi+MuKb%ZBDs_a3GWqVYBTEzpA8)VqaAdkBprtuCPMFsy72QaDTuJfqV3IPhA~qno@rtv&z%oTsP_NPO)$h0e)g3UV(vTZa$hoP_1<R>hsph'
    b'(v8C$e_AOPHefw@n^X26V(A9~Rn}eqbEI$GKQmfIDUlQ~1x6Z4J2n{n`nU}$c-xUdfh`h4_aOCjakq{@?d9W_Rx5H`}qE-'
    b'M~)F!dnwb#u}LL{2y4m%OLX1dlpc%uoWyxhQ&leS~&G;CM?p<dA=y_he(wUU{4BZyh9)qXlzd(~f-'
    b'5I$FZOPvTtcOD*x!#mb5;>Qw06|*a{OP09erqXl{j}vJrWP*=L*r-t3Q^dWz>I-#N1Hx3uSmE;git+uqlaK-@@ePbkn|n~~k1hlPs-IeTBLeEk'
    b';qCI*kRCXu_YMuC6YbDTF0uR`^Q+gELZtZ5e5Zx*B{d-LG(&Yc9K8!%wbb5gBBc~`5hx6YSLDNS@=f)pED1R*)wg|IG0e|2-'
    b'6wFRdUbyX$>X|4F%ljcVOMgEyJ_m*rc9xG>_IvIV1jl^e}<B05%P`67Dp>EZWo!UqnB*5A>V<y3fLj5@~o(e`CYwe_D89NODqN#+hKB}J8f__K'
    b'xAQNj_(maL5U~{lx3YyJ!eLfPu!OkBxB3zi_nROT2p7|*Eu+ogqf4zge^z;u-'
    b'TC;`VVswcx+pP&#VBhrGD%Iow+|7gozK65Fcl6K&5v_XEhnFdQ|KjiI{;76q3}H={%l?VkK_2o0ke@iMOYtG4eMM7pn2U4}HMkZS<j+I!idE|4'
    b'=atarLQ-?t^oPG12)$rsuHc&j<Qn>w_Oh5%6$ylb)MKRYT-_e!O%2SfJInoKx)IwKu)oC2s$j`|8(*@3Xl9ofHQgyD=)Mpi=FLG?ojXpCoNrz+'
    b'L&3iZ1x=b2>qBZADI5z0N9_YDG~jZX-'
    b'L<E%eKhQ7jrwe&W=nk>2e|0mzqspVL9YVFwCdXAZd&wDc8xK4Wd_)KjW=Uskv07ZbMJMSn1+3A5@DDM?ZQ`@=?7b}C2(kC0qU9nfa5MO4L=IuS'
    b'3-'
    b'><FKMY$wlo*dHR_6WbgqM4r+;dIOs~Cn4_|m1rQ`(%V>^e+L2XNdhKs<s|}&6@J~@N1bxg&V7rHyE19^W%BkbU{af*l<T@2gB!%WA64gQHHeTJ'
    b'eXo%%mv>!Y?Q=JCbFLLv8-'
    b';LA&L;11bjZc6X5yAr_@KJX$pL^8kYDbIh1hWn@uQ|#1w^p5<viK9`Au#p>4Nm7&BKGtwV)PYbqPj2kDfjlGGsuj1KSd23?bxoa+i2B6s9Y?IJ'
    b'*?}alQGz?@io*xfspph^xLBl<TvMS0kx3+=`DZV0Ex|DZ%&y>FL7+<U&g43GiFP9edW0t%1mu$z7LXay`p0-'
    b'XrzAEh<8mA30f$GJXad?zm^Ml{Ui`AT-QCF658@jRpy%o9{eIkIop(UBqf#wSj^$G%5DOGEMFDhR;SPpylolsY#$b6ar}Fp5RADOnZ90t0&z7`'
    b'YpRSy0P;GQX79k#OC^&)Ku1kqjl5H|1A+<cfb#tt#tq%28%!jbYmVxY%Ne}4d6$EirH$(j=!>b=jvk)b($my8<SzxaPrBQa*jFh21DN!{TQJ<M'
    b'N}bdQoTRLC|~&S&v6I{-uiiHoh1zJ{4-m#wykmfK$xYw;?)6(aAVual80FtN@m0aD0GcuqwmyB1>>;G&qh39Eg2FtXV*4fT+0s{sQ>za=i-'
    b'%y<Od4Xf%uJ#(AuFk7NiYX${-'
    b'oQwa${k!vf^K&&Mm#O(**ZF~2GRJ&=kBb!KfN<!*!@#MD4gI>O#MDs$4Bl#6ey&y8}fny=J{1+jz83Kr|%4bc47Y{Ce5O0?0_FHl2ld*%xd{??'
    b'inAf#m`Dv{<Bd$^|wd||b#7=dGQz_{Q$>@qx9iG<S$XyHrx|4Qs<C7nOhBIXKesBc4Dzak@)n=0CYkoLU}U|%dbAyXwe3|Ey`X?}MYqZ?@sZx?'
    b'tvpo`zGjv$_*Ex7g$x)AINyD*mFrB>EMTR345Z^}xc-0Xz;Vo=)Y7I|bLfneac>@m9jN978aqKho{#IfOk-uwhx6H3M!4r^XPS*9uEeOZmJ0)%'
    b'%<3m1JawsjMH7~dbgG$#WUB}E$WJ*U7FQp77{>Pinr*(@7T&U|u3(Xd~H4jj}da7d<%c9>G_EQ34&Qc*4GYRer3l2Bv59ppWuA9il~`Bwa|nU%'
    b'mNG4!oyR+^$=VrAzxvevgNfMNdjCKbFJh<CkJ8^3s2jz&}Uu=o+%Qn)hHBnobmv+OXJ4oiKBN&7^yUN%;!jD3*Y2na~aT57n<IJ^CX)Se#QdgE'
    b'&~(-'
    b'XX#+7daa=%EUta$iO^BPuA9FdYKC4{Si=?oYT|&|&+#_=p#0pSYKkLRC;drcO?Csq1bYl>k=L;$t*7(?1+26VDhJuYA+84c{jU>t>He4?O*DMZ'
    b'K7y%6mw(P0(00uMG;^!WQ9#d_BgNO?fwpM*UN^aE2xxeJijCJfz1fr`~6Nl*JeC;mg_fndQNN5V?nI>uXPt`8+mgawCd~HSQ$$?uATxSO02y+d'
    b'Mit^(}O&1NDU8(Ko{{>O8K1LmnxLIT`m!BElz!(x^ir_=J<Lfa4i_Ntw%=itL5iY!^5rH0?5av)>>@Gzi%1dhjLB21Eq<&J@cf3a-'
    b'Az@~w*jRd+O;bo!wYEKKppMnAsqK)J;-8&W0;M#K?!`#l_Cm0D>;jIFYVRqLx7l!5D6Gu+kLac-etu(?*@zs@nQLp1N>!a6&z0p`D|vpT{397C'
    b'AI;uD<x10Pg7%%a}%oNz0IT6BTOI9>KEW*|!5?pf759*2dAf;neQfIkBppI@80@b&ojip!BB^>Z}zS()wN5uCdC0(#_7u~B2DAe)+Or%|Lw9wD'
    b'^~)0NtjbCV=CKOZ))FlAK{bcTe@(qZ-<!Db5UJR3XlNv-;Ea_ObhiX+6|!T)mzXMk_UDUM=j24HhNwGnYrkkZ*6^@db@jDAE4>-'
    b's>c1std>gK46bZy1`U`}9yzeADHq^CL0Csfo&W5>EGnJLG%B9JV}^5OB7=_gmq-UFaea33giUM}eS0WH`3g_;x$#tEX&6IsI2+4|d<h#5R8yb7'
    b'bI6E@Jmk?bi$Vp+3mi7}>Z$%VhFwp13C8o<%t3`@Ptz?F*!hNBw0&dt$e_bpO)>GIOL*5d$aUtn~-'
    b'UV%e4&<Tr^&B6J^}`LOM|Zh_{ugbMc%%K74;8r?$-'
    b'*jt3z?%mPO>l8yLV~WgO`dd9s+!$H`MFlEtxCi|>Mx;0OS%Whn>@@+lDSxl{y9p4EgHp%RCyOnsLwKuJsH1v3IFqHLTX>R~00000DkB$UM#;hH'
    b'00Gg$1%QAHoeEg<vBYQl0ssI200dcD'
)
CHARGE_OFFSETS = [0.0, 0.9899576877509446, 2.3523009146359604, 2.7361175975164027, 2.045837769809374, 0.8860849705688197, -0.07403712119681617, -1.3047149655344255, -2.7782266444637234, -3.477581226011033, -4.249693391684336, -5.226125487738582, -5.84741075745872, -7.907641490964593, 0.0, 0.0]


class Seed:
    """Regenerate the positive, lane-invariant motif initializer in small tiles."""

    def __init__(self, path, anchor):
        depth = anchor.c
        self.width = 3*depth
        self.split = 3*(depth//2)
        order = tuple((2*i)%depth for i in range(depth))
        groups = order[:depth//2], order[depth//2:]
        a = subsystem(groups[0], STEPS)
        b = subsystem(groups[1], STEPS)
        left_pop = np.bitwise_count(np.arange(len(a), dtype=np.uint32))
        self.left = np.exp(np.array(CHARGE_OFFSETS)[left_pop]+a).astype(np.float32)
        self.right = np.exp(b).astype(np.float32)
        raw = lzma.decompress(base64.b85decode(MOTIF_BYTES))
        self.motifs = np.frombuffer(raw, dtype="<f4").astype(np.float32, copy=False).reshape(depth, 4096)
        axis = {x:i for i,x in enumerate(anchor.order)}
        self.priority = [axis[(2*j)%depth] for j in range(depth)]
        self.ranges = []
        for p,base,w,view in anchor.blocks:
            tail = anchor.tails[p]
            for h,interval,shape in tail.dense_blocks(w):
                self.ranges.append((view.start+interval.start,view.start+interval.stop,
                                    base,3*(p+1),tail,h,w-h,shape[1]))
        self.starts = [interval[0] for interval in self.ranges]

    def __call__(self, masks):
        arranged = np.zeros(len(masks),dtype=np.uint64)
        for i,k in enumerate(self.priority):
            arranged |= ((masks >> (3*k)) & 7) << (3*i)
        q = self.left[arranged & ((1 << self.split)-1)] * self.right[arranged >> self.split]
        delta = np.zeros(len(masks),dtype=np.float32)
        for lut in self.motifs:
            delta += lut[arranged & 4095]
            arranged = (arranged >> 3) | ((arranged & 7) << (self.width-3))
        q *= np.exp(delta)
        return q

    def fill(self, anchor, v):
        for p,base,w,view in anchor.blocks:
            for idx,tail in anchor.tails[p].chunks(w,1 << 16):
                v[idx+view.start] = self((tail << (3*(p+1))) | base)

    def rows(self, region):
        cursor = region.start
        stop = region.stop
        q = np.empty(stop-cursor,dtype=np.float32)
        k = bisect.bisect_right(self.starts,cursor)-1
        while cursor<stop:
            first,last,base,shift,tail,h,l,cols = self.ranges[k]
            end = min(last,stop)
            row,col = np.divmod(np.arange(cursor-first,end-first),cols)
            part = ((tail.high.words[h][row].astype(np.uint64) << tail.low.bits)
                    | tail.low.words[l][col])
            q[cursor-region.start:end-region.start] = self((part << shift) | base)
            cursor = end
            k += 1
        return q


class WordAxis:
    def __init__(self, bits):
        self.bits = bits
        all_words = np.arange(1 << bits, dtype=np.uint32)
        self.pop = np.bitwise_count(all_words)
        self.words = [all_words[self.pop == w] for w in range(bits + 1)]
        self.ranks = np.empty(len(all_words), dtype=np.int32)
        for words in self.words:
            self.ranks[words] = np.arange(len(words), dtype=np.int32)

    def pairs(self, weight, select, pattern):
        values = self.words[weight]
        dest = np.flatnonzero((values & select) == pattern)
        src = self.ranks[values[dest] ^ select]
        return dest, src


class Tail:
    """Fixed-weight words grouped into rectangular blocks by axis weight."""

    def __init__(self, bits):
        low_bits = bits // 2
        self.low = WordAxis(low_bits)
        self.high = WordAxis(bits - low_bits)
        self.bits = bits
        self.mask = (1 << low_bits) - 1
        self.starts = np.zeros((bits+1, self.high.bits+2), dtype=np.int64)
        self.sizes = np.array([len(w) for w in self.low.words], dtype=np.int64)
        for total, starts in enumerate(self.starts):
            for h, row in enumerate(self.high.words):
                l = total-h
                starts[h+1] = starts[h] + (len(row) * self.sizes[l] if 0 <= l <= low_bits else 0)
            assert starts[-1] == math.comb(bits, total)

    def rank(self, word, weight):
        if np.ndim(weight):
            low, high = word & self.mask, word >> self.low.bits
            h = self.high.pop[high].astype(np.int32)
            return self.starts[weight,h] + self.sizes[weight-h]*self.high.ranks[high] + self.low.ranks[low]
        if not hasattr(self, "high_offsets"):
            self.high_offsets = {}
        if weight not in self.high_offsets:
            h = self.high.pop
            l = np.clip(weight-h.astype(np.int16), 0, self.low.bits)
            self.high_offsets[weight] = (
                self.starts[weight,h] + self.sizes[l]*self.high.ranks
            ).astype(np.int32)
        return self.high_offsets[weight][word >> self.low.bits] + self.low.ranks[word & self.mask]

    def dense_blocks(self, weight):
        starts = self.starts[weight]
        for h, rows in enumerate(self.high.words):
            if starts[h] != starts[h+1]:
                shape = len(rows), int(self.sizes[weight-h])
                yield h, slice(starts[h], starts[h+1]), shape

    def chunks(self, weight, chunk):
        for h, region, shape in self.dense_blocks(weight):
            ncols = shape[1]
            for i in range(region.start, region.stop, chunk):
                ids = np.arange(i, min(i+chunk, region.stop), dtype=np.int64)
                row, col = np.divmod(ids-region.start, ncols)
                yield ids, ((self.high.words[h][row].astype(np.uint64) << self.low.bits)
                            | self.low.words[weight-h][col])

    def gate(self, values, weight, select, pattern, batch):
        low_mask, high_mask = select & self.mask, select >> self.low.bits
        low_pattern, high_pattern = pattern & self.mask, pattern >> self.low.bits
        delta_h = high_mask.bit_count() - 2*high_pattern.bit_count()
        dense = {h: values[r].reshape(shape) for h, r, shape in self.dense_blocks(weight)}
        for h, dst in dense.items():
            if h+delta_h not in dense:
                continue
            src = dense[h+delta_h]
            rows, old_rows = self.high.pairs(h, high_mask, high_pattern)
            cols, old_cols = self.low.pairs(weight-h, low_mask, low_pattern)
            if not len(rows) or not len(cols):
                continue
            step = max(1, batch//len(cols))
            for i in range(0, len(rows), step):
                d, s = rows[i:i+step], old_rows[i:i+step]
                if not high_mask:
                    dst[d[0]:d[-1]+1, cols] += src[s[0]:s[-1]+1, old_cols]
                elif not low_mask:
                    dst[d, :] += src[s, :]
                else:
                    dst[d[:,None], cols] += src[s[:,None], old_cols]


class AnchorSweep:
    def __init__(self, steps, order=None):
        c, long_lane = steps[-1]
        self.c = c
        self.weight = 3*c//2
        assert self.weight % 3 and c <= 11
        self.order = tuple(range(c)) if order is None else order
        priority = {x:i for i,x in enumerate(self.order)}
        self.heads = sum(1 << (3*x) for x in range(c))
        self.tails = [Tail(3*(c-p-1)) for p in range(c)]
        self.spread = np.zeros(1 << c, dtype=np.uint64)
        for prefix in range(1, 1 << c):
            bit = prefix & -prefix
            self.spread[prefix] = int(self.spread[prefix ^ bit]) | (1 << (3*(bit.bit_length()-1)))
        # Two lookup halves extract all lane-0 bits, without a loop per word.
        positions = np.arange(1 << 15, dtype=np.uint32)
        self.extract = np.zeros(len(positions), dtype=np.int32)
        for b in range(5):
            self.extract |= ((positions >> (3*b)) & 1).astype(np.int32) << b
        ids = 2*((1 << c)-1)
        self.offset = np.zeros(ids+1, dtype=np.int64)
        self.blocks = []
        for p, tail in enumerate(self.tails):
            for prefix in range(1 << p):
                for minority in (0, 1):
                    # Code 1 represents a one in lane 0; code 6 a zero in lane 0.
                    anchor = 6 if minority else 1
                    base = 7*int(self.spread[prefix]) + (anchor << (3*p))
                    w = self.weight - base.bit_count()
                    j = 2*((1 << p)-1+prefix) + minority
                    count = math.comb(tail.bits,w) if 0 <= w <= tail.bits else 0
                    self.offset[j+1] = self.offset[j]+count
                    if count:
                        self.blocks.append((p, base, w, slice(self.offset[j], self.offset[j+1])))
        self.count = int(self.offset[-1])
        assert self.count*3 == math.comb(3*c,self.weight)
        self.schedule = []
        for x in reversed(range(c)):
            for d, t in steps[:-1]:
                y = (x+d)%c
                first, second = priority[x], priority[y]
                jump = t-(long_lane if x+d >= c else 0)
                gates = tuple((1 << (3*first+l), 1 << (3*second+(l+jump)%3)) for l in range(3))
                self.schedule.append((min(first,second), x%2, gates, max(first,second)))

    def rotate(self, word):
        return ((word & self.heads) << 2) | ((word & (self.heads*6)) >> 1)

    def rank(self, word):
        nonuniform = ((word ^ (word >> 1)) | (word ^ (word >> 2))) & self.heads
        first = nonuniform & -nonuniform
        p = np.bitwise_count(first-1).astype(np.int32)//3
        tags = (word >> (3*p).astype(np.uint64)) & 7
        lane1 = (tags == 2) | (tags == 5)
        lane2 = (tags == 4) | (tags == 3)
        rotated = self.rotate(word)
        canonical = np.where(lane1, rotated, np.where(lane2, self.rotate(rotated), word))
        u = self.extract[canonical & 32767] | (self.extract[(canonical >> 15) & 32767] << 5)
        if self.c == 11:
            u |= ((canonical >> 30) & 1).astype(np.int32) << 10
        prefix = u & ((1 << p)-1)
        kind = (np.bitwise_count(tags) == 2)
        result = np.empty(word.shape, dtype=np.int64)
        for depth in np.unique(p):
            rows = p == depth
            mask = canonical[rows]
            base = mask & np.uint64((1 << (3*(int(depth)+1)))-1)
            index = 2*((1 << int(depth))-1+prefix[rows]) + kind[rows]
            weight = self.weight - np.bitwise_count(base).astype(np.int32)
            result[rows] = self.offset[index] + self.tails[depth].rank(mask >> (3*(int(depth)+1)),weight)
        return result

    def apply_group(self, values, group, flip, chunk=1 << 16, components=False):
        stable, parity, gates, other = group
        s = parity ^ flip
        for p, _, w, view in self.blocks:
            if p >= stable:
                break
            shift = 3*(p+1)
            for a,b in gates:
                self.tails[p].gate(values[view], w, (a|b) >> shift, (a if s else b) >> shift, chunk)

        if components:
            self.component_gates(values, stable, other, gates, s, chunk)
            return

        # If an anchor moves, count eligible destinations before applying the
        # simultaneous gate. Each flipped bit pair removes one eligibility;
        # work in descending order so all source values are still old.
        sub = [0]*8
        for j in range(1,8):
            b = j & -j
            a0,b0 = gates[b.bit_length()-1]
            sub[j] = sub[j ^ b] | a0 | b0
        for active in (3,2,1):
            for p, base, w, view in self.blocks:
                if p < stable:
                    continue
                for local, word in self.tails[p].chunks(w,chunk):
                    word = (word << (3*(p+1))) | base
                    eligible = np.zeros(len(word), dtype=np.uint8)
                    for j,(a,b) in enumerate(gates):
                        eligible |= ((word & (a|b)) == (a if s else b)).astype(np.uint8) << j
                    match = np.bitwise_count(eligible) == active
                    if not match.any():
                        continue
                    rows = local[match]+view.start
                    word, eligible = word[match], eligible[match]
                    for j in range(1,8):
                        if j.bit_count() > active:
                            continue
                        valid = (eligible & j) == j
                        if valid.any():
                            values[rows[valid]] += values[self.rank(word[valid] ^ sub[j])]

    def component_layout(self, exterior, pattern):
        """The omitted suffix cannot change the first nonuniform column."""
        word = exterior | pattern
        nonuniform = ((word ^ (word >> 1)) | (word ^ (word >> 2))) & self.heads
        p = ((nonuniform & -nonuniform).bit_length()-1)//3
        tag = (word >> (3*p)) & 7
        turn = (0,0,1,2,2,1,0)[tag]
        for _ in range(turn):
            word = int(self.rotate(word))
            pattern = int(self.rotate(pattern))
        base = word & ((1 << (3*(p+1)))-1)
        prefix = sum(((base >> (3*i))&1) << i for i in range(p))
        index = 2*((1 << p)-1+prefix) + (tag.bit_count()==2)
        return p, turn, pattern, self.weight-base.bit_count(), int(self.offset[index])

    def component_gates(self, values, first, second, gates, s, chunk):
        # Freeze the 3(c-2) exterior bits. Their first nonuniform column
        # orients the orbit independently of which short edges are used.
        # A local pair has type 00, 11 or mixed. Each group of mixed pairs
        # gives an independent dense update on at most eight local states.
        out_depth = self.c-2
        left = (1 << (3*first))-1
        middle = ((1 << (3*(second-1)))-1) ^ left

        def place(word):
            return ((word & left) | ((word & middle) << 3)
                    | ((word & ~np.uint64(left | middle)) << 6))

        by_weight = {}
        for choices in itertools.product(range(3),repeat=3):
            if 1 not in choices:
                continue
            initial = 0
            toggles = []
            for kind,(a,b) in zip(choices,gates):
                if kind == 2:
                    initial |= a|b
                elif kind == 1:
                    initial |= a if s else b
                    toggles.append(a|b)
            patterns = [initial]
            for toggle in reversed(toggles):
                patterns += [p ^ toggle for p in patterns]
            by_weight.setdefault(self.weight-sum(choices),[]).append(np.array(patterns,dtype=np.uint64))

        for w, patterns in by_weight.items():
            for p in range(first,out_depth):
                tail = self.tails[p+2]
                for prefix in range(1 << p):
                    for anchor in (1,6):
                        exterior = 7*int(self.spread[prefix]) + (anchor << (3*p))
                        weight = w-exterior.bit_count()
                        if not 0 <= weight <= tail.bits:
                            continue
                        fixed = int(place(np.uint64(exterior)))
                        layouts = [[self.component_layout(fixed,int(mask)) for mask in local] for local in patterns]
                        for _, suffix in tail.chunks(weight,max(1,chunk//8)):
                            frozen = place((suffix << (3*(p+1))) | exterior)
                            rotated = self.rotate(frozen)
                            views = (frozen,rotated,self.rotate(rotated))
                            for layout in layouts:
                                ids = np.empty((len(frozen),len(layout)),dtype=np.int32)
                                for j,(depth, turn, mask, weight0, offset) in enumerate(layout):
                                    words = (views[turn] | mask) >> (3*(depth+1))
                                    ids[:,j] = offset + self.tails[depth].rank(words,weight0)
                                block = values[ids]
                                for bit in (1,2,4):
                                    if bit >= len(layout):
                                        break
                                    stripes = block.reshape(len(ids),-1,2*bit)
                                    stripes[:,:,:bit] += stripes[:,:,bit:]
                                values[ids] = block

        # Rotation can act within the local pairs when the exterior is entirely
        # uniform. This exceptional set is small and closed. Evaluate its
        # branch sum from a frozen snapshot indexed by genuine full orbits.
        local_mask = sum(a|b for a,b in gates)
        pos = [i for i in range(3*self.c) if local_mask & (1 << i)]
        local = [sum(1 << b for j,b in enumerate(pos) if pattern >> j & 1) for pattern in range(64)]
        exteriors = 7*self.spread[:1 << out_depth]
        payload = place(exteriors)
        words = np.array([int(frozen)|inside for frozen in payload for inside in local
                          if int(frozen).bit_count()+inside.bit_count() == self.weight],dtype=np.uint64)
        if not len(words):
            return
        ids, indices = np.unique(self.rank(words),return_index=True)
        words = words[indices]
        before = values[ids]
        branch = np.zeros((len(ids),8),dtype=values.dtype)
        branch[:,0] = before
        for count in range(1,8):
            eligible = np.ones(len(words),dtype=bool)
            toggle = 0
            for l,(a,b) in enumerate(gates):
                if count >> l & 1:
                    eligible &= (words & (a|b)) == (a if s else b)
                    toggle |= a|b
            target = self.rank(words[eligible] ^ toggle)
            lookup = np.searchsorted(ids,target)
            assert np.array_equal(ids[lookup],target)
            branch[eligible,count] = before[lookup]
        for width in (1,2,4):
            pair = branch.reshape(len(ids),-1,2*width)
            pair[:,:,0] += pair[:,:,width]
        values[ids] = branch[:,0]

    def apply(self, values, flip, chunk=1 << 16, components=False):
        for group in self.schedule:
            self.apply_group(values,group,flip,chunk,components)


class FastSeed(Seed):
    def __init__(self, path, anchor):
        super().__init__(path, anchor)
        self.cut = self.width//2
        self.mask = (1 << self.cut)-1
        self.permute = [np.zeros(1 << width, dtype=np.uint64)
                        for width in (self.cut, self.width-self.cut)]
        for half, table in enumerate(self.permute):
            start = half*self.cut
            width = (len(table)-1).bit_length()
            keys = np.arange(len(table), dtype=np.uint64)
            for dest, source in enumerate(self.priority):
                for lane in range(3):
                    bit = 3*source+lane-start
                    if 0 <= bit < width:
                        table |= ((keys >> bit)&1) << (3*dest+lane)
        split_col = self.split//3
        depth = self.width//3
        self.local = [np.zeros(len(part), dtype=np.float32) for part in (self.left, self.right)]
        self.crossing = []
        for j, lookup in enumerate(self.motifs):
            if j+4 <= split_col:
                half, local_col = 0, j
            elif split_col <= j and j+4 <= depth:
                half, local_col = 1, j-split_col
            else:
                self.crossing.append((j, lookup))
                continue
            words = np.arange(len(self.local[half]), dtype=np.uint32)
            self.local[half] += lookup[(words >> (3*local_col))&4095]

    def __call__(self, masks):
        arranged = self.permute[0][masks & self.mask] | self.permute[1][masks >> self.cut]
        left, right = arranged & ((1 << self.split)-1), arranged >> self.split
        q = self.left[left] * self.right[right]
        delta = self.local[0][left] + self.local[1][right]
        depth = self.width//3
        for j, lookup in self.crossing:
            window = arranged >> (3*j)
            if j+4 > depth:
                window |= arranged << (3*(depth-j))
            delta += lookup[window & 4095]
        q *= np.exp(delta)
        return q


def pack_codes(codes, width):
    if width < 8:
        shifts = np.arange(width, dtype=np.uint16)
        return np.packbits(((codes[..., None] >> shifts) & 1).astype(np.uint8),
                           axis=None, bitorder="little")
    groups = codes.reshape(-1, 8)
    packed = np.empty((len(groups), width), dtype=np.uint8)
    for j in range(width):
        symbol, shift = divmod(8*j, width)
        byte = groups[:, symbol] >> shift
        if shift+8 > width:
            byte |= groups[:, symbol+1] << (width-shift)
        packed[:, j] = byte
    return packed.reshape(-1)


def unpack_codes(payload, width, block):
    if width < 8:
        bits = np.unpackbits(payload, bitorder="little").reshape(-1, block, width)
        powers = 1 << np.arange(width, dtype=np.uint16)
        return (bits*powers).sum(axis=2, dtype=np.uint16)
    groups = payload.reshape(-1, width)
    codes = np.empty((len(groups), 8), dtype=np.uint16)
    for j in range(8):
        byte, shift = divmod(j*width, 8)
        word = groups[:, byte].astype(np.uint32)
        if shift+width > 8:
            word |= groups[:, byte+1].astype(np.uint32) << 8
        if shift+width > 16:
            word |= groups[:, byte+2].astype(np.uint32) << 16
        codes[:, j] = (word >> shift)&((1 << width)-1)
    return codes.reshape(-1, block)


class AdaptiveStorage:
    block = 256
    stride = 350
    blocks_per_tile = 128

    def __init__(self, values, predictor, global_budget=False, target_step=None):
        self.size = len(values)
        self.predictor = predictor
        blocks = (self.size + self.block - 1) // self.block
        self.base = np.empty(blocks, dtype=np.float32)
        self.step = np.empty(blocks, dtype=np.float32)
        self.width = np.empty(blocks, dtype=np.uint8)
        self.offset = None
        if target_step is not None:
            if target_step <= 0 or global_budget:
                raise ValueError("use one positive calibrated step or a global fit")
            tiles = (blocks+self.blocks_per_tile-1)//self.blocks_per_tile
            self.offset = np.empty(tiles+1, dtype=np.int32)
            self.offset[0] = 0
        elif global_budget:
            spans = np.empty(blocks, dtype=np.float32)
            for i, j, region in self.tiles():
                logs = np.log2(self.padded(values[region], j-i)) - self.prediction(i, j, region)
                spans[i:j] = logs.max(axis=1)-logs.min(axis=1)
            self.width[:] = self.allocate(spans)
            del spans
            widths_by_tile = np.add.reduceat(self.width, np.arange(0, blocks, self.blocks_per_tile),
                                              dtype=np.int32)
            self.offset = np.empty(len(widths_by_tile)+1, dtype=np.int32)
            self.offset[0] = 0
            np.cumsum(widths_by_tile, dtype=np.int32, out=self.offset[1:])
            self.offset *= self.block//8
        capacity = blocks*self.stride if target_step is not None else self.byte_start(blocks)
        self.data = np.empty(capacity, dtype=np.uint8)
        self.hash = hashlib.sha256()
        self.max_log_error = 0.0
        max_step = 0.0
        for i, j, region in self.tiles():
            word = values[region]
            padded = self.padded(word, j-i)
            prediction = self.prediction(i, j, region)
            residual = np.log2(padded) - prediction
            base = residual.min(axis=1)
            span = residual.max(axis=1) - base
            if target_step is not None:
                bits = np.clip(np.ceil(np.log2(1 + span/target_step)), 1, 16).astype(np.uint8)
                end = self.byte_start(i) + int(bits.sum())*(self.block//8)
                if end > capacity:
                    raise ArithmeticError("calibrated step exceeded packing budget")
                self.offset[(j+self.blocks_per_tile-1)//self.blocks_per_tile] = end
            else:
                bits = self.width[i:j] if global_budget else self.allocate(span)
            levels = (1 << bits.astype(np.int32)) - 1
            step = span / levels
            divisor = np.where(span > 0, step, 1)
            code = np.clip(np.rint((residual - base[:, None]) / divisor[:, None]),
                           0, levels[:, None]).astype(np.uint16)
            self.base[i:j] = base
            self.step[i:j] = step
            self.width[i:j] = bits
            pos = self.byte_start(i)
            for width in np.unique(bits):
                group = code[bits == width]
                pack = pack_codes(group, int(width))
                self.data[pos:pos+len(pack)] = pack
                pos += len(pack)
            if pos > self.byte_start(j):
                raise ArithmeticError("packed tile overflow")
            restored = self.decode(i, j, prediction)[:len(word)]
            self.max_log_error = max(self.max_log_error, float(np.max(np.abs(np.log(restored / word)))))
            max_step = max(max_step, float(step.max()))
            word[:] = restored
            self.hash.update(memoryview(word).cast("B"))
        print(f"Maximum block step {max_step:.9f} in log2 units", flush=True)

    def byte_start(self, index):
        if self.offset is None:
            return index*self.stride
        tile = (index+self.blocks_per_tile-1)//self.blocks_per_tile
        return int(self.offset[tile])

    def allocate(self, span):
        ceil = float(span.max())
        if ceil == 0:
            return np.ones(len(span), dtype=np.uint8)
        lo, hi = ceil / 65535, ceil
        budget = len(span) * self.stride * 8 // self.block
        for _ in range(14):
            mid = (lo + hi) / 2
            count = np.clip(np.ceil(np.log2(1 + span / mid)), 1, 16)
            if count.sum() <= budget:
                hi = mid
            else:
                lo = mid
        return np.clip(np.ceil(np.log2(1 + span / hi)), 1, 16).astype(np.uint8)

    def tiles(self):
        for i in range(0, len(self.base), self.blocks_per_tile):
            j = min(i+self.blocks_per_tile, len(self.base))
            yield i, j, slice(i*self.block, min(j*self.block, self.size))

    def padded(self, values, blocks):
        padded = np.empty(blocks*self.block, dtype=np.float32)
        padded[:len(values)] = values
        padded[len(values):] = values[-1]
        return padded.reshape(blocks, self.block)

    def prediction(self, i, j, region):
        if self.predictor is None:
            return np.float32(0)
        return self.padded(np.log2(self.predictor.rows(region)), j-i)

    def decode(self, i, j, prediction):
        code = np.empty((j-i, self.block), dtype=np.uint16)
        pos = self.byte_start(i)
        bits = self.width[i:j]
        for width in np.unique(bits):
            select = bits == width
            size = int(select.sum()) * self.block * int(width) // 8
            code[select] = unpack_codes(self.data[pos:pos+size], int(width), self.block)
            pos += size
        return np.exp2(prediction + self.base[i:j,None] + code.astype(np.float32)*self.step[i:j,None]).reshape(-1)

    def max_ratio(self, values, tile_ratio):
        largest = 0
        digest = hashlib.sha256()
        for i, j, region in self.tiles():
            witness = self.decode(i, j, self.prediction(i,j,region))[:region.stop-region.start]
            digest.update(memoryview(witness).cast("B"))
            largest = max(largest, tile_ratio(witness, values[region]))
        if digest.digest() != self.hash.digest():
            raise ArithmeticError("witness did not decode identically")
        return largest


def sweep(op, v, flip):
    for group in op.schedule:
        op.apply_group(v,group,flip,components=group[0]<=1)


def tile_ratio(witness,values):
    x = witness.view(np.uint32)
    y = values.view(np.uint32)
    if min(x.min(),y.min()) < 1<<23 or max(x.max(),y.max()) >= 255<<23:
        raise ArithmeticError("non-normal value in proof ratio")
    shift = (y >> 23).astype(np.int32) - (x >> 23).astype(np.int32) - 20
    if shift.min() < 0 or shift.max() > 39:
        raise ArithmeticError("ratio shift outside exact range")
    numer = ((y & 0x7FFFFF) | 0x800000).astype(np.uint64) << shift.astype(np.uint64)
    denom = ((x & 0x7FFFFF) | 0x800000).astype(np.uint64)
    return int(((numer+denom-1)//denom).max())


def two_sweeps(op, v):
    sweep(op, v, True)
    sweep(op, v, False)


def add_seed(values, model, coefficient):
    for start in range(0, len(values), 1 << 16):
        tile = slice(start, min(start+(1 << 16), len(values)))
        values[tile] += coefficient*model.rows(tile)


def scaled_period(op, values, shift):
    two_sweeps(op, values)
    np.ldexp(values, -shift, out=values)


def exp_lower(x):
    term = total = Fraction(1)
    for k in range(1, 211):
        term = term * x / k
        total += term
    return total


STEPS = ((7, 0), (9, 0), (11, 1))


def main():
    start = perf_counter()
    f = np.float32
    if np.finfo(f).nmant != 23 or f(1).view(np.uint32) != 127<<23:
        raise ArithmeticError("IEEE binary32 is required")
    if np.add(f(1), f(2**-24)) != f(1) or np.add(f(1), f(3*2**-24)) != f(1+2**-22):
        raise ArithmeticError("round-to-nearest ties-to-even is required")

    order = (0, 2, 4, 6, 8, 9, 7, 5, 1, 3, 10)
    op = AnchorSweep(STEPS, order)
    model = FastSeed(None, op)
    v = np.ones(op.count, dtype=np.float32)
    model.fill(op, v)

    alpha, beta = 0.214637861, -0.020095509
    c = math.exp(66*0.451775605 - 43*math.log(2))
    coeff0, coeff1, coeff2 = map(f, (1+alpha, (beta-alpha)*c, -beta*c*c))
    v *= coeff0
    for k, coefficient in enumerate((coeff1, coeff2, None)):
        scaled_period(op, v, 43)
        if coefficient is not None:
            add_seed(v, model, coefficient)
        print(f"Polynomial stage {k+1}: {perf_counter()-start:.3f}s", file=sys.stderr, flush=True)
    for k in range(2):
        sweep(op, v, not k % 2)
        v /= v.max()
        print(f"Advance {k+1}: {perf_counter()-start:.3f}s", file=sys.stderr, flush=True)
    if v.min() < np.finfo(f).tiny or not np.isfinite(v.max()):
        raise ArithmeticError("trial must be positive finite binary32 normals")
    witness = AdaptiveStorage(v, model, target_step=0.001821)

    for k in range(2):
        sweep(op, v, not (k+2) % 2)
        print(f"Proof {k+1}: {perf_counter()-start:.3f}s", file=sys.stderr, flush=True)
    factor = witness.max_ratio(v, tile_ratio)
    exact = (factor << 20) * Fraction(1 << 23, (1 << 23)-1)**308
    scale = 10**10
    lo, hi = 0, 4517987692
    if exact > exp_lower(Fraction(66*hi, scale)):
        raise ArithmeticError(f"target was missed with factor {factor}")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if exact <= exp_lower(Fraction(66*mid, scale)):
            hi = mid
        else:
            lo = mid
    print(f"Factor {factor}, orbits {op.count}, elapsed {perf_counter()-start:.3f}s",
          file=sys.stderr, flush=True)
    print(json.dumps({"interval": ["0.440", f"0.{hi:010d}"]}))


if __name__ == "__main__":
    main()
