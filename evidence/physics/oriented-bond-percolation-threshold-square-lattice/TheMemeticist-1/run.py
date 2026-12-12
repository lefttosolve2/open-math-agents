#!/usr/bin/env python3
"""Exact forward two-step, three-site context-subcone verifier.

The certificate uses integer coordinates throughout. The empty-payload
distribution verifies a trivial p=1 smoke certificate. The companion
optimizer replaces PAYLOAD only after exact verification.

No numerical optimization libraries are required.
"""

import base64
from fractions import Fraction as Q
from itertools import product
import json
import lzma
import sys


PAYLOAD = '{Wp48S^xk9=GL@E0stWa761SMbT8$j;9ZwaiCq9q0ZV|N0(39hPtgym1)xU`=I?0$aI;OW2g~*1%5&bE2V0JQYJ+PkqEpuesE?B*^A`+yRc5xgMyzP>I!@=nnksbvGzEF9c`xH$^3o2d-iZ_Zc{*BA!g7n+mnJii37zx44SfsPUE_MH21Y1|(8xk9_~+Bfc<WsO$Jk_#^Nm9w!E&&Wx8nhTZT{ocYC6{Z1B@);w>;kdqaRe3G%R(rkN!cdxmG=|GL&m(N>Yn|)b`)!w&j=I7_5O<bCl~a0kIa#8v*pi4NIJ5HT)fBU6OQdyH*ohNxi2Dx?r69eZt+^Zz+21Tpp<X$lZmnqJ`&z$#CwTcm|smH?8o{;->V;Ch+;HA6CzrX!OfU7$EaK+nHhn9P{<0#@U%6qBQS`N#wEhBA#Kbtz=2~{+OiTCMtMBg?BxpPI9^_JPsADgiqf}0!GQC6DJ<qD7UVy`xS+M1Vq_EMxrrurC2%ex$D2aY;aR-aX?D>FPFX2qvwz;hzCWN6Nzi9d{D}Ndi|Wpjp_p-7N0FLt^H+U2Q85VP`@z?tF(cy;1)|f-MfOMgVl!VVBG<QK=8In9q{ImGa}JwJRfgzFk4a8w$vYKGfv1|8Kp5P!w~ZaY+H%JqH?ame_?o?9IJSS5rNzM_I!6iN`G)(6_C+wUAdVyH#H|-fWKyF2lhxK7gmCIaG|kV>XAh$a5oZQqEKH`3;Q}T&+U&ISDpf&?5~=dxIx}UrH&(lbni;GVVQT;5iT+jzy6S*(I$P%_^Zde`XI-^TT*v1HU0>6nx32dhSR6SdWEh$9vE4Yg*|COvFk7nB0zD0h#nxrj|Se&DnX@t+jQIuMK%BiiLbedg*G{k1rr?oqL4m3)u}NXq91>v<UEB~9r%8)vbw#d<mI1}bQfiuSC1q8K9FhB99F)*oM2;S=3HA3w;Embjd0=^N=*FpUC`#eN|-Bc<|Oe0Vo{#8NTQGc(WZ8Udr9^kD;SZVsaBW6a`Xi<m~oR~<wi)xo=n#7`sz1GP*cWu+Il2+bSPPw?aiZah+?=#iD7&U3u>^#`?P(O^qs<_8`L%yuS#_su(<z~(P!;@--iGXZ=*P~YQYPw_>Q>TU*;5ZnbDz>0WdjB<t8K?LX|e%r20Xbkj<c(Wiix0{+IX>xj|yyjpUnW4uNAv(z*U5Lgw2Uvr4FhkXm5<WbMH(v7ZRa<ci3t5JMIRa6Z|iv86c*&?b!f+sTe5Q8)D~aoReQH@$L)DS^Cc6HX6`OXwy@l`PX0kj^)}r+oZo&CEH~NpqRgv9=d6oo+;coZ*Jjp%KDSD>>)4Gh8k{zMA2j(P)EQ9^3xsWZxoD)OBC|CP+swvaTL*N^ApJP3_gO%Thqe=a^iWF2qxs0bm-go?LL_m*SsGN5E!YZW_B}?lu^q4%*Sdm!_c+|2AOPS;x@$j(H|XsFvq){-oWWa04ulu<4&xlqYVZ=P(fO1i;;hNA7wol#rD-6>R?%{7jb{nPMIMgP}vZ-bWktgQSh(FVEHZZ~CEvNPet4()m@CpFUnoVL{RZ*?C|g^9%T^gl)KkA^j?FPIo^+VMDVRP<3T*mNO|<%T!54Gd?sS%RTn2@u)tqMFhQE1)Q#k&A6|9GuOljMv+Eekn`%^C_2%L4-9dQIUeWzqN3R1i+p<PTCnFCa^LA9k~=6yfY^LuCDM@O2?;_WYNn%fs$@9|`^+rO`{=`QOtU0vBUf*?dg0l@oatDX%!CRf0pECpTn5{v7w1Q`UOK$~DAsv*bW2(`fplRwe*Z(<ZGGiH<HgLHfGq>;N+ZBb$4B8oULuhmcuB#Vd&O$D@96v6QW`8>;~f*@?taV|%=n+1OLxP+UDT<U<^89s(pT;$FYxf+`$*@{p^p#a5x&rc#qAY*a14RPD<J^tyV2S}i3tH2(~wwBM^Dl^S;Ssn{IEzLGX>L(!kEtc7IUC#r8aH|>YKV-;zH<S!;#O|K{}*QgJFr(cd9tp*P7-T9ReQ+4rcU!G`~qp8s+Qi;b|<2vZLe~n6IWJYKBFI#c^n)G@5+Tp0gZ$wH2op-`%Z`jfesq@Q+`B_Y3fE$ojEDx2wpk*2Z5OOI8~)=jd~2<3L;|ijan;^x|$6ob({seT)3+F>-b}$VznyA6JDaH%Qnn-m4{ctG!+yn=jR=g8R%B5W`Lns3xG6^=y;e7`rYv%Z^p(a;$(2HLZ@S`SY)Jo*QoTh<0=Yh3uVOx@Yf6unku_&V(TOesHA0q`9sgR7=O-2H9*gYN2UpjMc>$>|x;xgTNF&#yU}QRnbp}Mj1W327`>dHcje>+zW%hnUMmd$`twD;G??Yt3_RjEn(3XWn4NoOUqlUaa4QU@reRTj$Url7@U50$6Jb{!qFVWt_DmTDJsyP*OrG8DQ99d;#BuJ(;A)RnM&qa^@BG*lB5=0!SqS}C$3sruX_f`wyZQJ=(#BmR(;5P<^^RCPq7xD5{|^mdvon8NAMNI@#N7DBL2kab01v;`yQLO9y?h#wEBC?qi)?B#MtWgPOUp38hYu{a~1`~8J~nw-kx@HHMEeXw!CV&4?!{xIeGB9b3mV)-M9pBSv9>LitR(D(|-R~fS$2-&sUQ#wa7kv^5VN$yktd9f~*C?Kfr12I@=^;ECEiG4!sR-pbplU)8N7L;;1)#*gn;O>Ht^WkxK%mZu1)+;EFNd7$|mx<o)mNfD|(`!+zps;tnj6e~`n7rrwdK#(Wf{6sktkhro}hVTpv6b|?`9n{%}FZTnolFoKYzg8`Dk)^)%QVG~QB2vA$uc)6SV1y(<uD?yiE{Ef16#w6lH@B(h<vuuGRp+P)u67mrL)b6oaVSMm&bn|+xqmLq%*2W~mB|{}LbQU)L7YNAXGQOztM-?lh2;kJX9BgGE*c8>dwjM<zP32G$W^K23@uR^H;2+N-{lU*;Kz&4U*FMaAAB@{L1cxZTlJaY{&((b!*DnMT(f+=Inng~Eb{{G9qHXY9ouyH<*X;eFJtr^>dsYRu&-nzqB<im@Fdqt=v8Fs7-xfO2!b1)Jdf;LVXXi{$D6rk?Znpupu^D0Ui!RTaaX|M7(3Qhf&9XiglfGsSaoJ}II%lGp!NU=zE7Y4)BSLl}tP%d^qf9r(N&;k;hu8(F3sjutnpqme3F6iQ&sZfTkuMIaxkK&7FaUG(&s&_Sfh8gCiPj)`7(Gl!-%E8tGk`{eqLZ@0wj_&4g@-Yh@?|S(GgnDu*3c{BV=_HaZM<-{ETnV{_Xl4tdI-b$p@o$;qoMTcgm0W;Bs7S0&~~khMs1?=8|9vh7%FsMIhfUDtRW{qmlWn8<Z3+%u=b9Tu}(%aT>IcNqh@93y-iQug6zcWJnA7S6=T!D1hq$9j|v7nFne){{k$+C7TbLTk+LHuSeinpT>CKb8grZqQfcid5;J7uZ=k7oitPuU_L+jKD5TY(0gzJ~7J!f)>u7-{aA38DW5hTdww<PtKY*8aUmKALw4g0v`=|Hz8(n#(JzI{HCOli8#_)G0*50si$fUGK3oTb?5bd0B&V9~Sz%N(&Q}ec3#&)=#TU#qL*QdP~WYiwn9^4g8TO73W%}b=Qz*kna{-BN`iA)`9M%pPiMGQH!btmb+yvrzvUgt_=tv*ftizC<r_k4r4mc1}YLn0x*rJfPaBO;PYQjTMw{yJ&VZYYKXFY<N1NPswNy4CK!gGS2UiN0L=FW>Z<<;^Ykffw5$^pbYu_f*$!1K#B@oCpg!Ven#}q0QRB6;rwMwK|7N#Zp^n>A;I=b8a-XoWZPhc~iD?yE3c!ab7_2m2{zk)k*$*+rlt+YyyRu+-u9@YJigK`0=$Ik~}aS3h-u>XQ$CYTE?{Xo5R7YJYr%k0XuI~Q^=9^Ka42x8&+k+3?3ou$!Xovyuv`InKG(1nQ(yb509doSv;~gTYy{M^|<#1O!!BkMscN5=0YB`RRx?>Ok&+yj-{_Z%S0StI(6<odjM%eV-MKeYKUhBZ!E<#(MvuWbjYI~PLCS41Cr3Ws=m;gwC30&s7!hvw;!gz-EL7vrPqfJr6id%mVx3V?=@=F7k0jM&%m@AjWm2CZoFU|vfQ=-NzWCY18;ZoO&ful;LK!oPxKnqDVgV&f(g4?kJ)A{Z!8<U`4L=OY0Z5~Vpxk!p+#dwqk2ZH#Iv$Nf0NgJ-*tqj9%i(N_jM*&SIZ6~Ycqjq`vby+YhzPTVpCUGSCscxHnyQm*F5jKk0jv>$?~RW!dtAUGG5;~1QgaqlQ-H#O0VZtStoOxW_-gW=`0bTknm?3^}aBOFkO`-oaSB184fC0qCd$rmUwGUPa>p*wZz0I>1QyTBy8}yPC7Fp>WgqhRnvRt!qL17)mnFsohGRe(F^`c<Wn_iV84ppSr&wmFq_|_RCM##yQ6$taE&#zeDHVr_$(2VOLf442@3roOZHPxiWK$Thd+C^gwiJ(CKrq%#{l{cNYvt)T`95DZykO;CVbPnCanPD^v46Z47KP$wvJLeqLsEe>Pe~eQ#JN1W<PAciH!e<DkPMd#l`~}vPh{dTJ(T8NC@74LU7l40jPT?GONz-|D=C};)*%kWn%fw=U#Va#rlx1AK>#|FXbnO$4qz~glO5ej#XVxf0|muAtKD>Z}cKc=pD|dBftyaS-T8dT)OQoVzrrkcr*^Ye9|4bK(hin+glwLG7<QZ<Zq-)qT*NIm&;sJb6Z!dV0i45YRks8!Ep{R*Q`hdN0qq>_GlBS_PunMO31XKQGLpz5R3c7gbCfqO-yp>__^&KuaI>AO|{Uhljpqe#VLMou9)^6han>Q!FSBX_HrX)13%+aAcUMZQRn#Oqp+V|^IaeLs=P-v`N`jFfOgm;w~d}<Y-ekyTxZLw$2$5$N=2ETz0HUI*biWGn*eY$IasyWi0(>Ny$d$dKI5`$b>kX*x6KFG5W1~x8~tQn`HuV9{Thttr*F3t{1Oasjz|k8tsYdR=Fc`+2|MgoHt7)T+>+g31thqCjvo160E|BPx}9~90VbGth?+ghHsu?<2og4WudQKH5U+uSlmJcSJm$g2WMPvu%vM13h;5!j^$Z`cHbeYdgD#QbJ;nKdz;p*Hp7>SkPv8W}X4Ss*`Q)Fo6fT1x>p!%lkCQ4n06yjOpkofBBw^{cZ2=mf?tI(EKJ4y8aO(;I<DV5;Gj#y)F4wwn-bu+Ng+a`6_~mV(*aJQ&1d&hT9_O24zx`E1X@$&C1*B4bU$S&cSBX;y4`mNpi(X^3$$uH#JR9kjH-hndx4HULzj_rFjG;bK`_On*CsmTELD}Hioay3K2fF+Go#7r{mxMLc7n^RJDz2;WyjnJhzX;j*=N85T^wGjH=TZGiVM=D560aDSnQ%ZYgdyIO90XU=oYX8^Y2`Ots&i>N4jsb5322yL?ev??RxSaofK2VIh5BlS>lYOmPi{`((zBxN!Al;{6-j}Bu&lHEz8}>bN23IuPcdTeSDX*_%lUp`P{FVVa$MQT&X@k=qbZGQWXsW+a|MV~(>C=3NTfkgs5k0y79c=YX50g9L{cy6^BQEiOSTH}WKCHYG8vU_9z+OkKP1N>ZD1f20A`A+@5=~FC%+S5haMw?{q?jw-jKD1>_cd|XzKpZh@6_a&En?Pnkz8hs0YeT%!Gnmf$4M-Q3~kv?y0;`SyN=iPdyO(xd%H(U(+FdJM5OzIX>zbI?vo+l(=`jX2mO2vNUi9Yqnji{k<6C6dcpS=2f}f>#(*wzvi3Qlik-fDlB@tul86T;fZ7GmzoHt`Fq2WBE_meJY_h$bF+MJN}wGbVLmJIK_S`8`HKOB1)uef39hLtWQTw(IcbV*Ro2}_-}tm=N858^A151%4yfR$c0qd}#%u9ipsBj)VXU(q{Z-!*y?pc|b&OsCM~r6ih4|P&>)qH$eLT5A=apBv1onyPg)<75uUC8`|MAW8ZK2@|7F(`=l#2d^%@oOR7m?`f^|IvE&?@cnghLjd?vDjE%PJCZ3BfWc_zDZgUA5@UVgkcp@EL92a`F)Twl~RWD0yyHdv5Jjc08p2IbJBkc;7j}LW9!dV-X&;mLf~-3bqtL(Z7SJm0UpXtVtkO@iLDSDP}}S?G_B`I1BxMDXDk_z$*%Gqjg)N<QgZ|M2@u>@wP1wZJCCBFepsi69H=ZFt_~JAJOrYB9hi~B0d7|jwmX6o#i8e_Gaua>|LQ<xVyGD4Yc!KEn~;n@f%|tsSj_na+Jf8*%!S2X!=}{x2b_1_w$@D%x=EUB}VO=t5~vazFV9h`ngU_2p}i-Z)_zyRaZY7l&~iPBj&}u*M%UUoiA7sPK!5}cYW*m>Vyhm-y^z~h_jt);Ye2@J{8<wF&&}%IdXGuu5ssAKe{}%vyK>~Hsjm=$aWY0s1S$yGMFTOOA=U}7=N{XM5JczoOF(_|361DF-p2YA8)wA6jRn$fg<V0Jb@}5+QcHKWWSiR1RL**V{uCD3Asi7NvUXvp*RLZS5CITEGdp|rwShdZkMxc+P=*(?x9%<T6|=jh3oZN*T&IU*<mmOI5vvhn<IpKe+}Fatdo*L3plgfs=Jryrbt(tq|oDOhehCt*;t7rjsMlBMuMI%PMpSYFMt1kcG=V}wSl`6;EpC@#?LkHm1x)O{Ux5fAH^?1r>*ZQgdmtP_`*LTRMax7k=0fI&AN;9V$FedB6rDL4^hQ3*5#xx{|Rf~y}H6z@(^h8Io@<6L*MyB1HgEx8Tii%pa<~4>Zc=XFcO!N(OR3J@z`kzn9AiQAt{5=kGazX<V<5kYJ?WOo+ycHdFhH)fI>5@x6vv{2pPX?+%yz}rdXVs0atxJwu}4!a*pQ{<&k4ew^b}HZ}^Xhc0<Pz-7kH~vebo`o-M-q^i8LEoYq2A5dX}B<elcVntj!`9w4r5<Eca)(V%wrTKN;41KNE0XTh{lO7bN6sul6!h(-e!Xy)S)H6pNMc2*MNQDV*3oL&g4={XWkiKX|5c!|u^@A-?%I;p+B_E{d!AVpz7euTrk$iY_VEG*q%E`6Co%a_%DHkpi+3T8TEzXC~If`89!!8pOtPchT(3eWodX1T}p3qmaT&<-08(ILEf0xBKCg@j)u>_H=jC<^P2<wEa+8!i<K(HiQ;Yq|<~`OT5CPd7yG1y5$@a~Ok-obf4Hh?~-#Kmdh{EXQI(zZ&YkJif<L7Lj`t7R_(b#V6@OXA@FsvN}T+jWd!R;G7`ShXv)s(zar|0ASQihSPuwXx#+6uoMjTZ_UG$43vpoZ3=kQz-f4|X=#R#q!_MFT|e9Qv(Vth#R_`8whrFF-FLGnEY0A*8@}I38V$Syla1PkR<INIDxOUB`qGvOZ^c<dh5UL6;`yFyJ+|n&r`7yF1Wf|{9%bbh0$r3)n#l@L0Rrp9@r?~WcPtflHZbj8$|%WYlB0`;2Z_*z<fMV|VOBFEDZ3$)ikoN}`+m%0<#>Y4*ct`hHbB~*UOKEmzyy8Jc|5kiVTYT#4|7<lB=48F{R_@9BTL;f5;$BKjh?hnUYC$SBS`z$$EcqtDW>?rZfO*rBbGa6>3&zH>`yeoQs1%_=`;{;Ca+->!)37Lfj*#3<kB~}e0hFbXg>4#7j?AmSG!VQ`s02(XHj`SSOciQerwUiu9KuxAySE?))?|I2^(|-7xI@I=5!+=BPK`bU=gNAdV`NBNU2^9g;g)1|H0`L(yBp9@>1UDg{I%6l7qFI3P@D=SVLr%d^5~^ap_x{3l(g8<{*r(d%~~vC<LWTWm;{*bqNJ1f(m-+O_yl%qOZK!;MK088GxGs>d5i~>fu6eM~*a}>yz2M?S?)kxRs&Ciywv(pvuW+CKh1B<XuN$V^AbMzZ{Usyb}Xxm{h$1<!5M$G)*QZse6=s)IqbLfO1SXqnUm<$8w2&>YDKT@1B&x6iMkPfn{Vx`-}a*EoCB!pDarlQlA98mtP@0*3##`!`9gH{CbAd#f;cY`xg4pT!b{yD-q}L0IkPj^OGLqDgHl7pB77_v^N2=$G;m*r^HvvJDT^klO>C1ZbfU=dLhjyZax;|5!UQ(Ng7*w&3|XdE7{=M4q-67+IAc(Jos>UNT}ZeOrgloKYOlTt1Isbnzo;ZkKlF5aQ`AoF?x{!Y=(9eztgKJWV0(<6_!<X9DdE`nOm_sEJn7l2B`(ZOCx`4L^@rVckKKh%>%79Ucw;VkD3eZ6KS&|!fhsG*=Xo}D$Ah1HTGh_`eG<=jeE8t_!PbfKXgyWHx^Zit68HAez^M$D`j6$Aj56iD2QCdspAF7Y{#5ten}SFJY{C?duc4L0Sp_XQCzZfQZ5yUQG5RXyC(7n!`rZtxfdW+I8S23#oG-;>am9=%f1E-CQ3nopU|XOVd0xH7>S<s5G~*Jhf|Xgj-^@9JHN#{RaJjt1gA^UoH8%QO2^zTd2<YGV9=>J-2nEu|69ec^ct*xWE*MHqzOHG{Hk<Mg1d1=23oCLvhzc$lVP_m%c4ALzbj@!WleDAY~0^%Q%=puHDHbkv$nClt`;P?NF5zZCKF>@KlKUTtBNo!3K*>rv{RWK&Ii;{yI!*#4}vF2c|qqCC>}Cs1ZrIInZ2N(>QG*OFK2t(v>7=7zu@e@RI!tb^EGssMV6ssRfc2KC>SSUWs>W_Uh6DWx3V*BH!qYBMvEX5mM@&AAGO~z=vbLENKkF6OlGw^{AJZM^YLB~bD6c@SoQ%DK_D5#=L^g37wPV$6`@Uo+pOpOoI<@hJ}~s@$G{OoT!ut2moNQ?$4{0|_NiTY_3F4_jmLuj%pY7czB-?2tfmVr8+q4~cqhTq5;iwR+-}XU|CH3-c8VSmXJDz9h)$Fz=_0ho640&|X6dY%S>6!RM!hdj>~!1)`GgwBfke`)o<*-WvQEI*v3&x9J3X*#KBU4&K*fH*Ce4~UTU5H@a0uc?%&&P+!qA_|5{&aVO8h!`V3{=RWSpKlKg10_o|AZ7@qETiw&WuowL+xscXW?w3#lH*pU_@iRbKKUa6uJsmdvax1#5FO<AySsA>>qqyxl-*uAP_ZlHlP=q6tX6?zpniIS?t3?M29$1us_Bpv@ylRrJrLRiU<#g$Y7OdMMJ|kz~r;CpM252mLJX@i*6(w$6r}xsw#_&eYuPi}^@PkM<HGsCXh}zls7PD$4y@dDQAfJZ)%n6e4)>B7yY;FA6S^)TFSvaNz%0tgx8aP*?6}xJVL@2_7A(y!k}{XyP=eNt*+=e^bMVtOLDJcLJ?OTy)B|M<fq5FRF@-?mZz3Ap;&!;jq>WA06L-p}N?vO-6(32nQF!=BFKb8nTcVkBs6^o(Muq>_(m5$E#e}ps(`UY;Ca3Bid}?tEON+Y=PDx!lwBawBM5#*TS!oG5td>ad24WPk3&#0$$vP+$_WE$1iA<T#~glu>5n}r^75i;vhU@*aTRxjsZTc<24Vz22`x-iUchUPpZ9E<hT{T{Fco(bbxwACU{!0fPg$+KjQR`g9H!eHaoLhK^0tDEj6!sV22|^r<sJFL|U1_7RiKi=A2Z7=kpEdFd$Hnw@`sL-;VusP7)b^s($9L>jtSIyBeN(B=#b%yJ0mA+jz)<<xvF?h{9$KVBPWWzS_j_pFEhoj>M)~E<evjMf9w~ls31S@!|Fg_{Ph^BS#Q>5JA4h<JJwHO*iK}lKb#<PuT7#ehY5br$qtexMVlRjcAb3xnn(Sv*D&J^diA7HC7#8cdUidQvoEC9$Sqsc7)}43^1^9=oYjcV`!pRiB6~NeF92xf23uRNrfzadspn+x@ymTs&5;Y^)cbs4+-6HZg*f~0M<DstwjM_mJfUStFtHj9M!f%nwO^Q0!l;@2>nq6NsZ4HRB}-{R8M4BZrL0~bw}=i##EB#c)g^9=BJ8Hj^I6MIkK_Sh|{$e4((9(IMO9S?vs=~uzE4M;{@^hxU*vBXg;=RFxk?{9pbPJvDd=Bj{#F;uo1}+L&=-)%^@!Hl!}tKT-fTfHju~<%lE{NxWCfdFQmrZRHI|BHGKDhKZ&HI1j{c~`IQ*wps1HxK}z&nL5LhR-5<f-+Ut2}H{tUtE8I9*-)L##03&FEnLxXmH~>=ncT_hGSHveiw~awuZ(hIKHax5MC*whgHXLapddUe&T}n%g&$wJaovnKlmGD|Hjt2gfC~zU29_6oOVnT1d<AC!?1=`51&~#$R7b-=P56(cnPID04;Ce6t{kfk%))s^-PiOCaH$y69>uhA<-#%lS^^*FE42>w^%m>{DyXCIHv$Zjl?$d143V+u^{2TfVc}JL<J?L7*?y&5G0qvt2*N}g8hl4B#Mzz=We=T&X%qRgfIm>Z=4BQnl*L;jv@F8E;5&0VH=C?@81HaX6RD4V(Kke!*LVHo2F??wA6g;{iZf+MY=zY<PgSLIYy{TT>b;U9Uhh+$+r5X;i1y4<hhv?2}xgan1C;e`7@34AC%?=vDWsrjfZsGLlHi5^*S#H0EUOa?*eG<uulXhpHLPha5Z)>qSlMnfNpF{YR7CQQJ8=1>0**1A8mu|o3T63f{^p<3qYV{%6s??!cS852Z!=%Uuc)<S3N}a;jQCz%Gw6fgL`C0q&WF73<!bol61S@M>$cyuImG4F6YJjjXb529MCMRn`6-6V2%}j3cn=xtJKbUlj$w0t*1U=4zSmt8U_sBL3$cKZbp5mlgZAodVQSVeFF+31)p*~#h{RS)sfb6K8xB|ygW{m3%C6@X&$PbmUtFYB6kjk!nMO`77g@JKHW<U(v`I+b8UJ45S`5dIIf#a`l)o>~S6I`*3^hbap_m*2~;1B0-Zodgie%US2KIF|!z_-Z&didLT)KxBnJj%Fd({%KK{~de+2Ww`(gT5r1VD_P+uXcy-)<EnCu0OGrLS)U!;{Dw^R#Bonag-)$mwcJ!3A%-0;mo38$=a4gTyhzALIxK%)yr#t&wS<2>5a|$J=VV>mUi|N)G8gb?y%<}F~WBBv4XW1epav+LKrCj9hSM&oNm)_zKatx=<O4{m(8i-Yu$8(0Q-p}t)Bp4&5%LeQ>r=be37~EvFzL5XENcNtZ3;vC73&$;g`v9Db9ya<f6Axray5XW87<C$cX|?U$?)8e~q+v3Wcc3UDcMNi(?GXYmN!Fb_`8TJy>)r-5@Q|PSlJTi;+?|uTq?gnlP5+qda@R=x`|N@^FC=jVI>z_w$Rss?KVicol9(_=SS&R3TX4hGN?PC>|pHC|W0Kyw4n>K&n_SFihiJ42KW9V#r14MIOC)Wl@)so;wILJ5A{QCppVeBI3E5V0o&sLv}*P4-S=?9P0_1pibu!%j2i5ZlFcEq|`pQdV$~DeSI`6Xm8T*5%kiZ3nYzcx|XmicHSttmz6Be7w7?0G39ENn!j27Ptw~f9$nc~`wVuJ&SF*$lEg6+36l;yg%>v-9eMQadVNW&oc!)-vu^a?Gb@38PyrI8l-T*~2Xb}3j{Fr>1$t9nVd9n&v2cgwT-Hz?Pm8b1Y06lp?32_3OgeOWR&0Mo8@S)$tEwz@xqh~IZg)Cfq<GDXt2YDpR({b3ba?6ODD>tLT0IohEVkCDypgmV1qA*|(o)uJztl)x%&Jx>wECl7jCA+_=0s=eaY7s6lZz6h6$x3n6Tw$A*aC`BOOgmne8VO8aG`UyxZ4WDAmt5F7xpJiBt1)rHa7Ai&ytqQT(YQjKE)_`m$iLgC#88KQQPE~-XH?pB4NuMJNVP2yTryKmZf{-^1G6;_=j_;@xeCQw8H0L60v4oR<$D{i&PGa;=UU3Fnv<kptFzQcVGRkG68$HHiINTn9AS96QsFC`8G3x1xfmKp{(I=-_(ksI`!X4A!z}#V>yxG<*y|~jYtC5tL%aH%eZ@C;juwyK{jKUC`W)1t(ngMMQ1Aez(^Jk+PdUu6>$QPsgX78YIKW=oBS;$2S20GDER+{Ck#62_~r3fkMD{Qv(#x7Az4=^zOxYA+G3E9H;_*AM5;^$*TODHizspcYJBiUHqNZ`;sE-4dZSyBgAd@g+~z3|n|+259(gGlH8W-SkQquY3xy#>(?HHvo?xW~(I!dFYiy{lLWxMt4Dz2Zsbp?jt01&2T(0+#79e~8&N8|Hjp<!x6%XC~EJ6z=5OQYO^{5yBwMtnt$)KoYtF7QI<$c<?Qlun@eWCqeyPIs~yyPJ$A-*5yqqBX$3*O*H<=eqPq9JAljY=Oe@FybOt-G=`GqQ*}%>kOLcp{`Pu7xHDd7EVqldTF+{?`uI6+WjD(KJwoG0$2H(}_Ow3HNv+{hCa*ego^D_OP=0a0pLtOr^e7_5nV>q-ExKxk*qWpAO5R4NylsSF^8O*5}h@ViqzzI84geCYlYRSt}JDnR9p_YZihil1NW%Bw_|0Ij)?8)QpB@jP5k<+I8|pwA0ToHv(k%EBH7k6@NuG!X>*3^Panv?TN!|%Au~hVOnP^(pvhiI4IBB7}`>c_Q_OIxb;l*Q#IPS5w}x1nY;v+=lxp0Lt21F+mA73jRg8MJc|YBw>URSU-YLqni+K@Z_}{LAsxZ~J8Fz(0EpbnhJtQk17Ll8vqMpdBJhW?4ci9DjXLO9trU1E@$sbhq{_*7D4-hdUH%vUn?@NH=agqc95BcJxGPVk_*0noU66Er4H6uD$zOcF5wOnMMkYcg+nwX83hhE{Xf-9)oq;yfIkB<?ORollR+b>ajYHudZCbXRp4mFJ5nWfAC#NX@AoMyHR?h~dKr}x~gJRyJf{W)5#+s6Reu)skhms}<BanPhlHv<i97Vsxwy6_k5xmZj&29M9FKgVI73zzPcz*>ogQZIyr=Z_VmPa3CYDv_$qN!5(VfD9vR3``aYoJ+Zwn`H-A6uP*%a=x)2C(XkPS-cfm*95m;%=BaelVVs>DizXY%|c@3FUxT=|=H|T!rfiS*}@_L}efz)@l<kJRjz;8h!!anMkhz1_rIT0p?MTv$XWN<Su$$pYrS8Q2QvWAE;E~dnm`Li;+%$i*iI{gqNO_L*!m-iM5wt3_#g<b6j5AgP>!lBlY6;p}LyBWi6E<Nd7vin>LB5*9;$j6+Mdl`Y#5+I->C(5g9SaL^Xg6`M9Cwb}B|T`#UVV#FS{~*bqEEMTS=@LsWJeFK%WsvyB^BCq9F?BT3%M?A978sI4c>H}n8n&Lk2@D>9?sUXNkZOG%Ma2NErCL;6!u!l0i5q<8fv8t8JbrF|9qOZL^XC+N@WQtEJ*+va+|%?~}bV1#+I=vm-z+2DXmHP+dU*EgookYhR!AX%H(Zj`XX1&Qa<R1#$QluF2O_W_vzO?;g|Rc0xD+Jd#Lk>QRL-e68c^YEv!#8RYmmq89P6n?ceZpus;CmC4LIV$tNSz{|%OT=)4i)y-%Jc#p1dP2>-<dS9mPLIY@UZ5YBa~_yjFa3n@unVL?B}pmIHSp<hUD?GD0Cv@C3AWvxUg%F)AEzW7M$J|I-nsk|Bl^>lvlhwpwA6`iw;9wN@2nL(pC0VfDb9p;?-+S;hSyYS6+5263?g=`a`w%zsoWpZ^EaG*nFSv;6421XF5?|WSW;2V)eW*h4Lb&+X*Auepv;SN$)p=_!~5gyxgVl?9(ky!pW;f*T~CiOR34D}S&8AwI@cKWRe`Pin@{(=ER4n}BzO7#zvBDX_YWl3@Up0VVz131RLrPSAC`MY3$UU&y=4w!z=YXFo|u{Y<OWnea)A4in6!OfkqFNa$(+sH-hipfj``4+4Y$<j7Te6AzlS|S^l^|k4m8kR9_0<4)-r8wo;is62xofo1_gCvJdaSecXi1~I4|X#hJf%60dXgej?U3U^GS;|yw6@l$F}Ut6alt*+!1*c8d2+N3?{#whzGJW<uUZSg}tv#W-sw_Eb4k%r4@%ko91VZnMjRt5+DsTIg3r6b(8mv2<k24d$XL<mtGq%-alb6sMbF;xeJA4{eZJdVZnr8%7<q_b-q0P*WtnqVnNnW+3KV`4uy>wRSjY!3$QKBS|4<inlhLbDplP+ccPw8UBOXN=h#+Nob_AO)@Vf#fiM6!Ocy6jYYrQ{>(Ui^{h#~MTjHx>IU3?Xioq)M3x69DR2k<p$$W_FP;B%lOY(b#M*7*}5i<>D$v$=zbZcUtkFAOeMd$MF$fGc3S2y74T3nnI590#a{$~HI-9E<E`M%oF0&(;>oV3~BqiQ}0BLDAng#HNY<OK|!<7QW3JvQN;_as&od4yFppV-Ml`|}D&Xw&2dKk+a=^#}0kpUIxMB-(v1O}mMC56{@`4dZ0P6q@UZefH<s<m9^_sdI(ql8THUzf3ni^~fd|Mgm7Cl0x&j`Q^I4m5Hg1t2&ni(-uk`-DtyKH>1apPUc7sL`7a7WbRIBEKc$uTHk2JR-OcyvtN9f_nkb!0<f@s(I~AQ5d{$UUlhvFN!V(VTg-?Iw%k&nhSJU*I2+ybU>X{}?Z7zkp4o;1_`isG(pzv{KUgO$7)X#!Es@XVeCQ4qna=mZcrrZ*ckg)+Lh6AU@~9EY^CFRCnS?pJ8=8_6KqyMX9qBL8c$GQZ%z)4!A=j9v3r^sV{xRaDB<j&UW-%ltC^Vv}rlegvWupP#{z%e9{{&Dl)KAK6FZ&`SPS0x$OQ)MI=;C$zO<}pN<Q@xv2)N=5`IRN5i|%eiM9KXx(`C!vaW(p0(<tP!!v<!G1Km2o_xkEJ&U8<*eT5zSX{I%-Umk-s1UM9$S|<&e*GU`h8x^AmWejYY*f7sx+YM0}DyZ~OR$+?B)0ck#h_|V&8-9}x;I?EEfYNhnvB+&LR6mSf?9-9mI?}F~X~%{x+ZnmTU|Pc%bd(iPO>(7p82fU?oh~p`a|{y@MGdtmb7oS}nT~JU*w0{PBc+``-ei%wt0`rr$1Hle;eD=oQ4cuAC!MNHCuvA}W`q|leFs}FkSDOOLDH{UZ0F@LvPT*X_MEiTffV3Fv5nVxyw8WMHsw5M)tBb34;C(S?+3LqCq!ED$yvbil<CiGOSdqw*Yy|+lbqjbY9~&W4zweRY5p+d1f7i4h&vacyyc)k7GQlZ^_S2-Diu1xq;cLu!+S@tw5^DxPM~=ls%qPh0rD9g5g9}H7mm_Hn1~o?W*=~f`6-7_v?uoz`NEeuRhTyuN7iJnZ&N)_hsUbXxL<LXJxB7jLAq}ik>MS*HAT8lK{7>p<d{M8<H7GQN}hTeS7_Mw<@*nLk4VcW%6AZoPJs@c_RN+`2?3|b->ubQ(@+sKE+5*GN1z_~VZLhu2qd^isq2sZF@=YUM6<db3l9_na0B0=$OPT%z<IVNSY&Ra{+d^{y#3-{nkwxDJ{F^~+cFvK>i><^iLkt@#*Be<vmpnwShVU5R-y26Se)Or$6RJq#VL1M5fv0*F~?S>Dzwi3GLkSQp;>F!|MjiY^AijLh*h{)wBD7hx~L8S+G2|+K8K4bY_X%W`~YoLJ!(T%h<0m7y2n<-y}ctl7tRd6%f7GP#tNeQVUyqZ3E0ajiS?D1F*h7;Zb0EkEZJlp5Bg03qo-f*(&Oz2o?2nNvWOy0wKV63Kj#bFY#^kKk6cA;58w9yTU%_}F7@BA6Yt%WEiiNU@QiYITzo)mEGprC(6gg>gm9bbw<zH^L))3bwQM9>g#lVlg6WzLwdcr76AmeUW+TgS4n*-Vi_MwQd+N9+ai&jbS9-?jdF#=_x&wfW^_>k*(zd!bASr>p-atno5{5H5z~w$h?mn0><AM1|hu7$HH~tNOOJve0OeXSz1pIt~S=G;XW+6r*5*cY4H$n(WOS?L$TaL$)7QohV8w1GNfc_WU3)O)GQieL;`)__Sqr#6?Xk~(J7KOn^(PIM@N43T(r|^UfMIWu!1M2ndwPN}GY7bJu-I7#fjJ&u;r_^qh1rUo5NQ47-X87pue{J#!+z*3agh5-*3B)gz$X94Gi~&LYq|CJRqa)DMk|98V75|OdD}$Z;%hTLL<sDXYKVn?lji=mH>T8MvF``OKgltD@p08~tCBBoX)xVu4t4I-XXR7pXrV`Wq_TBw%ixC|ep@@l~b5x3MKZy{-g$pfkqX1A%JQ3?PbGQ^dkUxQWte8T&3n*}Tt26$su5B5VB`!xe698gMQhLuLZOi*QH+2aX{ymhFUIPTQMIRuyUZFZvzurUyHPa*v$=rN$W$};1Qdm&Ff$kJty?r#v_WQ#Yo;nYtF3i$_xI(8wE9!x`q>*@Ud<<o{vn-+GDo!it@p;9?qQzr>bm%xZLYVH!7M!(+w}{m(QLwZN`7ZB?`{rgn4j1(Yohd`-eo{QHOpt69+j`VpKw1s&zVga<je=eV$q(qaEilq+a9!jQP5tl=1}jc*qk+i@b$Myd3DM#amnoq_Haf>BJLlZsg#$eX_z5ch0qKvxI{9Md))qfE4_0KW{RQU)feT6Rw^J^JQS}&B8d2O$>UaMy(h{ivTEMD|2?QRs0WJX2W_DxXBl9Mytz*h$Li{lR68QTk#X-1Goru52FUotKbTHL610!ghdgjjSx`~GJspXp)p5mbGQ-)H6(Ceb{xVEm>8x)E2Rgp^1Dc7!VdY8fy15^fyZW1-C6BA9EQ<bMORyi9=20~cZB;&Y6(6dX^Is`#@+ORm2I0yV}5TOYgA+ro=Zc^V_Pr$G#c>ZW|=2o;)FTI!-VIOj5A$vhGptG`dPg^yDfsEDhrQ-tm6;>gimh_sPy5pVE52gS&tR5VQRSV~rh5-{(J4erR*Zo%E$Lfggb%o{-r-~!TNT}yP&9>_D$_hO5!ND89fdq>c!SO}AN=VT3KZj!O$|%<jkIt^SkZ%<Ib3eJ^D2fh$P}*RR*s>}L#wI3!3jWU7Vo{Cf-)8IdQUFr+?aN7z;Bv$E_UOg1uo{gaj3GN1kMZ>N^cs^u_0ME1p!#{v<xlaiZflDRulmj<FK>{C*;sc1;=8KSTAy1ftZ>rcBTX(Yoje#klS+FdiOjagmW;y%Z=+b_9&eA|<2hw;cap%TZP_GVS8sYY;ER16Qcb)PSqg-sgGpGL;1PDnyT|6HS1j3&mc{0dRlQ-!95+?cNyV?^?8Ui!HN+wCh3LJi(4O**OYz47!LJ=3HB}-oD#(#qi8emXD(9j|g)(zJ)hEZ@%GR3h#Kq7#qHA^P&WahB%)8~?{9Z|l3f!uf#eu(usq~%~Mk1Q+r)*U?dR|+K@f{07pkP9_<3npafz48C9drNT#-hgPbfwWNFjK=xs}jLSizprOJi(F+m9i0g3mzM!f~KXVA)2WnJKZA>BQ?kMA!VOk?#k}yhb4jo7OdG|ZwnUa>u|F+Zl`!k$?sYsW~^|35^3pD*B?B4x)OIfz55xrfeb_R!QW-t3ky#g?_3e&f1~eXJkE>yjJ7-%JR0OFjQBdFglAGQJCSl-#ZV-Z0TJq7C^L~VFDB^@@e%7x8U*PBrf3wwwKr8sSuv+>g)&v{L988iJyq>07S(Qj(1RlSi8&0)nRj3?6=KGLKd09mG~R46n~(EC(>efOJjMd(2D1$JpqDr)u*~d)l&((lD!BjyQ+avCP^kLIbqx^A`$r-@_EfH<M?3Gxh$J;vGkai$t~Es$?+ie#ybQz(RmYZp?m5TcIlIa1LY~+32v$BY#Iu`9;bhtafPA({xJ=CC_JD%mp<|ZOV6A+gWr90I4F?EdjdY2~4!!7*008nz$!za5X%aT|^m`ou)Ut!)E$Ri7(^xzQU7$9tWuJbL;_I=`f}dET|D(3Dpm2Zx>8~9tyi@je?t7RLK?t}U>`jF+zqe<T^3xN34t{PTQlvOi7DN>W#88UsqMrjz)4s|e_PiR{#_%iN)Izi=w3_jc8%}l+232;fg8u5>733Kl*Al#9h>XvGPInpoj}T#&7#5{Xe7{n3gkT@!NT>3+z5g>ZqD|NlKMwOH%!PFNegrT)2maKJt6DW7&&}0Z4pxSg7~LCj%j*YUR)dpMfGf=Aa*SFQuBG@9I{RmO@nEB@3uNviyY?{oV_4ZOHAMzNjLh`f4LQ!8w7GgYOXlKSb9Hk;`~Mt1H~o~)vFHL#!jEaPHf*!V89Az7%ONr{J7LMJX>|90GkL@PI}{DUbz60h&b`^?u5MD&J7G!Lf%=X8fbtlF@^P=}KN)v|Vk};&)t{#w^sr+x!!LvoZ(+oA*@`d@{h8zA&>3vZSQ4IkRLpI@Re|kt>C#xU<($ziqJdv!jy4Sdo;lE&=H}_k4$)onTd1ls&Is*xa3J2>_iWz6hJ)+%dp|~0bsCL7HY?T<(!PIBMGM>^*%Lzpin5eF6w(?ncN1FDP-thTry%_kgm)N7>%{_Bx_H8H%7pP^Lf}(!f7A-B+!8?jQ%bJ79wu)A7dKfC6PG7K_J*Zzo)53k1d>x#n5yI_(W19N2a18E3;QSr<QmUn6*;<MunEXJzTf0sJw5oS@^-kU^+)fldHo~+H{YJb8b8vC4(+pZ_J$)E;nlS18p{|1`nVzqox^me=`-*2Id8Lqo5H<6s=Zn_gQ9cGORLF+{-2wztqR}-qF5(%BHIcm-BDC!u5GAjW)}zvbJ^VdlXo>w<-}tazMsB|SdF!0Dyrh6nB_={>Pip_hY1NR!L5xJuI3|m6WA5d8HQgBNu=6w=xc!54`j1_G>?EhGT?K#m0}2|7*z{IWV>d@XI$E3ob=O&t|a`NURRce7L6<ywfm+yXRl&{mS?;i^)!|`N-F*Z@P}YwxAe~Gc#1^>&zVyOw$%+g&7>*v4<n>^Lh|2?2)Yz4LRd#oAxdTNSgPm*3P9Nb9^J3eAaI}?R~&sGTr^-NQp?f~j-Xo@)=h}Fqe6!v04D5OAt`sPdnOQvCJs;vV}3#EMbp!o{QQBQ@MGA9-J%cRamQ!d;^Xc2RI*=RCpS*LO9mk7j?3Es{$-?OdGYyqGkr;-=uK9b%NRw7Vr_ZM<7PwLaRvbn^q7+^Qy*pI6LxE15FDsDY-9acwoZtdc?O|9QfOXYn0`bK2J8$CDZ&IUrSm32HTreZ=Y?a^!jxS*wa0??j<i#%nRti?ZCh-vvxhWB_)OgUao{t^bZtcxU>gxvKyYpvA)PFDcfP*E9AgDi%<)e?7Xs{<WR$eB&O*;Yrea@#&f8uwT1IP{yKQ`hsx&a1MefXhKrv!;nNTJ+5IeN)il@(Y6SMNO-IJwuLGUyAXgt^uxFNM0eN84kHqjTwN0^oSZgT&`j>GXyK$iJKHoccK^67fN{IS`Ho3>Z`e{)VBJhQ+Kpkv?|iC5)fb2N|Jplmw#584?r5pmeBYE6?*`-3I9WGQ@QH-5xAp0+M9YpL<|AfIM&%%VS9871<nF`zS+aWGg1@49R=TS~T|wGc;qjhM8m^~YcZ748Wiq|%qTA;pxTq-?%=s&-M#?onPfZ<Zh6P9mZ*3*2MiY?@QIDV^LefZs>?OujfbdQlufcMCV}^pwKY^ags>lvA{UXih^J^L2;iidBO%FQis<&RBMnp+<hSQ}Ih-S7tQFY*dF!_TX3CC`gwlt*%%t2Rx8n))Z~Zhp2tb-6Y)`M|at^6O^%v#*`sm)Y5i8y9R#&Qva^I_V6uz898}inQZsHd^#aDCzl;IcNb=E=kLnc|K0|s*2*5jW29_RFv|wMd3ER|@X^z-D$W$DA&nQHi*{DgRb5*MP{U9$6yPjPeKPuK4g|sU4jv8#@E3Ec5zyhL(LG;(1&GXUVk-#zN?_2&=M$($M{A{QY-GR~fljcQI<1)aVYcf}VC$ks#<3_JJCtGFi;2*<qpVmUf|pH8s^yZ*gy`{YjZw&aGSACERln`?j!5IeKLlh!vu^1RHJgTiK~r3Dj_T@mqm<GmF@FgXhfNCfFt=_H@BnJ(p>JX-Y2@MxyxpR7R6fk8K?PCb3^-12*i5RgwTY*dg2Ll44GY8FDxtkdo-2uLu0QYYUB2c$b@hxAqHJMr!Od}2>TVAQT4j1=h1itO9qjxB{WU8O7p5u%e2dn$qPLV5jRoBvdO0MDTNt>3!7vXp$DJBlOA@7?SfnI4GRw__yFW=%kddSaT=E1sTz|n@6wTUZZ8^FiGbpc)V^-^Wr4|q3W$@t&L>aS3ecktTXptu{%AB!!wl3*Eu5!wBw7F&Svb$!Xo5q02icmaq{X?CLJSdIX5AykAJPBwiXL0qMHBI5@#XI-A%m&N1aG;o0<YdVmmbE-eip5o)bY*cFxFxo6z#vj`$S9f?R+~-Ik1(%2XdHAvz2aAizf%!)Gf!iV(SKK3WE>}u&t(hrXtZc_IDTt+*hr7i#!6%nl8yz9%&__FmF)c%&iz3mP<*OdRB#3eb_(sMXTQmv5^)L$KNDXUUv~*5!o=1!`IIKJjrI8VU$Iu+cY#mAfmK})QL*cXE}Uv8x}*a?<^VF3?!kr7ejohUeJz+^k=}gF-3(SLT0p#*YSPGN7O>^JG*F6z2Q0C_Lm3VrZs5nneET!;b(1+|o<#X?5O!A$AurTTMC;x`bHla=9I<YsVoXfX?s1D{dDz&ct;SiY<SY9v*xo%bU+ghc(~0=tDxqX2vRo>Nw3C((T1I9#jp|Wg@3OiQW9UFtc$_=<07q0KZwPj*dd%YchDYtXx#En;h|scTpvY7|i}|U6V54^v;4FP0My@lCOEp{HEO!<BgUw(LZf#HI361ur56_I&$%#~;IqjJ@$eof`%16dUWZHiUA~(m8-SaAVi7{LzbG|SyBdi(@%ta(D@9y2i_{z{BAEBKxJ=f>6&Mp&dTuw*#oKSd#_?~uFYEn6z+v!!EQJ9CTE&nARBz6@oBYUAh^kKYRFezwcylG5sYNxa}=2v0UJF=kr^ZHcjzB~LE{q|jc6Ie;iNwOrldOMDBKhXNhmU)$`NUbHf@QAXejrLbtmTe%+MnL5Ir>CRTcs2VdrHu!d*ob;+LKvl7cc3^x?-~KI9`oinE8;B;Gbd^9m2=-JHNwM%O3XHOOEfsc9W(gHth=%-V`&)Iu2G?l_6N@MK{P?32~XEC4YqA-bbu-9Em+C}jdChC>C@1UgnJT5m=4ap)3oNGUF7`sVt&EPL78{gfN|5GA3zHY36kdq`3{uuQ`R5OGlh$+ohw8SRXRkKlX7>v)W6>!k--1xL>OGf`WP$i#Q2maiGb7B*TgKk{-^HQ2MXNEaOeK(+Tan$Nh1JEh$w{LVJxbmToO|5v<vH%Tpcy_nYKB1U%EotlVvwe&BtwtU#Zd{qWNtg(?0r^@oCO$V%TBZr1TU7s^Te2KAJUku2j3D5dIr1RSNXSmJJ!6*`2C&nx@Jw>F~y_c9qEHIHH!C=%vi;`QOp|>EwvDCob?GI{CkNYNHTMH5&P)PJA@3z+UN11;lCRYA&`)zirnOS$RIF9S3^cfkJl<x5%tTx3)_v2y;!Mx<|5HMRt05MM_r4gyoP|O1pWWLhFD0&j$TnSv*AY%9$rD*zk5pfTca!Jiz<mujD6OV@|x8$Z>sGarsHy_w|^alil<IT&HUN;B;dz8?dRqCI34!NRJQ|knlv1X2Uo@e&eC&@*YT2b4qX@YJt_ooG+RRXmlbyOCEujot`_lBA2f9)0)HkILa@NpRG+xWx44n;YUIUV47cygp{_M!k6`U`WOC)Y-WRzd9k!jae)O5KBNx!zJUiw5e7UU=bq5+%NmNmvZ%YwA<>S51HLy4&i@J(W(Z&a{p-qzwnkU(!#syxz+0;EaPxhFyb@+-$2<sFPs>;8)KD#%;Uy$F1o!NhmSJq9vsp;^-sUbcYoljR(>9-Vsj#p>&+n?QvS_M&A%d$D`H29Bx4@*5UXr#WQLU;ItMW}V8DFNnL;#wBW%E1!66OnC<vz&AnC6Ftj%_Af-2Bn0mL3NpHN=JtZ5v)9<Qw^|#Wm<XBWxq^SLo4nmT63%3Ef-0W2Pt(<Cbg&_0L+kQFSFJk#@91VxxOhYaH<DpT(`%O?L4N<_+wO-uOzwAARU%p|*?Ej6g#O)5HCSM%2?W;rkFanfn}Hz&0fKA<70$nNTQbMK@XbY>8}7?h-Wo-kXPu{$_ZCT_`#29s8fMD{o2qYtr_R6D@Y`R;ySiSwVMDLo%h`G+y$rKfCL|;D=7`vT?AJA&0gHHcP5p5|8R5+x9A;`%5CW0=(qGf3TP-jgy*ai&UY6T&q{#0ckWtf$q?jiXKn&MBM!~JlRU5n*sztf-GKop4F}}D}&_S@!pu_y#KjKF$x`+2*}}|Jkv`KT(AApr(S_2NW|;Cyp2@G%l4~LSzpoAyX}Bgo+^&Xc0DA=X2Mr4Ea$%kK(+dW#hA}jy8&rg&@?2Us2wV?YW3=#lJTr?Fq`nB>EgOpd_B7HhL4F+SwASlj3RK*&66~9gl}GLi7A~Z!rQobyFxsgqkE9nj_`BX3B=j7N@VV&+FWZ=*Ei42-f%pqi2T?AbGTbFL51LfC>D!?T(MUl=}qvEaHFhvonqW>XCG!2dnzug6$f9fE0Ev-*S=sG7zV(V<26NOzffm!ykVyGZ>X9s6OqT4AU9g}O|zH$ZXb9$S0sh%T}3hxmHGSUK&5@w@_?3J*fVE+>jL-rdPhyHmga>jH9O~u2RyoVod);sHP8KM8`ptAg*9y~b4?OPKDV5nx^u~WPBD~oE=#VXJO0862edoLhOH)wii1=Q@}?FiE)7{_2Vv-uDo6(vkyT_pTNNiQwqJJp)8tdf@kuv;dMwqx@+qeb4XK+6#Tid)>Kj^ywn5kN_UMQ{J<=aeEWSv0RB??PQh52YZWA~Ls?8;1aTK<r7^j2^HsKOZ-<i(=#RZVvgh;Q#B|M?^yUda;>I>gRn`=qUBFy};cr}RYe&yrNkJ-eh)TGO-8nM~FW2-UOAyKfg-@T!s&Jk|Y8*lmXlG12{N<KN~d{h#_K7fZ+8*L`m(0C6*&#^oSWEYa-#f>O3F=_?I4F65VUk84Mrp+<9g|cM+R)uK;6FcRkN^&w-`|4H3Z38zuh>Zv)7bojpgOext!Y3J$RO%JlC;b79ar`Oi0lzMSayq)@ddd>St1{+>2T2?Cqva(Dl*QrMOi1UgJ5jK7$A{q*S)z3AX(7fZ$WY0_28Mq<wwE>32@JKF_@!I$1^$1rT{HFz<S}K#X(_K~N6C6uS$U>#Q!D-%enxk0jFj_<Yrb$%TAy|9pR1fz`X*Fa5HcCOL3Y1ud%~EG8s><gd@=2JR=c(nmyydxI)n~Q6nlE1<WoAnd}6xnK#^f;aM}>&uo}xLJ=U3~m%$<NO{$;$M@03g7#1a(a6v=N3cR`jg@LC#E%Lf&kVAEy9T0SA&Q0wmB&XCjvtEOSkYrU7SoT*W5S&kIe<=b1{%<Rvz@r)^!i!$9nKZzZ!ke3X-_~-`Nr97h@>NquPB3=iq4E(+x@jCG=En>r*DlI~4Hp}Y3Bo$yYyLN870g2cbFSL0VWfn{3ni7LaNI!03u)&!V~y3w8{4^tX-v4hDJvh_N?M9==ctHYh2{A`@D~RuO<>WI)J212Y00-mHi{8Ue1H7&Xi9V0TOG0GV;}t`<!N9bs-~K`GDWsWUw(i=#TW-;3>10AE(V^l`EwpCdMF<WyH&@lH4tnYA5pM3`~F~1Sstv}jFBA9;}InuH3M0Fw=iAjvD~$pr19WPpBqs)ehI~rn^~u%RDgS8B?Q`66~8UGjfUVNK>3(}>UW6=V4<-8!C6Ca_&74L^f<L0rOZd|DwpkuXy3b*4L`@2yJk@gwZSSS8jAPkP^{#|5kA3@patsaF})ZUx$c_x>XSd(_cUiyeepeTI}L$})JNb=O0q~-SB$k|4?w04t<O$YZ3?fwR3yhtT{%h`GZaw+x(m~^OO!w&7Knl5PENMfrF7MXK3z3{t*Z$KzA;@f(kPWx%ml)*i_V4nbQ-V?aOJunlSqmi1J$=A<aCup9D=KMh)_$1u{FYsHOCnga%ZRm!+mV{ad)iE4)nT?W+>he#f#F}Oz#hSbfL<(fj&ecYh+D^Ka8NCf&-2|LY*CAQJU5r-sw7ZCBO7#qMqLZUuc6_)gc%-(b|%GzfS4`b1pPJl*JOMzD6DLeP+s~`EVRtnEJY|4=+{c$V+>)+W?K7EsrG7ujT8zkSLo?FD0zGFW*xxY2)fkm}(i%UV7O}g5A{jUM*k%9!Qzfm2vWTd1`Cq8$MQuG*~ob8SX3be0PI-tPQCO4(_le0kfM$;f+Q19YlL%8e8b*)d2i}`}XZ9jn!4M%NaY7MXV0a6z?$M(QSD6UQ&K(6|C^8rdUp?XOvo2Dg=oXS3#p<lw5yJeheOBg=>T#lyl}hz7BZ!i0_$*4k>qqSFWxuoX#I$*hZ9=q3jY~FrTa)1yYd)2-kooUkqJOXe1Gf2A$Bn6s4ngO7c2oxL+<I6rX-I#16oz^dqBZIv0R(r+?;kI=&3luy9|b=_~m6X2%}VQ?^Kqi{w{_R#=}mE8Ny~)lKtjBPtUM>FddJLbCT6P(Hazu6DIBStP0u0d$1%RY8!zF7&BPvD+ehy{0n;m`?Q1)c#Yf_70Nbo|peaYNRo+&qDu7;2Yem!of>LeC0K&E9-5PsB1!-?bgh-CW1PMl7}OWA~hm+$oYC*I<vh)l}4pWtiz$d;#)AUU#))`$ZWep+raerRZWMY4;R{1t%JO)ST-x1;`e02HN$p6J_BG#{d|@#0I4)>@w^3h@*NuELJikWj28d5+eqVWeC6AvYaWh9HHXfUdVYHmBDlsUK4KhVUV1=&YQO5zp2+*Hrd{K353IDWYx;cujzbN*#vOJgzq_AU5}#KXuWjf6rMV~ovaOaMe7!M-luy4m)sS;)#&^I{7=_y}?L@PovC-sMAG8NKRK-uuJ^R#Q>%JXZQE9~J0`p49uDzyyw0atmW|lx&7N?m#tPoO*!f04bYE%$u<|69f%qTxb7h4elBwBB3=Hhr9^nzIiK2=L)`*-{~oDDEkd8M{_%-FDTFC`Q(Y$fU&3`eU*Q-%OrNh@z;4n`<e8*Qz(d+CaPyrIbMgspR7_Lr$G7>e>;S^9Tt*OA-iNU0D)6x4zyoC($R=o!^koeaDnBChVpQ8C3^M%;gQXaRsx3s}w{E0~hzXV+aD!nt5C5--#Swg`L;|3qY-UWfE7wW#$$_-z~>7bN+@{O9RVDSrk-bZFwHr7`gB_r{QfYAs#(9fhXw!`pRSa^`+YC#!y_r-_xys!5{h2}gaT1EdsluVh;e1Mwf%#Ki|54Jd;0?UH3?_KCa2Jq#aJf!5bKqiA^XNzHWUu*D-Xipfn6r-{WjT5C(Zbo-$MqzII#kR?z`(Ce&rcxF^=Nhyv5IX``DAar_22kTe=l>%?m+?8Ma<(l~@c|cyQk4r{e@!*7&={Q*?w{WplF4yZwtHx#tfv{w_*nJ7f>6K2;Dh|biQ5wu=N6J-;1M@TbZn@32AwkKsj+l+5XGnSI8Uz?4OB`31*upBe4W{I&q93i$M9`6Uw6G0F<9jrSAU1FBso<`AA?{4{FWg2frFNTjK&??CEj5@d*-T)tQsd)l^jdqm3le#5md=UkQ@J^pE~{f|EWqcJtZyYXmq2x)yG(_O%w;f(k@_@f%R0r1eG|>(T+LZ2dE`q&yS${zD?a*47soavFc>yhrav`wuzyNp)GF_HeD;U%T&oc1wQF)8(q3@qMDby#`*pM_VN-hDJ)DqLA+W58mmQm~V*vXxH0ul(L8^8U$b7@&5PiZI*Uq=I?7QR8u3O8wzE3_A))A(hpbGj-jPG4DnYwFokV)A2PmL<&I11Br_f}Hlan1fhB7m%u+82KcRnxlH{M>rp<ak?8R2G6lF6(NkF)L)oG>b$x30nS?l$_L)O<#@{doU^L@QQbX5%`>9ysM8|jkJpK^f<v$^E4TSp<`3**L*uJ`)pr)Th5W?X)THckq~Tt3%N?R*y&aFzU`?A6d{#c3DI$wyv>HxD4Go+f!(ekosCSh*83*(Q2I-Wn+0QTpkTn7UM`2e;|ELh`t-*yC%UI=#c>zX1{(x!KKKl$M)DF&00000^6uOf{>#CB00E_)0hqf1>3*1)vBYQl0ssI200dcD'
KEYS = "pn pd m b h F wt wo g j rd kd yd rt dL dR r tail core prefix J G".split()
BITS = (0, 1)
GRIDS = (200, 500, 1000, 2000, 256, 512, 1024, 2048)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def pack(d):
    shape(d)
    buf = bytearray()

    def var(n):
        need(type(n) is int and n >= 0, "invalid unsigned integer")
        while n >= 128:
            buf.append(128 | (n & 127))
            n >>= 7
        buf.append(n)

    def signed(n):
        need(type(n) is int, "noninteger payload entry")
        var(2 * n if n >= 0 else -2 * n - 1)

    def vector(v):
        var(len(v))
        previous = 0
        for a in v:
            need(type(a) is int, "noninteger vector entry")
            signed(a - previous)
            previous = a

    for key in KEYS[:16]:
        signed(d[key])
    for key in KEYS[16:]:
        if key in ("core", "G"):
            var(len(d[key]))
            for row in d[key]:
                vector(row)
        else:
            vector(d[key])

    return base64.b85encode(
        lzma.compress(bytes(buf), preset=6)
    ).decode("ascii")


def unpack(s):
    need(type(s) is str and bool(s), "empty payload")
    need(len(s) <= 16 << 20, "oversized encoded payload")
    compressed = base64.b85decode(s)
    need(base64.b85encode(compressed).decode("ascii") == s,
         "noncanonical base85")
    decoder = lzma.LZMADecompressor(memlimit=64 << 20)
    raw = decoder.decompress(compressed, max_length=8 << 20)
    need(decoder.eof and not decoder.unused_data, "payload framing")
    pos = 0

    def var():
        nonlocal pos
        value = shift = 0
        while pos < len(raw):
            c = raw[pos]
            pos += 1
            value |= (c & 127) << shift
            if c < 128:
                need(not shift or c != 0, "noncanonical varint")
                return value
            shift += 7
            need(shift <= 65536, "oversized varint")
        raise ValueError("truncated varint")

    def signed():
        n = var()
        return -(n // 2) - 1 if n & 1 else n // 2

    def count():
        n = var()
        need(n <= len(raw) - pos, "invalid sequence length")
        return n

    def vector():
        out = []
        a = 0
        for _ in range(count()):
            a += signed()
            out.append(a)
        return out

    d = {k: signed() for k in KEYS[:16]}
    for k in KEYS[16:]:
        if k in ("core", "G"):
            d[k] = [vector() for _ in range(count())]
        else:
            d[k] = vector()
    need(pos == len(raw), "trailing payload bytes")
    shape(d)
    return d


def weight(d, i):
    if i < d["F"]:
        return d["prefix"][i]
    return d["wt"] * i + d["wo"]


def rr(d, i):
    return d["r"][i] if i < len(d["r"]) else d["rt"]


def shape(d):
    need(type(d) is dict and all(k in d for k in KEYS), "certificate keys")
    for k in KEYS[:16]:
        need(type(d[k]) is int, "integer field " + k)

    m, b, h, F, g, j = (
        d[k] for k in ("m", "b", "h", "F", "g", "j")
    )
    need(b in (0, 1, 2, 3) and m > b, "Catch C8 bandwidth or core")
    need(min(h, F, g, j, d["wt"]) >= 0, "negative dimension or slope")
    need(d["pd"] > 0 and 0 <= d["pn"] <= d["pd"], "probability")
    need(min(d[k] for k in ("rd", "kd", "yd", "rt")) > 0,
         "nonpositive denominator or terminal resistance")
    need(d["dL"] in (0, 1, 2) and d["dR"] in (0, 1, 2),
         "subcone depth")

    def vec(v, n):
        return (
            isinstance(v, (list, tuple))
            and len(v) == n
            and all(type(a) is int for a in v)
        )

    need(isinstance(d["r"], (list, tuple)), "r type")
    need(vec(d["r"], len(d["r"])) and all(a > 0 for a in d["r"]),
         "nonpositive resistance")
    need(vec(d["tail"], b + 1), "tail")
    need(vec(d["prefix"], F), "weight prefix")
    need(all(weight(d, i) > 0 for i in range(F + 1)),
         "nonpositive weight")
    need(vec(d["J"], 2 * j + 1), "Toeplitz gauge")
    need(isinstance(d["G"], (list, tuple)) and len(d["G"]) == 256,
         "gauge count")
    need(all(vec(v, g * g) for v in d["G"]), "gauge shape")
    need(isinstance(d["core"], (list, tuple)) and len(d["core"]) == 8,
         "core count")
    need(all(vec(v, m * m) for v in d["core"]), "core shape")

    for e, v in enumerate(d["core"]):
        need(all(v[m * i + k] == v[m * k + i]
                 for i in range(m) for k in range(i)),
             "asymmetric core")
        need(min(v[:m]) >= 0, "negative first row")
        need(e != 0 or not any(v[:m]), "nonzero vacuum first row")


def limits(d):
    m, b, g, j, h = (
        d[k] for k in ("m", "b", "g", "j", "h")
    )
    H = max(m, b + 1)
    T = max(
        max(m, len(d["r"]), g, h + 1) + 2 * H + j + 3,
        g + j,
    )
    cut = max(
        d["F"], h, len(d["r"]) + 2, m + 2, b + 2
    ) + 2 * H + 3
    return H, T, cut


def emitted(s, f):
    return 2 * (s & 3) + (f & 1)


class Channels:
    def __init__(self, d):
        pn, pd = d["pn"], d["pd"]
        self.H = H = pd * pd
        self.B = H ** 2
        self.M = H ** 5
        rates = (0, pn * pd, pn * (2 * pd - pn))

        def omega(a, b, t):
            return rates[a + b] if t else H - rates[a + b]

        self.omega = omega
        self.tr = []
        for ab in range(4):
            rows = []
            for s in range(8):
                row = [0] * 8
                for t, v in product(BITS, repeat=2):
                    f = 4 * t + 2 * (s & 1) + v
                    row[f] = (
                        omega(ab >> 1, ab & 1, t)
                        * omega(s >> 2, t, v)
                    )
                need(sum(row) == self.B, "transition mass")
                rows.append(row)
            self.tr.append(rows)

        self.pi = []
        for z in range(16):
            a, b, c, e = ((z >> i) & 1 for i in (3, 2, 1, 0))
            row = []
            for s in range(8):
                t, old, new = s >> 2, (s >> 1) & 1, s & 1
                row.append(
                    omega(c, e, t)
                    * sum(
                        omega(a, b, i)
                        * omega(b, c, k)
                        * omega(i, k, old)
                        * omega(k, t, new)
                        for i, k in product(BITS, repeat=2)
                    )
                )
            need(sum(row) == self.M, "marginal mass")
            self.pi.append(row)

        need(self.pi[0] == [self.M] + [0] * 7, "vacuum marginal")
        for z, u in product(range(16), BITS):
            pair = 2 * (z & 1) + u
            dest = (2 * z + u) & 15
            for f in range(8):
                need(
                    sum(
                        self.pi[z][s] * self.tr[pair][s][f]
                        for s in range(8)
                    ) == self.B * self.pi[dest][f],
                    "inconsistent marginal",
                )


class Operators:
    def __init__(self, d, n):
        self.n = n
        self.D = D = d["rd"] * d["kd"]
        self.rows = []
        m, b = d["m"], d["b"]
        H = limits(d)[0]

        for core in d["core"]:
            def K(i, k):
                if i < 0:
                    return 0
                if max(i, k) < m:
                    return core[i * m + k]
                off = abs(i - k)
                return d["tail"][off] if off <= b else 0

            rows = []
            for i in range(n):
                r, t = rr(d, i), rr(d, i + 1)
                row = []
                for k in range(max(0, i - H), min(n, i + H + 1)):
                    v = (
                        D * (i == k)
                        - (r + t) * K(i, k)
                        + r * K(i - 1, k)
                        + t * K(i + 1, k)
                    )
                    if v:
                        row.append((k, v))
                rows.append(row)
            self.rows.append(rows)

    def apply(self, e, x):
        return [
            sum(t * x[k] for k, t in row if x[k])
            for row in self.rows[e]
        ]


def ray(d, k, n):
    if k < d["h"]:
        return [int(i == k) for i in range(n)]
    return [
        weight(d, i) if d["h"] <= i <= k else 0
        for i in range(n)
    ]


def unit(n):
    return [1] + [0] * (n - 1)


def split_ok_exact(d):
    H, _, cut = limits(d)
    b = d["b"]

    def t(i):
        return d["tail"][abs(i)] if abs(i) <= b else 0

    D = d["rd"] * d["kd"]
    if any(
        D * (i == 0)
        < d["rt"] * (2 * t(i) - t(i - 1) - t(i + 1))
        for i in range(b + 2)
    ):
        return False

    n = cut + 2 * H + 4
    op = Operators(d, n)
    w = [weight(d, i) for i in range(n)]
    for k in range(cut + 1):
        x = ray(d, k, n)
        for e in range(8):
            y = op.apply(e, x)
            if min(y) < 0:
                return False
            if any(
                y[i] * w[i + 1] < y[i + 1] * w[i]
                for i in range(d["h"], n - 1)
            ):
                return False
    return True


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def primitive(vec, length):
    v = vec[:length]
    divisor = 0
    for x in v:
        if x:
            divisor = gcd(divisor, x)
            if divisor == 1:
                break
    if not divisor:
        return None
    if divisor == 1:
        return tuple(v)
    return tuple(x // divisor for x in v)


def paths(depth, left, ctx):
    if depth == 0:
        yield ()
        return
    for bit in BITS:
        near = (bit << 2) | ctx if left else (ctx << 1) | bit
        if depth == 1:
            yield (near,)
            continue
        previous = near >> 1 if left else near & 3
        for second in BITS:
            far = (
                (second << 2) | previous
                if left else (previous << 1) | second
            )
            yield near, far


def build_context_rays(d, op, T, H, dL, dR):
    need(op.n >= T + max(dL, dR) * H, "short context operator")

    def build(depth, left):
        last = T + depth * H - 1
        base = [ray(d, k, op.n) for k in range(last + 1)]

        if depth == 0:
            seen = {}
            for x in base:
                v = primitive(x, T)
                if v is not None:
                    seen[v] = None
            return [tuple(seen) for _ in range(4)]

        mid = T + (depth - 1) * H
        first = []
        for e in range(8):
            seen = {}
            for x in base:
                v = primitive(op.apply(e, x), mid)
                if v is not None:
                    seen[v] = None
            first.append(tuple(seen))

        result = []
        pad = (0,) * (op.n - mid)
        for ctx in range(4):
            seen = {}
            for path in paths(depth, left, ctx):
                if depth == 1:
                    for v in first[path[0]]:
                        seen[v] = None
                else:
                    near, far = path
                    for v in first[far]:
                        u = primitive(op.apply(near, v + pad), T)
                        if u is not None:
                            seen[u] = None
            need(bool(seen), "empty context cone")
            result.append(tuple(seen))
        return result

    return build(dL, True), build(dR, False)


def boundary(op, ch):
    e0 = unit(op.n)
    vectors = []
    for s in range(8):
        a, t = (s >> 1) & 1, s & 1
        v = [0] * op.n
        for l in BITS:
            mass = ch.omega(s >> 2, 0, l)
            if mass:
                x = op.apply(4 * l, e0)
                x = op.apply(4 * t + 2 * l, x)
                x = op.apply(4 * a + 2 * t + l, x)
                v = [u + mass * w for u, w in zip(v, x)]
        vectors.append(v)
    return vectors, ch.H * op.D ** 3


def block_product(op, ch, pair, v):
    out = []
    for s, row in enumerate(ch.tr[pair]):
        x = [0] * op.n
        for f, mass in enumerate(row):
            if mass:
                term = op.apply(emitted(s, f), v[f])
                for i, a in enumerate(term):
                    x[i] += mass * a
        out.append(x)
    return out


def sparse_corner(flat, width):
    return {divmod(i, width): a for i, a in enumerate(flat) if a}


def add(out, mat, factor):
    if factor:
        for key, a in mat.items():
            v = out.get(key, 0) + factor * a
            if v:
                out[key] = v
            else:
                out.pop(key, None)


def sandwich(a, mid, b, E):
    out = {}
    for (i, k), t in mid.items():
        if t:
            for u, v in a[i]:
                if u < E:
                    scale = t * v
                    for l, w in b[k]:
                        if l < E:
                            key = (u, l)
                            out[key] = out.get(key, 0) + scale * w
    return {ij: t for ij, t in out.items() if t}


class Residuals:
    def __init__(self, d, op, ch, E):
        self.d, self.op, self.ch, self.E = d, op, ch, E
        self.G = [sparse_corner(v, d["g"]) for v in d["G"]]
        self.I = [[(i, 1)] for i in range(op.n)]
        j = d["j"]
        self.J = {
            (i, i + l): d["J"][j + l]
            for i in range(op.n)
            for l in range(-j, j + 1)
            if 0 <= i + l < op.n and d["J"][j + l]
        }
        self.comm = {}
        self.sources = {}
        self.scale = ch.M * ch.B ** 2 * op.D ** 2 * d["kd"] * d["yd"]

    def gauge(self, z, s):
        out = {}
        add(out, self.G[8 * z + s], self.ch.M)
        add(out, self.J, self.ch.pi[z & 15][s])
        return out

    def defect(self, left, right):
        key = left, right
        if key not in self.comm:
            A, I, E = self.op.rows, self.I, self.E
            out = sandwich(A[left], self.J, I, E)
            add(out, sandwich(I, self.J, A[right], E), -1)
            self.comm[key] = out
        return self.comm[key]

    def source(self, z, s):
        key = z, s
        if key not in self.sources:
            d, ch = self.d, self.ch
            m = d["m"]
            ref = d["core"][(z >> 1) & 7]
            delta = [0] * (m * m)
            for c in range(8):
                mass = ch.pi[z >> 1][c] * ch.tr[z & 3][c][s]
                if mass:
                    core = d["core"][emitted(c, s)]
                    for i in range(m * m):
                        delta[i] += mass * (core[i] - ref[i])
            self.sources[key] = sandwich(
                self.op.rows[z >> 2], sparse_corner(delta, m),
                self.I, self.E,
            )
        return self.sources[key]

    def context(self, z, u):
        d, ch, A = self.d, self.ch, self.op.rows
        left = z >> 2
        pair = 2 * (z & 1) + u
        dest = (2 * z + u) & 31
        fac = ch.B * self.op.D * d["kd"]
        blocks = []

        for f in range(8):
            out = {}
            corner = self.G[8 * dest + f]
            if corner:
                add(
                    out, sandwich(A[left], corner, self.I, self.E),
                    ch.M * ch.B * fac,
                )
            blocks.append(out)

        for s in range(8):
            merged = {}
            add(merged, self.source(z, s), d["yd"])
            add(merged, self.G[8 * z + s], -ch.M * fac)
            marginal = ch.pi[z & 15][s]
            for f, prob in enumerate(ch.tr[pair][s]):
                if prob:
                    e = emitted(s, f)
                    if merged:
                        add(
                            blocks[f],
                            sandwich(self.I, merged, A[e], self.E),
                            prob,
                        )
                    if marginal and self.J:
                        add(
                            blocks[f], self.defect(left, e),
                            marginal * prob * fac,
                        )
        return blocks


def dot(x, y):
    return sum(a * b for a, b in zip(x, y) if a and b)


def bilinear(x, mat, y):
    return sum(
        x[i] * a * y[k]
        for (i, k), a in mat.items()
        if x[i] and y[k]
    )


def check_local(mat, left, right, T):
    rows = {}
    for (i, k), a in mat.items():
        if a:
            rows.setdefault(i, []).append((k, a))
    if not rows:
        return
    indices = tuple(rows)
    compact_left = {
        tuple(v[i] for i in indices) for v in left
    }
    columns = tuple(sorted({k for pairs in rows.values() for k, _ in pairs}))
    compact_right = {
        tuple(v[k] for k in columns) for v in right
    }
    positions = {k: i for i, k in enumerate(columns)}
    pairs_by_row = [
        [(positions[k], a) for k, a in rows[i]]
        for i in indices
    ]
    for rvec in compact_right:
        mr = tuple(
            sum(a * rvec[k] for k, a in pairs if rvec[k])
            for pairs in pairs_by_row
        )
        if any(mr):
            for uvec in compact_left:
                need(dot(uvec, mr) >= 0, "subcone local residual")


def verify(d):
    shape(d)
    need(split_ok_exact(d), "split cone")
    H, T, _ = limits(d)
    need(T >= d["g"] + d["j"], "Catch C193 gauge support")
    E = T + H
    dL, dR = d["dL"], d["dR"]
    n = T + 2 * H + 2
    op = Operators(d, n)
    ch = Channels(d)
    e0 = unit(n)

    need(op.apply(0, e0) == [op.D] + e0[1:], "right operator vacuum")
    single = sum(op.apply(1, op.apply(2, op.apply(4, e0))))
    need(0 <= single < op.D ** 3, "strict singleton")

    v, vd = boundary(op, ch)
    need(v[0] == [vd] + [0] * (n - 1), "right channel vacuum")
    need(
        block_product(op, ch, 0, v)
        == [[a * ch.B * op.D for a in x] for x in v],
        "fixed right boundary",
    )

    L, R = build_context_rays(d, op, T, H, dL, dR)
    engine = Residuals(d, op, ch, E)
    end = [0] * n

    for s in range(8):
        left = [0] * n
        for (i, k), a in engine.gauge(0, s).items():
            end[i] += a * v[s][k]
            if i == 0:
                left[k] += a
        need(not any(left[T:]), "left gauge tail")
        for rvec in R[s & 3]:
            need(dot(left[:T], rvec) >= 0, "left gauge")

    need(not any(end[T:]), "right gauge tail")
    for uvec in L[0]:
        need(dot(uvec, end[:T]) <= 0, "right gauge")

    for z in range(32):
        for u in BITS:
            for f, mat in enumerate(engine.context(z, u)):
                # #110 runtime [T, T+H) zero-tail assertion
                for (i, k), a in mat.items():
                    need(a == 0 or (i < T and k < T), "#110 [T, T+H) zero-tail leak")
                if mat:
                    check_local(mat, L[z >> 3], R[f & 3], T)

    return Q(d["pn"], d["pd"]), Q(single, op.D ** 3)


def smoke_certificate():
    m = 3
    core = [
        [
            int(i == k) * ((e >> 2) if i == 0 else 4)
            for i in range(m) for k in range(m)
        ]
        for e in range(8)
    ]
    return dict(
        pn=1, pd=1, m=m, b=0, h=1, F=1, wt=1, wo=0, g=1, j=1,
        rd=4, kd=32, yd=1, rt=2, dL=2, dR=1,
        r=[3, 2, 2], tail=[4], core=core, prefix=[1],
        J=[0, 0, 0], G=[[0] for _ in range(256)],
    )


def check_saturation(d, op, T, H):
    for depth, left in ((2, True), (1, False)):
        last = T + depth * H - 1
        for ctx in range(4):
            for path in paths(depth, left, ctx):
                def image(k):
                    x = ray(d, k, op.n)
                    for e in reversed(path):
                        x = op.apply(e, x)
                    return x[:T]

                saturated = image(last)
                for k in (last + 1, last + H, op.n - 1):
                    need(image(k) == saturated, "Catch C22 saturation")


def check_word_telescope(d, word):
    H, T, _ = limits(d)
    bits = tuple(word) + (0,) * 5
    n = max(T + 4 * H + 2, (len(bits) + 5) * H + 4)
    op = Operators(d, n)
    ch = Channels(d)
    engine = Residuals(d, op, ch, T + H)
    states = [0]
    for u in bits:
        states.append((2 * states[-1] + u) & 31)
    need(states[-1] == 0, "word padding")

    ys = [None] * (len(bits) + 1)
    den = [0] * (len(bits) + 1)
    ys[-1], den[-1] = boundary(op, ch)
    for i in range(len(bits) - 1, -1, -1):
        z, u = states[i], bits[i]
        ys[i] = block_product(op, ch, 2 * (z & 1) + u, ys[i + 1])
        den[i] = den[i + 1] * ch.B * op.D

    def potential(i, x, xd):
        return sum(
            Q(
                bilinear(x, engine.gauge(states[i], s), ys[i][s]),
                xd * den[i] * ch.M * d["yd"],
            )
            for s in range(8)
        )

    x = unit(n)
    xd = 1
    start = potential(0, x, xd)
    residual_sum = Q(0)
    source_sum = Q(0)

    for i, u in enumerate(bits):
        z = states[i]
        before = potential(i, x, xd)
        blocks = engine.context(z, u)
        local = sum(
            Q(
                bilinear(x, blocks[f], ys[i + 1][f]),
                xd * den[i + 1] * engine.scale,
            )
            for f in range(8)
        )
        source = sum(
            Q(
                bilinear(x, engine.source(z, s), ys[i][s]),
                xd * den[i] * ch.M * ch.B * op.D * d["kd"],
            )
            for s in range(8)
        )
        x = op.apply(z >> 2, x)
        xd *= op.D
        after = potential(i + 1, x, xd)
        need(local == after - before + source, "local Fraction telescope")
        residual_sum += local
        source_sum += source

    finish = potential(len(bits), x, xd)
    need(residual_sum == finish - start + source_sum,
         "global Fraction telescope")

    deterministic = unit(n)
    deterministic_den = 1
    for z in reversed(states[:-1]):
        deterministic = op.apply(z >> 2, deterministic)
        deterministic_den *= op.D
    q_input = Q(sum(deterministic), deterministic_den)
    q_output = Q(sum(ys[0][0]), den[0])
    need(
        q_input - q_output == Q(rr(d, 0), d["rd"]) * source_sum,
        "two-step word identity",
    )


def selftest():
    d = smoke_certificate()
    p, q1 = verify(d)
    need(p == 1 and q1 == Q(125, 128), "smoke certificate")
    blob = pack(d)
    need(unpack(blob) == d, "payload round trip")
    need(pack(unpack(blob)) == blob, "canonical payload")

    damaged = bytearray(base64.b85decode(blob))
    damaged[len(damaged) // 2] ^= 1
    try:
        verify(unpack(base64.b85encode(damaged).decode("ascii")))
    except (ValueError, lzma.LZMAError, OverflowError):
        pass
    else:
        raise ValueError("one-bit payload tamper accepted")

    bad = unpack(blob)
    bad["core"][0][0] ^= 1
    try:
        verify(bad)
    except ValueError:
        pass
    else:
        raise ValueError("one-bit vacuum tamper accepted")

    test = unpack(blob)
    test["pn"], test["pd"] = 13, 20
    test["yd"] = 37
    test["J"] = [2, -3, 5]
    test["G"] = [[(17 * i + 3) % 13 - 6] for i in range(256)]
    H, T, _ = limits(test)
    op = Operators(test, T + 4 * H + 2)
    check_saturation(test, op, T, H)
    L, R = build_context_rays(test, op, T, H, 2, 1)
    for depth, left, tables in ((2, True, L), (1, False, R)):
        for ctx in range(4):
            expected = set()
            for path in paths(depth, left, ctx):
                for k in range(T + depth * H):
                    x = ray(test, k, op.n)
                    for e in reversed(path):
                        x = op.apply(e, x)
                    v = primitive(x, T)
                    if v is not None:
                        expected.add(v)
            need(expected == set(tables[ctx]), "context ray enumeration")

    count = 0
    for length in range(4):
        for word in product(BITS, repeat=length):
            check_word_telescope(test, word)
            count += 1

    for grid in GRIDS:
        need(Q(grid, grid) == 1, "clean grid")

    print(
        "PASS dL=2 dR=1 smoke p=" + str(p)
        + " singleton=" + str(q1)
        + " payload=" + str(len(blob))
        + " Fraction_words=" + str(count)
        + " saturation=PASS tamper=PASS"
    )


def upper_str(p):
    for grid in GRIDS:
        if grid % p.denominator == 0:
            break
    scale = 10 ** 12
    value = -(-p.numerator * scale // p.denominator)
    text = str(value // scale) + "." + str(value % scale).zfill(12)
    return text.rstrip("0").rstrip(".")


def main():
    args = sys.argv[1:]
    if args == ["--selftest"]:
        selftest()
        return

    need(args in ([], ["--site"]), "usage: verifier.py [--site|--selftest]")
    d = unpack(PAYLOAD) if PAYLOAD else smoke_certificate()
    p, _ = verify(d)
    interval = ["0", upper_str(p)]
    if args == ["--site"]:
        print(json.dumps({"interval": interval}))
    else:
        print(json.dumps(interval))


if __name__ == "__main__":
    main()

