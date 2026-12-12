"""Exact integer verifier for one-dimensional contact-process certificates."""

import argparse
import base64
from functools import lru_cache
import json
import lzma
import sys
import zlib


PAYLOAD = '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;5Wl8U|j$!1^mHzU$4pkM!+asp^8jcEKUP)4RDU5H1^GYZ|R>vlV#NnDXsHg4fb@_OL9y`YLP-Ymc+Os3qMC^rYd0@C$(|3aHT?1y8sjwY6(WjH0oxy#Z-T{E<%h8{2Hx4<9P>$+#uX=M~_JIzJB=I{c9HS3Xh~aXm^JSFZMXTTd=ebW}LH&=Z!P&Dqd64u6?!DoYLY|q)Ib@>EBHIp5o}uWb?GLk~94Vehi$|i9l>xi3D%?&cg*6A~&$a_&;RcC5gpVUc*+*A}bG4^Uoc*$~XskGWAA?P}!*k!%r^rF;H{9%mB~~2~y0brfA3mGR7umWC>(ruXG9@B|&ZS!0?y@Xj1PUcb3>s>CrKFa)F*Zv-quvy4n{mFKFHg8d;$@4qAJekWiq`G$;bHJ_w~&Is7Ll)VUrff;8`FpJqXsg!)$1QGrkhWUY*>r+2n68OvY{ZC`&!B8vVYYE`+cktG$pK%dLV8=ikk`TfRvRNxuW3jjf`p5p?1V$?v={#^u*yHQ$b7a^%-NUf}VuxPp#qA$@slx1gFP~#2vEN^*|4EQ1-<O+F$HDeg(e<5E}BC@d_c)i-(j9Wr?ci{{+ApgZz`7MAvFFD-O&J}zpv3sgzI9r~c)b_`KfR)o}%9Yl=^acrrqAvRlqGE^k4xC}YQLAP@Cig`sIwOW@#I^QQYGCox&eBoil{9u$U-a<W77y3DOmUtyP8bi7-+LLRIf4}cRT;P;c9;D-zOR421%%I|D`bDmAjG0Xao}%kG76wRkHY5aI`B4zEn}7l;K9R6BG0fiirqu^Y+8D*>MxTJjYFoBWlC~x?H)r_BBqh2^fZDN0bj13ejVOw&1ZEwM<~ICQSXiazF7uTPPB$}(ngnm$)8Tjn#z9ip35~7pV$K@DVhFJMr8F&3NguvV#9RQT;H_{oyId(6M9fZbbtq#Fc|(DaF1?=gqisBhYs$(x2hDsx)(FJb(@NtP+tT;s$F2!;$|dvO$voP;pjHLotiw8XXA#Q8U<b{+N@ywTZ`Tc+`&k}8sjWOPznVRtO=MnC;H)|H|F;fJ|El(86^kIfjg*D*{C%*;}^^Y4tjoL#kwE%hrOUJMblY@OXB|cu{oS~Chi|=7um$+tv)0q6xKxXpDjy?iEa0QYjmD|?U-+F5J6wG&pw!|5bFTXG$mRA-PJ<*$bt%xap9y4h~f;K+tCs2g!l~<Dr1D69<svlB{AFCrI6<An8ewhE6MSc1yN*eWUb=Gi7c<!%@V_Od+~S4{{!eT_RfcvXd4zAbLz72MIxjgNwgqq?1RzKAB&d?VKO-r61B-d-c9LCoXSP1%M4(a1=ZG-X0IUnp%ZZ+%*%_S7t6~>G=wjX<)91-RL(;nu=jjBJ2sF|RZ!@X8RW!UUchJ{@Stg$KndR3{ViyXtut`Cg2n5ELJjL#naE;2Q&aMtS8UXX#3YG(ta(nn&Ij6Sy&7$iPP1avqe7l`Hem;d*t~yO_O|*Bx_V6F-oFKfb1ug16w_Tia#Cjka!Cf|v9t2OCZvx3L2xN>uMYe56R-zrf%35<f^L1=&TgN3y}d+Ylxim+2eI-lcY}Q1{^5&1_XtLlg)S5e5CjkYAARZ0-7{y{-a|#5URRmSK)$NN9{10^zn<OnSRlU4kHuBvsd3V4<iq&U@c1H4Qk%&OnGhJqT%4IRrl}5_r#d$|t%F^83j4_NP*HIi<R34T{_4`tjrmXqfC<Z;NWOyzH)_h9wpb%Oj9hlWaE1SotZ!%o693j?6voyUn~L#9+!==;Hy;>dP_RrhpCOEOTuNDW)a=<lF9yOkXD{?$5pqAeVf2Ppv$bBdousQhO}_YA<WU5u=O?|uT%sZiTpj5;s;|H&gV{G+X$knS)VMqKsPD7?GUFV8DJ$<vF_W#FL}(mRXZEXHB**EQ;Q_RVouX^s_HEI3eU~BF5`=Oe(O@*BQVgxy@;4FXZOM#~z{nPY?P<ur7?b3bciQd_e;Y2WI+ik}Iwf?@6x*zMzo}>Z?j+_lFae~Ezxqj!!K3Hq`#gORRbx*ahT`zA(dMu2;dHF$O11e;W#3pdP;b4<c82~6euA;M@x*nF!bA{RI|m-NnfD3%8@O@9`gq>X<y%2ayPLk=q~J@o2lv$fUm5*P^&dx|Gg=PDteeKOSSp_Ms!_DT3CEQ$F9`I@?+_2K;F9`ysgLQZdAvsW&SMN08myRM>}T<1dnt|Iv#^uEEAEyRuj#=Kg&g3n0m-4`cr#esAXfDC_Tdj0Nqpv5$DtlJ^g66q&9y<kPDF*OX~WeIN21K|bg!B7&(St?Rh;l2Mr}*g5#xQXyX4$+hsL#;PQioEBj0T$K}PxeLBFJkp8{sBH`8_~TvBx|jD;21CinNsFJ(Wz2IesD-UR`5!@y%M+ZmIxt31<v^9b|6h2vyCXAqvtmejegdw$HBbdl`*Ac5pC9-bL9z=sN;QBXwOztMq{r^|W!q<!e)6-|Y#Bd8DK39yegb$8JleV>DM1(Le#4}881UetMoKIaA@S2y&v9CP|H8~A0*!d#x9AxmtOR#CH74&go^25ozH1!LD-Y<v)(dUF!g$HA-nrlvce%UH>?4X-?ny!WQ#aHD}E9JW~Y9(~<>(jxf)nR<A4_4$?30h$xz*WG`xL@`9DUWnckLQ=FF&P&QCp%2?h^pRqfqB%ewm)x;%_<m3LqZaO3e?NtCq1v7c#${Xz-3y?W_05X3dAJAh1@7Q<1?35DjnJf!5hYz^8#dOJ_W-3U-j~#igQh^zxv^4P%;KUx_f);30Vu#PM+c%U27d+fp_cI4!nZHrF~^kj#U(dh14$%Jc9PoJs0FqJoXaXC#uoly?#0p@+qBzA;pTJ73$^9=#T-nGmPDrvjNvY}^U~C=elgk^aJSf{RKmHQx?%bJL@i?B5boGyR?3R@SN6#|gNZ!A7nf1kHsm)8?^T#RJTDnrmf`3jJ~BC}+0o5`@EPl{Xly1e9Re$fcIw|UsxfGb?NuC+q_kK~(8!i;+-2|MHalOxTdD2=<$_05OkOHe7?;aRNIIMv8SFE<2wmJ&MK5H58j*<9Zji3uTgD+0ZF%=Hg2>ipvu&6}uN~^QB%A4N3p!qWuf<~sc#xD`t*PNdvH@nKb7rz@y+Ys0%!OQ<NVl`D(r-I^GmC#mAL32z)peN|`(CD)>B3fseAET{-Yyhx9siQE84FEeys3&3L=Xa_oiDjI9^QwOKBl$&Ov1S-)37hXjia@|Rjp_kRaI9z@tV3k>j|j{r*K5eppdafLMYz9PJ*&ufBQxta~?_G0~4psg#}!L3;dx18KZN=mFCj?c_Vq#nO5{d?NPOn6qOQQcki`pJi@Q*e;I3P<TZTJFxj_CZ1~A*_T$aspLjkWUS~D(&%wGOy%wmLzr=UqfON_0XibYux`%#CXwuQq@+Pmr0(;YjzV>6_P%K!ooj%HoIJo)uq7f-j3-q5{bF<=puHY#Iv{UhGPWybZ17X4Bdg;+~Zv}2(cEoq(VHZ@uyCgTJ)15RXPkTc4BLLuBycU$3){I&-H%Ez9hXYeZackAWfs85ip6)n=7GR6fIalihJp+2sX@^5T7iUTSze<BB%Z@(LM7g}w?p31c3h&zwSR+d+IOP11|4lzr*Ugrgdrx`ZEQ@bvbLQ`C0^`K8tjK5}P2lk=p{)X?9kjQv*xa-9>`Edf#ykLzKyxOS-8A=^CdYz^DGEs&06~hH8vLd1`KuyE6<9y&Iq0lDv@Y??z$^FG(HjKnCb=ISDlhX9jVscK(UW^n&G}T+-U&RVi_-nDYb=`DbN)cGXJFn2{$_uDGE%elDzO?4!#-OP-(1H~)iS%fQMa)Hkuedlci?@Lq8K<HZnVa|sB?jnJp3)rh0Y64p4$q!ZiTj2%e%@IoVt$ppJh6WORBHDca&TeOYa9{q(bc}sJYXDh<nO?D|eU_w7FRBT(uhUMUwhE;-CCoB5JIlhG@U<26)p?DnHUm?955vEH`DxuYa1$Ox&KzwwnG{1$rI`T3m=+=StBvmC2cjNS%t`OveRf-M*&YoEsz_6zh8Ehy|>1T%2PFFl58x_O`<t<dCKPc+NRqBDAR*EM$$bx2R{r->A?6y!={RJ<Ve&-`L#2E0GF(`cOTS(K}yV0WpMnc4sW%+$NG7G{Rg>g!3KF>ottKw3V+9x^GM}v)h--FM+4_y62K#kPEm0HV}#Wo;XX6qBXLzD$*6V5waC9U*_|XtyGK^^)iPi;6)%*Gjlg~Q&m|UARS25-<oUi6)USydXj|x&)&K0(m$bSk~u5XxFG6#Ss<48pOYNuM`T2j`qr|*iJUtnQJt09jHnM`yVR2JN7#FS1|#Wj05b2!&Ln9NlHI5->nTZT%rA1++RMaYO67f98_hc)xtM?87EmIrb|nniCzNIV&m>|^?iTMwl%59=LV1|2Ht_!(;D2lQA||f`)6DAtS(&rAgGdlqrp$OOj>zP##%(pg=Ir8KP%7<_lrCnPwhTbVf>br|85j;~FrS~lzc_NNTxJ?p*js14+fln1^@>dtNB-cW?E?K>KPu75!ZTs%E?dS`eD%5F3@vT;_1}?I^->RgQNwbAj~bfWZD%yYzEY_p3|0v+`iyTNqfVZ$T8a3sgV885$>lw5mJKk%I(wT6@o4f9)7%(gkXMCqouE}AT%ZKL(6rjNJxwN4Y|f6#hNsKx!DHSw>HE9TmZ^EH>^{Wj6rx8;NZ(yse7$Xzs|;zMQMo1#n9g*<SGuvf0uaccv!A9EhfPC(UDY8uM95Hze_e5}vq?_MYWyXtDV(x_jE;DkOT@ZL<dlFUc2yt{22*dfZ|F~>%4`w!L4ut9Cc8JIMVL|!s5f1r+JHX9)jE|6+(^<|_p}9!kT7%Q2^eK@O(Vi^Pp3~$N&ZTa(^b<HEpvYJ=WBkFBsFfB>ob2$RuXwV6FLO~e1R6)<IN}=a%?Qn#9SVd0h>6LMFZO|_;BCGCv1=vI%8U<sxpVG%-q<@s6e&D;RoiTi<q4B4S7E!L?;P}?}V+&#;2=6t)e7r>%^C0!Qjf`=-SYP=hOdZ1BYB1YKE>X3^#skLu3NE&06}79Ix|{4KF6dH3O$lz~B#5yZPpuxKTF!8*RDVH=gT<4dPWi3~F+^1@I1_@(^7;P1}{Dl&M1N6H$@mj3iGXu*j+o;q#4SM+x096_PG317ylpC-bnG!Md5-mXQSf8X9I_wYONcUWtfDTtFO)#>nyn4lM~tpENRM$Z8e-kMF>j2{+lkc*2yOg-B*8QAdXzcM2B8I7Qk+G_J#{ra0!xprjBVN6B8Ap57+<zv`)`!*=BN|73Rwk7E~Z>Skv*-Cg5y$ZwOwn*#Mk<DhcqG`6u78oDK4-k>SJ7`?XPesY9vKz+wO5Wvc5^-}!hB8K$c%6vebme1?zd%^gYw&A29=qu$MTcw5{LQ$W)DetCObp;30MzFwC5E_zua89QpF%?v^{+(p6l&(PrE;wD7#x2t=b=Ss2i;ARhBvEvJ-4WH=&rw2ds@f;zk_<`dJvqM}<ft8+VW;g*#Sh46h8cdi4~5jx@z&cJg@@@3PGqC%vej1I;jy}JTkelQ%{OqP3f*+1yNJw|+H?VxciWxwO{G+_AA(`L?Hb=Lq+eioPCDOkV!m-&$$5qcNQNfb5O~Iy3o&(iS$KI%)bdM}59d|^uLPc`fvVyd4L-`MLLH+s!GTx9OYwB)44dw%9?c;OE_GHk#Dt4TkRDqy^hsBVCT_;|+5NHUniMBPT7M;Y+ff4Ss37DH%8vPvr)9NS$@4Dukh$hkaM6oy<>%V@g7vwxlaIq)_K_o1&*Af^AH0A7^rxO3^wS83iZkoyG>}mE!E+;7x;!@wwXEqBfk^-~m)~)EYF&=j<NgKsci-vtf!xndyURVp<c)Fy;g|Yg2|e9NNPTTnb+wu7<E)y~i#O2c-*kUGz4MOwX<P!P@gNM+xeAS6MD)cExPx1dln|wy;`bA@v(W=_wX!oHJ=dAZ0}?;IoJq#+M)<#X%sEIB#aMZ8Z7%Vvu`;i~k1JK!g^k#SCYM$sP5xSi?<Uh^D>z{D<(B#k8xPj_J>SKq!5GKfACcHQC<RGmYT#M`o9uF6lghI>PW^%7jy^R+T=~d2(-jtP|CNPkNYQC=sB(d~q(qb}mAt}WF~}M-FDu_*Hi7GHThSQTmv2t$drE=6qh!$lsew2xt%R{?-kc)27J8VDD-jNPxav(hY`2ha4OaQIto&{X)0rv2B1`X8U>%cH_t7R7QL%2o!XXCJ1tmxbIxm~CH$O@|wrI)CNFM0#p!*`5Z9inhN5L5O*<!~@CVFcv#c(3UV_5C{n?2el{?#pIOKjC64z~<)YnMQ8n_!&qrHXdul_I-|s+)2<Jw}i9wT&WRMy3#OXxg!0j~jb<cQV=h0+3As)OuE;^rG$#WjU^@cl(sL9{k?Z`-G!+6?cQ}Fe{V^`f~Q^7R3xZNaORq4+zvZ`uNQJ<dXBB>)W2A8j~I^I2|=V2ldn3$ByIo`*K?^jc#-JxuJJDr-S?;jR)!)DG=-YjSs1&gs=Ot@T(KpghACGjMdFQ6)`Ae!hz%N{u&mW1=rR&zOrU#T3;78I{?Qn4%0by)QtwW;Gd~)7knY|3ZHOm%a24o%#l5QG45tnh&h_2rN7y;@+OkLUh<NYcC+fn@rG8hy3kQl;{=bjoVE+qVKze4Bbja=$DhZa{Wbc<G=nFxtO?cz5a>+M|6j+U3?;3sTm)WbQ}J|QRc$|5QuPAq_+~z3K%GoZ2^F!XKsPxP^@Veh+WZd+G{$0`DvY8jWg_9#_h&i<{Wbbn=xBAh&xFYQoHI9Yt$gIxjFv7R41dXt@KX`93avX@U76Fk%Hk@qld!v4FL~Lxhyp0$&yTH{x5|Vq5%72cgVNSEjc2RLk+OVeIw8jd0jI===zH3BaU#$tt3sWE!MuTH_!f~9A<APUU%Ea>^$AODfld}cvImn*rJ3m{S|}jaCs8hs^Z{X&z1Nk*3v}GV!W>PYF1mhomI^cN-f^3C1zqRq4P{)L$r`DLRlk5AtZ->U`0vU6A@q5}b5%hMd5e70C9TKu-2Pw(xMF#x*vqM89Jp@oS2(5GnF}D9li8QZH>U+~a%10aQ&o23#djYtMpZE6->;3`B2#cxOPcrw>8Z)6c43l5bk_U9Yr^2`L~0t5SzrF8s!E|6Ua8=>UQrid>R;H#lixM!-m-JL;%KqM`p2c&8vGJuWr}wc`bt_2%JgG=;Gfc23Gcl+=Ryr)BKM2SJvLZa+W<$bXS9f<^}{Zv4F$FaML{f@BU0;V{QQulk}FC>^lvPANe3pGk<5L?E~(#PpT&7_szrm69v|H*qlL@w&Q)9&V;s||s^-GzghQ=byU<>-@T)4L|CsJT9+#S~XN2N|`b<YnLSc+-w>Ky`1QrN1hwR;j5nsi~xi*0n-gB^ciqMTDxR|9dO_T`&{S#Y(IVh`PLii3lC=5(D$LV-{oSC$at-<1@Shl}T5hbVT4)EMCIC9-{csKQ}-2HaK8@5fo)T00}$MzV*uB!&W?~dI6A~Y5U5Fmj}e}!sqAO?O?AOV%{^D>gC9V5a;7vD#O#s=Pl48FzvVm{y^`tRFha&%RBuqV(49u_cz>Cl#}${x_9l({EQ(+r?Dm@F_MK70>f94Zj2f5?i1L*G{B!In&-2rGmbLR&%?cJRR!Gsw^DQ)7Aa(kHtG8?kqW?4g?G=g)ZA9q{88@LD}yU7_6n;lE{dFb{-qi4Grb#C?#W6S%K}2p4}Q-RMKYVzGc%+59R!R_O@KpP_=JYW+V&Snm2cg)go{86RYRTT@f!Y{71_Z?Gf2S|~&kv7fB`SBc+&5?3O1PklZeTQjdCQJPZ%)q+k`ErvLwght_*eh}kle~eq`|6+!Mt39gc!ERfvUu=|RY)iPwu<%(T<ep(tFWlhJk?_aa%o3JM?ISR-KF;=}#&x~5<=`wM0p>74GM$TqA5w>0`T!aOm+<4n_Y2Du`<U{7EPL5nueG--8~BjfmMkQBeB}_mv!;~q`*I=bI5w|H;F`atC$eGRA~xZ*RQ)HS99B!3GED%~!Uj4s<O>h4!q6ebX6}^lB|6Q-vtb$(4WnMNqe3=U&*cf3O0B5o-{6PsYEAsLP=N6i%`v@L??(}=0nSq0zpIb9Ll+9wR-so`LS=M4q_;CFJ2lgljNEU>BdM&c#;k`MpT@9S2-t(`-@r%H1m2MD?bg{du9Q=L!&gva;;s_3K;S76YBlPs9R$-WGHSctmIPL~8l?EBGRXJ35@&W-B(QAaWapJ^(?_Z8;e!|`k&gdkcT7zFfX;!-4+Md!QdA{^6|c?L#KI~;u#<rmdIr0(i{8GU5jM;iP_TCq!FI1keIA#KtqQ0lh;Y2PDS!K`<i#}4msbVrr*SQP5a0oZ?86QaNodiFUkNhu@~g?IH5*6=Syc{LQz2<5N>=AE8Wvneidq$L4S@ZFhwQ@K(L@1EPFfE)z|@L0vOa6%ST}S>K1dd-U;%KB&*m+g58Iuf0KI5>E(dj1;XbF-H&fR%?L(Mg&T;Ag7tyeQ<1W%v<rlhk@LtSP-y{=8-CVS8A$B+*@6}(eKADq`_P+JQw?>PiNTl(3Z4-<2|Bd%pwiX~1((~mUo?&WoyW4|VR(NGy_*0%}-y3@!+yhEIm+{lgKdm#)U4$8DmjMsO-A^*DGGeu&UwD9QXGq(U!A;;tyX%sU_tiz3R)q;Ll)<<?&8@-=EB#cC!xkJyAS$$!Gzdh3l|eXUj@<TFMTRE$F_joU4Q&?HCWX9pQxtgf@<OzG#Zu5~eqx{*qc?!{RW6dMI$A{=_gb~k6_E5|+nJ>1$CR0cXsR5uaQFYdLWVgJv9(`jtg&vYRdppAsXjK0<&c%BMi)^+e-`y(p2iA%<CRKO*9y=RYFwd;lOmVD85Nlzo`q{4LN3`ZICa5{p6k&28Fu7c6I;`&Jt0!ugL0vXwzk8KRng&&7-S!5e5ON6?(<H4jZ@yI)H|&=FZroTnF46-^J2bB3|{oEj06STgi=giAh*7t4Iyk~&q^~C>4_CMUg{U^N@?F4ILgj@?DsfaTc8n>DBeotL<_tV2fFmp=P67A-HSI#tMiFuh22MLg1MO6c0iN5+qeEnykee-x=celiLw`WR0TUm?4U))E3HHq+OQloodh_vi&=a*EnhXxHGG0$qVVNhK)#`52}q%s&iwR1bB}Np&=`Qs)ZV&?PHf5WAfW|)Rm$4WNq5dt{DmgLUx#<J1cjXf9nCn9R(E?=+<^svy0~B{BMP9eo~k};GpCnjXtm*&q=2LP#J^*G>N|Rw+Yy-mmkic;Lpn`<LYySE?w{9WX#1;!{N@ax>_b(kieh)JKhj~p7a+8`rcoGqGo<jL^MZkRbcoD4?2cgi2p*IQ@X|vv{UZcFZ=cLpJG%1OXm8D*K6^gex^K!PEe`B-UM=X_bT!XU_f2SsAn0=AjmwSBq#p)5ExFz+<gIU@URvES>ygoDi3v)I;0*w0z0&25Q4W)th8|~)2zs(sjHom3UsYoDj50AC|J4H;#e7t+!Q5PVj>gwf89~n_SY5Jg&sO0VI{Vm<$_h$PkzzMB$!5g{E5ndkQ4RuWyokaJ7TXm_Y(x!IeWf*3Qu((0qkDVh-!X84nw4jpqkFjJv>BK90h@Hmg~Nd6{)0+EU?kpX;F?*Th3-g)BXWc%odd_IpP5k_HZWC5twtak%V4o7we1Y@Re|*!g98h9Z_C`j(sg%6u>2Pv)B`4-YSU)j(8z6^9{aJn$3-KI(KKvxY<;dBFbjThNx6*9?i_$slzFh$)I!9iTCv$`IF&1gydvjS8cVkUz2mbhdS*CYjIWLPIP|rPo*GZ-g+}W04h<sr7J5vAr>v))Ill0uw2c9ySoaD<R;q_1dbquOKtfplGIdj+^Q5q{6Q0KiS<np?L9!W}zX^)w@#uJG<=nBz+nq;2#g4iy;gDyW!JP#}-LZy4VsS)cCNcn1ThUzLsFSu7Td{wtm{d2o^F^}rd}PoX7ie;&|DF($&8_*MHzWz6$KEt_w%~ubrB3A*GSTNH%MJ>QC+u@|8ldPUT2C@D10Se6O<JcBtoBo4=#Fh>jnCkhz|I>3dZ2AWLl4{6f#S;~Z650<oKo03hjp+VrPI$nT(mtk@MG2_mE^u^2v{rXL1`4g@F2xog~=ECxY)B3*VHF)Q4J<LK5W>##p?+Ka&(-Ydak_eS3G%P*!fMWc4a=>REn~F4k1>Ke^l{`hhx+)ksdh;b#Bh$#KM&B!3{Zriaoof@IA=u@{zSIQ~VLjCx>$6>#rI6oUV6@HL*Gvn2}^MYm5DTV+OrGl@rP%nM_U<zD}C1G##ZwbgrQCKqwCRsEj0|pk(|tDduvTEwF2^V+Lbo_SxzYZe*shT1?uCze3IkPe|!QD~4l$7<W`2VBzvu^o<b_RZ+<dpR{r7{t1x)UtBgLvlorf`o2Yj;ByT6p3ME4N;9n<p^M^4gjEUVDqRFvh*P1%#nl7osRE%M2VQ~|uk7QZTD(y_Zi0y4kbIZ5sD~;?V-lz|U};PXjOn7m36$@7?+?)Wgx<6o#rXoSY%wNldLF|4LXOp#=V8-H=c1|Kll!L^U_#KA)=?T+^Ezz#w8(1sc)>s9Ozp8XS&rhpZF2Cn94M_R8v-;bwndi|n}-fJb78-G12Zc{Y??B#Ggs#QMmbfPp&#`pfo(`zd6vG0Njaklnp;6nnCbVC!;Rna5zY+tt@AKnL2=v{k14w2@4*n1)gelMS{z0MBwlmpEKWXyRhKsS^aly*9&Zz2>+s4S^%~Fv9K^nPJ%~~~pMK}Y7L;Dc+JRNhpbmK5XDO3`0z_J2bi5VZb@{5@U-`d<6rNmUd+IyVqkW>+>vam`K2HAozfDsQy3V|kOoE_7*J_0{E)VaHucpJk;l|Iqr3To)c|AduhC8_kTvMyO@jPai?3RhxFM1GOqRNw-#uFU7K8uj!D}d6(&Pyp|Q4p&xEMdc5)~Pqvqvs7%dTVCywiz<SKa&aiXULRVKZt7d4e}D4DfSCmOtrc@N#z~Hhxd!4fqd;ArGPSr&&3?1*&O<7j`JG7mT;N5A}`gAN2lRWf16B-oJaJQ2lJ(dn4IAoL=28@#jQeMd^6r1em;pcddOM1p7Wa-j%m@l!!dMk0~9w1_)k{7EW9S*@#XbTs0z>WrbxD#rJRH5drbil5n_C<YJD-|xWO?<$MTWL@QGR^nrbS~N$G_d;YLwXEgFSq1hmj<Xq(NvDzid+t{SW+V|DRFczZXPW#5|-{8O)LX_i$=m=>D?g2H^M>u*24r*71jjj%G&%{tgJ<*RyjBQj-n#u`|tH*opT@UZLfgyhGpn)BC8`|<k#-=?Xu;V!d(YNB1EsW*Eq195Q1&Qn%{GY;~3n^zCVz?Pti)cTmsqeeB^HLdVyw=BSgY!~n{Ch`oLy4HoXD`#>3gkw|0h)}duGkOyyB!2PAn*nIE3n7OD+Wdj|=^&0+cGqHetWfG!l&Q(-ms(4#`TDO20E6Yd@n=4&zb<IGGHJxUgy&y<?g%gPpG#Qsw;Ha-ib2`&ndk&7oZ4+V<=h`2G9Sdq#+XQxen`np6dZ$`{rR$b^_~zm?=iOqaT?g`8Rj?{Fb?{h0(~oVvca#25)-Zn;H{Qeojk;$&b9Qfz$eBAvx_42YLyJ5g7j!KXP4y+Ii!z5H7=&bGfL&TwAs{CEVtQg`z~tWEj+?Mb6LCL(g#!d0;9+Z;E7T~&ER4puY#L*J~uR9&xy#zlAb}5gdBmEr9WC!*f@}M+RJ(o@@@Iu74E$yhGFMT$o;+Oze3&e2ym62N?7z@(A58!(9Fx`bPQm)-2MasUkg`{ai)_p9fiA&M-!z2P(=6*ju-~9iJSx44OLe#pku;0m<n$7z-0B?BNf+dpa0P=&jN=Td5bCy8{(0<5QmmyAnAxog84r)3iu%SBXj%m_$wOfOkTV@I{}j%UP{D`E!&UvklIb3gLmlVPD}S#O=+RVCX}?iM_Rg29k~NQHf<>4miDD;rJpvhz34T4dxBjCK>H#5%`@8=>FHQvkMaA0_7n@b1JDH)b-f>qFWGqt0^?I5h+LmbWedE-BSrAqqM5TCHY=dM1V>Kl_Tasu(8Jjz?(sQxsoCYl?*h1QW`P!VlI#?21K_D|jQbnJktlec_1969iDqTQ!=MzFv+{m${}EDxDmv9w#R#M62s~sC?wF!Pz&d*|95JqIPvQb`?#bbq^ucO@I8iF(DTrJ{mois`X@c=~;h@z91<r9#yDzN`1XUgA{u_4CNEDdVd-5{#BqLJ0>YF8Q)u&k0iy&Vk>*&sV1bo#aJ?~F8^zA={j%)cwRuZ539iNA1CMzMVLksb-l*aCH0Q+UsD)XMAAklj|$`+GE*fOJ#d<)6Jhs|;oJ;0E<H%~~I2DE12Tryr5q620@gUoeZvpi(JBH|CLl#w+j<Skoa0M`?F;CF2KkU>qJ>1gF(Q{?|aZ@4F!gzo6}c|Vd<NFu=0s?GJDYE@&zfK_i3gN2m4JY$zX6kqu=r+~=vZk$?wTTH`ovnF^xwA3Ql8$x_D#oD@*%YE2N5Oa6m@8`_?=Z;cmIvFN^G$vd7aR4}sQYjnn9_?2x#!OqS|6n9~@tO|D*iSK$t22ZuBe)?$|9KQ`8<A+p9Dj+JUlnS|cBFX7O6B%&I;Lt>W^GYUq63tfdLTN1Z_6nfg9xK|y{O_*(|+vf>xW{KNJ~TddFW{TrSemO=GcgZGyS6c0B4<{doWdTTF=4isPi|)RJkxU7G5B;C0V4Xd^mVJ2pvxA>biPe{1cGuG{pw{5o>mCwNsUhw9S4qLZ63uA70w>a)iV|jByecJ`gq|=zv@f@9t)i^fAtqeSjBr3%6%$HL|TxOP&lDc}j6c-3r2GAs=vSWDNLlC?%NX_vqB$W9f9b`0FkO9^%2o{8fPsznsOS-YkRZJc*$A*p99on1+SJZj9~BDknG+r{^G^?$U-t0#>?*lzJ>^a!V8F+?dOTk&MtF831<#$<mSyPPGR{y(Q-&WU!wQl?=c!O9M1#7i{OV$84FH=I?v#=E0Z2iOZzcX_VNVRT)<^Y+D&-$bwm_E6oM55u?P1<3D(!D3+T%=E%%X&nIv-)p3-ZjRBt$#^)Np8zzy3mA>1J6T;*g^#6jg_>X4u2I;A6hjPo~H=z1hta-0D2K|o9eSf1%1IJRx?uuElNqA~e-xexak24Y~>dU+zII(O}I`7*=0J<=VQVr@BkT5`F^rxE@SG?)|kQ)E3_=WPHkm->%ugp0at#b2s+>@58QOgz&XlruFGIl-@=;M`6?dcw^E`IYNO-ZlJ_ZyKwWp|*K6sj##Xw-{OTBey4pfNM@oi?wlgexxG{b9^MQI*1)=N5Hf>6bZ9BR9PM&8<3R#mS<tnH`vucEGj!t-)?@4yfIO4a4|udAz7}|6V@ii2UM;M<$(jt~*%I>9C6;*F>}t7)iI|&vPq(6q=|Ty2(8kq58^yrFMOW7IBXCcfa6p%vim{JV#=nd7h(f6b?`w`27GB8a$Yu!st50xHP?tB6IKb&IW!OpL&!4sp5OtkslY2A2w4Xe7cKfCHDK=uTCEeMs*`?G#Tc0n)!0?A)}yaJhBel=PGa##4oQ9?2&oev@YiQIJ$0h40kse=C%8C&bUy%HxW|sET8Tjb2=)kthUc5K$3n(MQTtPk$Gza{Tfx2t2A#F=DqYtaB_0`lZ#_GrMAC_QC}B1oSA`6Il*imYwn4e(I{(+Nx?3Bd|jT4dEXf%h1#}+>B^35R$^oQqjYyQLZ@r(%pIdSgGW($K*x~$x2=SZWP3SrH^|&mU3v=A`<B`gfIpsl16qmlYwx53+}?>SUs=27PdlHYYcT+}=(Ke}9V}IIsTpVc2j!qhXumR|DDwLh{y$*(7(6zqP}UZlaKZY46CpQ3PzQy%PYqi?i^T%)_mcmL%ujTq6AVZ=IW+;Z%$NGn3|Ob09@|Q)@yK%f4H9z6*?i#kz@U%4<jHwU!A6BxU_Zr=O%mr7K#odxn&U^^C(yIe<NxjpQ8*SgMa&EXmWw<MUG%iB9%bqh)yf=FU6`EHVV7O|$*l;tKYQiyIk6PGMjoS_6zZMRlvDA277?C1#%>@Kf;Wz;K0R8`G6jz)22efE1wbkPu+Vp-gV6}jLSqa=eqh_u$r`H*Ep*DNIwu=AJhoasWKH$%*;2&y6_YozHp5jVar-#fS09galuSQ5E{Xz$$??twId5vW{jwfvyoREAzV;#9R5y_-J#i$ZNfJu{7bW;!)$5*m+OA?5=gp>jDQ((es7*bv8UybXFH5OaN9NS-yy#v?8R%Q6j1gmlz&wGv>kb;gVj1@Gl%<<jc17!(f`y?&?k$@#Q)P}Qdk2Cv_LZZgEXZZMl4(cnQ$AWPEe8Qc1U6pcnjAkn4=~79CHfZN=O?r{8deUM`Uf;s7%lYJdU2~H1~HdT)2%k8z77qYYu=ARwZ3k*CA4#KQ@=06OD{cIN>8yLNnehAp^&@peFZr=mAVjfe5f~SjVGnB!jjT2^FHK5nGFYV>wHD(Bn|_>eTzsVW)oDe#f<IU+NNRki475Wl?K3om)}2nn*I=nZk;j!0zimIiUv`Q00I11#BTrq`Fz3?vBYQl0ssI200dcD'
H_BIG = 60
MAX_BYTES = 500000
RAW = ((), 1, 0)
MODES = ("raw", "split", "subcone2")
POSITIVE_FLOOR = (1, 20)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def varint_bytes(values):
    data = bytearray()
    for value in values:
        require(type(value) is int, "integer coordinate required")
        z = 2 * value if value >= 0 else -2 * value - 1
        while z >= 128:
            data.append(128 | (z & 127))
            z >>= 7
        data.append(z)
    return bytes(data)


def pack(values):
    return base64.b85encode(
        lzma.compress(varint_bytes(values), preset=9)
    ).decode("ascii")


def unpack(payload):
    require(type(payload) is str and bool(payload), "empty payload")
    try:
        compressed = base64.b85decode(payload)
        require(
            base64.b85encode(compressed).decode("ascii") == payload,
            "noncanonical base85",
        )
        try:
            data = lzma.decompress(compressed)
        except lzma.LZMAError:
            decoder = zlib.decompressobj()
            data = decoder.decompress(compressed) + decoder.flush()
            require(
                decoder.eof
                and not decoder.unused_data
                and not decoder.unconsumed_tail,
                "invalid legacy stream",
            )
    except (ValueError, UnicodeError, zlib.error, EOFError) as exc:
        raise ValueError("invalid compressed payload") from exc

    out = []
    z = shift = 0
    for byte in data:
        z |= (byte & 127) << shift
        if byte & 128:
            shift += 7
        else:
            require(not shift or byte != 0, "overlong varint")
            out.append(~(z >> 1) if z & 1 else z >> 1)
            z = shift = 0
    require(shift == 0, "truncated varint")
    require(bool(out), "empty integer list")
    return out


def reverse(e, width):
    require(
        type(e) is int and type(width) is int
        and width > 0 and 0 <= e < (1 << width),
        "bit reversal",
    )
    result = 0
    for _ in range(width):
        result = (result << 1) | (e & 1)
        e >>= 1
    return result


class Spec:
    def __init__(self, M, b, G, w, L):
        require(
            all(type(v) is int for v in (M, b, G, w, L))
            and L in (2, 3, 4, 5)
            and min(M, b, G, w) >= 1,
            "geometry",
        )
        self.M, self.b, self.G, self.w, self.L = M, b, G, w, L
        self.U, self.p = M + 1, b + 1
        self.edges = 1 << L
        self.faces = 1 << (2 * L - 2)
        self.contexts = 2 * self.faces
        self.center = 1 << (L - 1)

        # #193. The entire gauge transition must precede the common tail.
        self.T = max(
            G + w,
            max(G, self.U) + min(w, self.p),
            M + (L - 1) * self.p,
        )
        self.B = max(w + self.p, b + (L - 1) * self.p)
        self.height = self.T + 2 * self.B + 4
        require(self.T >= self.G + self.w, "gauge tail cutoff")

        ks = {
            self.kkey(e, h, h + d)
            for e in range(self.edges)
            for h in range(M + 1)
            for d in range(b + 1)
        }
        ys = {
            self.ykey(e, h + max(-d, 0), h + max(d, 0))
            for e in range(self.faces)
            for h in range(G + 1)
            for d in range(-w, w + 1)
        }
        self.op = [(0, i) for i in range(M + 2)] + sorted(ks - {None})
        self.gauge = sorted(ys - {None})

    def kkey(self, e, i, j):
        h, d = min(i, j), abs(i - j)
        if h < 0 or d > self.b or (e == 0 and h == 0):
            return None
        if h >= self.M:
            return 2, self.edges, self.M, d
        return 2, e, h, d

    def ykey(self, e, i, j):
        h, d = min(i, j), j - i
        if h < 0 or abs(d) > self.w or (e == 0 and h == 0):
            return None
        if h >= self.G:
            return 3, self.faces, self.G, d
        return 3, e, h, d

    def factors(self, ctx):
        return tuple(
            (ctx >> k) & (self.edges - 1)
            for k in reversed(range(self.L))
        )

    def bits(self, ctx):
        c = self.center
        return (
            int(bool(ctx & c)),
            int(bool(ctx & (c << 1))) + int(bool(ctx & (c >> 1))),
        )


def check_weights(weights):
    prefix, slope, offset = weights
    require(
        type(slope) is int and type(offset) is int
        and all(type(v) is int for v in prefix),
        "integer weights",
    )
    require(
        slope >= 0 and slope * (len(prefix) + 1) + offset > 0,
        "weight tail",
    )
    require(all(v > 0 for v in prefix), "weight prefix")

    # C28. Exact comparison with the positive floor of one twentieth.
    numerator, denominator = POSITIVE_FLOOR
    require(
        numerator > 0 and denominator > 0
        and 20 * numerator >= denominator,
        "positive floor configuration",
    )
    require(
        all(denominator * v >= numerator * slope for v in prefix),
        "C28 weight floor",
    )


def weight_at(weights, i):
    require(i >= 1, "positive weight index")
    prefix, slope, offset = weights
    return prefix[i - 1] if i <= len(prefix) else slope * i + offset


def values_for(f, D, E, pn, qn, x, y, cone="raw", weights=RAW):
    require(f.L in (3, 4, 5), "format 44 geometry")
    require(cone in MODES, "cone")
    require(
        all(type(v) is int and v > 0 for v in (D, E, pn, qn)),
        "scale or rate",
    )
    check_weights(weights)
    prefix, slope, offset = weights
    require(slope > 0, "format 44 weight slope")
    values = [
        44, f.M, f.b, f.G, f.w, D, E, pn, qn, f.L,
        MODES.index(cone), slope, offset, len(prefix),
        *prefix,
        *(x[k] for k in f.op),
        *(y[k] for k in f.gauge),
    ]
    require(all(type(v) is int for v in values), "noninteger coordinate")
    return values


def split(values):
    require(
        isinstance(values, (tuple, list))
        and all(type(v) is int for v in values),
        "noninteger payload",
    )
    require(len(values) >= 9 and values[0] in (1, 3, 43, 44), "format")
    version = values[0]
    M, b, G, w = values[1:5]
    D, E, pn, qn = values[5:9]
    require(min(M, b, G, w) >= 1, "geometry")
    require(min(D, E, pn, qn) > 0, "scale or rate")

    k, cone, weights = 9, "raw", RAW
    L = 2 if version == 1 else 3

    if version in (43, 44):
        require(len(values) >= 14, "header")
        L, mode, slope, offset, length = values[9:14]
        if version == 43:
            require(L in (3, 4) and mode in (0, 1), "legacy mode")
        else:
            require(L in (3, 4, 5) and mode in (0, 1, 2), "mode")
            require(slope > 0, "format 44 weight slope")
        require(0 <= length <= len(values) - 14, "weight count")
        k = 14 + length
        cone = MODES[mode]
        weights = tuple(values[14:k]), slope, offset
        if version == 44 or cone != "raw":
            check_weights(weights)

    # Count before constructing the key sets.
    edges = 1 << L
    faces = 1 << (2 * L - 2)
    op_count = M + 2 + edges * M * (b + 1)
    gauge_count = faces * G * (2 * w + 1)
    require(
        len(values) == k + op_count + gauge_count,
        "coordinate count",
    )

    f = Spec(M, b, G, w, L)
    end = k + len(f.op)
    require(len(values) == end + len(f.gauge), "coordinate layout")
    return (
        f, D, E, pn, qn,
        dict(zip(f.op, values[k:end])),
        dict(zip(f.gauge, values[end:])),
        cone, weights,
    )


def matrix(n, width, entry):
    return [
        {
            j: v
            for j in range(max(0, i - width), min(n, i + width + 1))
            if (v := entry(i, j))
        }
        for i in range(n)
    ]


def transpose(a):
    out = [{} for _ in a]
    for i, row in enumerate(a):
        for j, v in row.items():
            out[j][i] = v
    return out


def operators(f, x, D, n):
    r = [x[0, min(i, f.U)] for i in range(n + 1)]
    K, P, cache = [], [], {}
    for e in range(f.edges):
        signature = tuple(
            x.get(f.kkey(e, i, i + d), 0)
            for i in range(f.M)
            for d in range(f.p)
        )
        if signature not in cache:
            def k(i, j):
                return x.get(f.kkey(e, i, j), 0)

            def p(i, j):
                return (
                    D * D * (i == j)
                    - (r[i] + r[i + 1]) * k(i, j)
                    + r[i] * k(i - 1, j)
                    + r[i + 1] * k(i + 1, j)
                )

            cache[signature] = matrix(n, f.b, k), matrix(n, f.p, p)

        a, b = cache[signature]
        K.append(a)
        P.append(b)
    return K, P


def gauges(f, y, n):
    out = []
    cache = {}
    for e in range(f.faces):
        signature = tuple(
            y.get(f.ykey(e, h + max(-d, 0), h + max(d, 0)), 0)
            for h in range(f.G)
            for d in range(-f.w, f.w + 1)
        )
        if signature not in cache:
            cache[signature] = matrix(
                n, f.w, lambda i, j: y.get(f.ykey(e, i, j), 0)
            )
        out.append(cache[signature])
    return out


def cone_forms(head, p, weights):
    check_weights(weights)
    prefix, slope, _ = weights
    R = max(head, len(prefix) + 1 + p)

    def w(i):
        return weight_at(weights, i)

    def key(i, j):
        return (i, j) if i < head else (-1, abs(i - j))

    def add(row, k, value):
        row[k] = row.get(k, 0) + value

    moment = {}
    for d in range(-p, p + 1):
        row = {k: slope * slope * v for k, v in moment.items()}
        add(row, (-1, abs(d)), w(R + d) * w(R + 1))
        yield row
        add(moment, (-1, abs(d)), d)

    for i in range(1, R):
        wi, wn = w(i), w(i + 1)
        row = {}
        if i <= p:
            add(row, key(i, 0), wn)
        if i + 1 <= p:
            add(row, key(i + 1, 0), -wi)
        if row:
            yield row

        row = {}
        for j in range(max(1, i - p), i + p + 2):
            if abs(i - j) <= p:
                add(row, key(i, j), w(j) * wn)
            if abs(i + 1 - j) <= p:
                add(row, key(i + 1, j), -w(j) * wi)
            yield row.copy()


def split_ok_exact(head_rows, bulk, weights):
    p = len(bulk) - 1
    require(p >= 0 and min(bulk) >= 0, "bulk positivity")
    require(
        all(
            j >= 0 and abs(i - j) <= p and v >= 0
            for i, row in enumerate(head_rows)
            for j, v in row.items()
        ),
        "head positivity or bandwidth",
    )
    for form in cone_forms(len(head_rows), p, weights):
        z = sum(
            a * (bulk[j] if i < 0 else head_rows[i].get(j, 0))
            for (i, j), a in form.items()
        )
        require(z >= 0, ("split invariance", z))


def apply(cols, vec):
    out = {}
    for j, v in vec.items():
        for i, a in cols[j].items():
            out[i] = out.get(i, 0) + a * v
    return {i: v for i, v in out.items() if v}


def check_kernel(f, x, D, cone, weights, n):
    require(cone in MODES, "cone")
    require(type(D) is int and D > 0, "kernel scale")
    require(
        all(type(x[k]) is int for k in f.op),
        "integer kernel",
    )
    S = D * D
    require(all(x[0, i] > 0 for i in range(f.U + 1)), "conductance")
    require(x[0, 0] <= D, "ground normalization")
    head = f.U + f.p + 1
    require(n >= head + f.p + 2, "short kernel truncation")

    if cone in ("split", "subcone2"):
        check_weights(weights)

    K, P = operators(f, x, D, n)
    transposed = {}
    pt = []
    for mat in P:
        ident = id(mat)
        if ident not in transposed:
            transposed[ident] = transpose(mat)
        pt.append(transposed[ident])

    bulk = [P[0][f.U].get(f.U + d, 0) for d in range(f.p + 1)]

    for e, mat in enumerate(P):
        for i, row in enumerate(mat):
            for j in range(max(0, i - f.p), min(n, i + f.p + 1)):
                v = row.get(j, 0)
                require(v >= 0, ("transfer positivity", e, i, j))
                if min(i, j) >= f.U:
                    require(
                        v == bulk[abs(i - j)],
                        ("common symmetric tail", e, i, j),
                    )

        for j in range(n - f.p):
            k = K[e][0].get(j, 0)
            require(k >= 0 and (e or not k), ("ground loss", e, j))
            require(
                sum(pt[e][j].values()) == S - x[0, 0] * k,
                ("column mass", e, j),
            )

        if cone in ("split", "subcone2"):
            split_ok_exact(mat[:head], bulk, weights)

    require(pt[0][0] == {0: S}, "empty column")
    v = {0: 1}
    for bit in reversed(range(f.L)):
        v = apply(pt[1 << bit], v)
    require(sum(v.values()) < S ** f.L, "singleton loss")
    return K, P, pt


def ray_values(rows, weights, t):
    require(len(rows) >= t, "ray height")
    w = [0] + [weight_at(weights, i) for i in range(1, t)]

    yield rows[0].get(0, 0)
    top = 0
    for j in range(1, t):
        top += w[j] * rows[0].get(j, 0)
        yield top

    col = 0
    sums = [0] * t
    for i in range(1, t):
        row = rows[i]
        col += w[i] * row.get(0, 0)
        yield col
        acc = 0
        for j in range(1, t):
            acc += w[i] * w[j] * row.get(j, 0)
            sums[j] += acc
            yield sums[j]


def propagated_rays(f, pt, weights, t, extra=0):
    """Return the exact truncated propagated rays, including the ground ray."""
    check_weights(weights)
    require(t >= 1 and extra >= 0, "propagated ray dimensions")
    K_sat = t + f.p
    count = K_sat + extra
    require(len(pt) == f.edges, "propagated edge count")
    require(all(len(cols) >= count for cols in pt), "short propagation")

    out = []
    cache = {}
    for e in range(f.edges):
        cols = pt[e]
        ident = id(cols)
        if ident not in cache:
            ground = [0] * t
            for i, v in cols[0].items():
                if i < t:
                    ground[i] = v
            rays = [tuple(ground)]

            acc = [0] * t
            for k in range(1, count):
                wk = weight_at(weights, k)
                for i, v in cols[k].items():
                    if i < t:
                        acc[i] += wk * v
                rays.append(tuple(acc))

            cache[ident] = tuple(rays)
        out.append(cache[ident])
    return tuple(out)


def unique_ray_steps(PR, edges, t):
    """Encode the ordered unique rays by sparse successive differences."""
    seen = set()
    previous = (0,) * t
    steps = []
    for e in edges:
        for k, ray in enumerate(PR[e]):
            if ray in seen:
                continue
            seen.add(ray)
            delta = tuple(
                (i, a - b)
                for i, (a, b) in enumerate(zip(ray, previous))
                if a != b
            )
            steps.append((e, k, delta))
            previous = ray
    require(bool(steps), "empty propagated ray family")
    return tuple(steps)


def subcone_checker(f, pt, weights, t):
    PR = propagated_rays(f, pt, weights, t)
    high = 1 << (f.L - 1)
    mask = high - 1

    left = tuple(
        unique_ray_steps(PR, (pL, high | pL), t)
        for pL in range(high)
    )
    right = tuple(
        unique_ray_steps(PR, (pR << 1, (pR << 1) | 1), t)
        for pR in range(high)
    )

    def check(c, rows):
        require(len(rows) == t, "subcone residual height")
        if not any(rows):
            return
        es = f.factors(c)
        pL = es[0] >> 1
        pR = es[-1] & mask
        UL = left[pL]
        VR = right[pR]

        compact = tuple(tuple(row.items()) for row in rows)
        uR = [0] * t

        # Each step updates u transpose R exactly. The right-hand
        # accumulation then evaluates every distinct propagated ray.
        for eL, kL, deltaL in UL:
            for i, a in deltaL:
                for j, v in compact[i]:
                    uR[j] += a * v

            value = 0
            for eR, kR, deltaR in VR:
                for j, b in deltaR:
                    value += uR[j] * b
                require(
                    value >= 0,
                    ("subcone2 residual", c, eL, kL, eR, kR, value),
                )

    return check


def residual_row_checker(f, pt, cone, weights, t):
    require(cone in MODES, "residual cone")
    if cone == "subcone2":
        return subcone_checker(f, pt, weights, t)

    if cone == "split":
        def check_split(c, rows):
            for k, v in enumerate(ray_values(rows, weights, t)):
                require(v >= 0, ("split residual", c, divmod(k, t), v))

        return check_split

    def check_raw(c, rows):
        for i, row in enumerate(rows):
            for j, v in row.items():
                require(v >= 0, ("raw residual", c, i, j, v))

    return check_raw


def residual_check(f, K, P, pt, Y, D, E, pn, qn, cone, weights, stop):
    S, B, L = D * D, f.B, f.L
    factor = qn * D * S ** (L - 2)
    t = f.T + B
    require(f.T >= f.G + f.w, "gauge tail cutoff")
    require(
        stop >= max(H_BIG, f.T + 12) + B
        and stop + B <= len(P[0]),
        "residual scan bounds",
    )
    require(
        len(K) == len(P) == len(pt) == f.edges
        and len(Y) == f.faces,
        "residual dimensions",
    )
    require(
        all(
            len(mat) == len(P[0])
            for mats in (K, P, pt, Y)
            for mat in mats
        ),
        "matrix truncation mismatch",
    )

    def norm(mats):
        seen = set()
        result = 0
        for mat in mats:
            ident = id(mat)
            if ident in seen:
                continue
            seen.add(ident)
            result = max(
                result,
                max(sum(map(abs, row.values())) for row in mat),
            )
        return result

    kn, yn = norm(K), norm(Y)
    opnorm = max(S, norm(P), norm(pt))
    bound = (
        2 * factor * yn * opnorm
        + 2 * E * max(qn, 2 * pn) * L * kn * opnorm ** (L - 1)
    )
    bits = (2 * bound + 1).bit_length() + 1
    radix = 1 << bits
    half, mask = radix >> 1, radix - 1

    def encoded(a):
        return [
            sum(v << (bits * (B + j - i)) for j, v in row.items())
            for i, row in enumerate(a)
        ]

    def stencil(a):
        return [
            tuple((j, bits * (j - i), v) for j, v in row.items())
            for i, row in enumerate(a)
        ]

    def transform(mats, fn):
        cache = {}
        result = []
        for mat in mats:
            ident = id(mat)
            if ident not in cache:
                cache[ident] = fn(mat)
            result.append(cache[ident])
        return result

    def mul(a, z):
        return [
            sum(
                v * (z[j] << s if s >= 0 else z[j] >> -s)
                for j, s, v in row
            )
            for row in a
        ]

    kd = transform(K, encoded)
    pd = transform(P, encoded)
    yd = transform(Y, encoded)
    ks = transform(K, stencil)
    ps = transform(P, stencil)
    pts = transform(pt, stencil)
    ys = transform(Y, stencil)

    @lru_cache(None)
    def product(es):
        if len(es) == 1:
            return pd[es[0]]
        return mul(ps[es[0]], product(es[1:]))

    @lru_cache(None)
    def suffix(es):
        if len(es) == 1:
            return kd[es[0]]
        a = mul(ks[es[0]], product(es[1:]))
        return [u + S * v for u, v in zip(a, suffix(es[1:]))]

    def full_suffix(es):
        a = mul(ks[es[0]], product(es[1:]))
        return [u + S * v for u, v in zip(a, suffix(es[1:]))]

    check_rows = residual_row_checker(f, pt, cone, weights, t)

    try:
        for base in range(f.contexts):
            if base & f.center:
                continue

            hi = base | f.center
            H = [
                u - v for u, v in zip(
                    full_suffix(f.factors(hi)),
                    full_suffix(f.factors(base)),
                )
            ]

            for c in (base, hi):
                es = f.factors(c)
                s, nb = f.bits(c)
                coeff = E * (s * qn - (1 - s) * nb * pn)
                a = mul(ys[c >> 1], pd[es[-1]])
                b = mul(pts[es[0]], yd[c & (f.faces - 1)])
                rows = [{} for _ in range(t)]

                for i in range(stop):
                    z = factor * (a[i] - b[i]) - coeff * H[i]
                    if not z:
                        continue

                    # #110. A nonzero row beyond t necessarily lies
                    # entirely in the forbidden common tail.
                    require(i < t, ("nonzero tail", c, i))

                    for j in range(i - B, i + B + 1):
                        v = ((z + half) & mask) - half
                        z = (z - v) >> bits
                        if v:
                            require(
                                j >= 0 and min(i, j) < f.T,
                                ("nonzero tail", c, i, j, v),
                            )
                            require(j < t, ("residual support", c, i, j))
                            require(abs(v) <= bound, "packed residual bound")
                            rows[i][j] = v
                        if not z:
                            break
                    require(z == 0, ("residual bandwidth", c, i))

                check_rows(c, rows)
    finally:
        product.cache_clear()
        suffix.cache_clear()


def stress_test(f, x, D, pn, qn):
    S = D * D
    n = max(f.height, (32 + f.L) * f.p + 2)
    _, P = operators(f, x, D, n)
    cols = list(map(transpose, P))

    # C31. The reversal width is the actual edge width.
    rev = [reverse(e, f.L) for e in range(f.edges)]
    powers = [S ** k for k in range(33 + f.L)]

    @lru_cache(None)
    def suffix(mask):
        if not mask:
            return {0: 1}
        return apply(
            cols[rev[mask & (f.edges - 1)]],
            suffix(mask >> 1),
        )

    @lru_cache(None)
    def mass(odd):
        if not odd:
            return 1, 0
        padded = odd << (f.L - 1)
        return sum(suffix(padded).values()), padded.bit_length()

    masks = (*range(1, 2048), *((1 << k) - 1 for k in range(1, 25)))

    try:
        for mask in masks:
            length = mask.bit_length()

            def scaled(word):
                odd = word >> ((word & -word).bit_length() - 1) if word else 0
                m, k = mass(odd)
                exponent = length + f.L - k
                require(0 <= exponent < len(powers), "stress scaling")
                return m * powers[exponent]

            base = scaled(mask)
            bits = mask << 1
            drift = 0

            for i in range(length + 2):
                flag = 1 << i
                nb = (
                    int(bool(bits & (flag << 1)))
                    + int(bool(bits & (flag >> 1)))
                )
                rate = qn if bits & flag else pn * nb
                if rate:
                    drift += rate * (scaled(bits ^ flag) - base)

            require(drift <= 0, ("stress drift", mask, drift))
    finally:
        suffix.cache_clear()
        mass.cache_clear()


def verify(values, stress=False, tail_height=H_BIG):
    f, D, E, pn, qn, x, y, cone, weights = split(values)
    require(f.L in (3, 4, 5), "lift the legacy two-site certificate first")
    require(type(tail_height) is int and tail_height >= 0, "tail height")
    require(f.T >= f.G + f.w, "gauge tail cutoff")

    stop = max(H_BIG, tail_height, f.T + 12) + f.B

    # #110. Extend the minimum scan through the full interval
    # [T, T + H_BIG), with enough rows for either orientation.
    stop = max(stop, f.T + H_BIG + f.B)
    n = max(f.height, stop + f.B + 2)
    require(stop >= f.T + H_BIG + f.B, "short zero-tail scan")
    require(stop <= n - f.B, "insufficient residual padding")

    K, P, pt = check_kernel(f, x, D, cone, weights, n)
    Y = gauges(f, y, n)
    require(not Y[0][0] and all(0 not in row for row in Y[0]), "empty gauge")

    residual_check(f, K, P, pt, Y, D, E, pn, qn, cone, weights, stop)

    if stress:
        stress_test(f, x, D, pn, qn)
    return pn, qn


def source_for(values, source):
    marker = "PAYLOAD = " + '""'
    require(type(source) is str, "publication source")
    require(source.count(marker) == 1, "publication template marker")
    split(values)
    out = source.replace(marker, "PAYLOAD = " + repr(pack(values)))
    require(len(out.encode("utf-8")) <= MAX_BYTES, "publication size")
    return out


def sparse_product(a, b):
    require(len(a) == len(b), "product dimension")
    result = []
    for row in a:
        out = {}
        for k, x in row.items():
            for j, y in b[k].items():
                out[j] = out.get(j, 0) + x * y
        result.append({j: v for j, v in out.items() if v})
    return result


def seed2():
    """Exact two-site kernel and oriented gauge at rate two."""
    f = Spec(1, 1, 2, 1, 2)
    x, y = {}, {}

    for key in f.op:
        if key[0] == 0:
            x[key] = 2 if key[1] == 0 else 1
        else:
            _, e, h, d = key
            x[key] = int(d == 0 and (h >= 1 or bool(e & 1)))

    for key in f.gauge:
        _, e, h, d = key
        r, s = (e >> 1) & 1, e & 1
        if h == 0 and d == 0:
            y[key] = 1 if s else -4 * r
        elif abs(d) == 1 and (h >= 1 or s):
            y[key] = 1 if d > 0 else -1
        else:
            y[key] = 0

    return f, x, y


@lru_cache(None)
def smoke_coordinates(L):
    """Dress the exact two-site residual on both sides by positive transfers."""
    require(L in (3, 4, 5), "smoke geometry")
    old, x2, y2 = seed2()
    f = Spec(1, 1, L + 1, L - 1, L)
    m = (L - 1) >> 1
    n = max(32, f.G + f.w + 2 * L + 4)

    _, transfer = operators(old, x2, 2, n)
    transfer = transfer[:2]
    trans = list(map(transpose, transfer))
    gauge = gauges(old, y2, n)

    x, y = {}, {}
    for key in f.op:
        if key[0] == 0:
            x[key] = x2[key]
        else:
            _, e, h, d = key
            s = (e >> m) & 1
            x[key] = x2.get(old.kkey(s, h, h + d), 0)

    @lru_cache(None)
    def dressed(symbols):
        r, s = symbols[m - 1], symbols[m]
        a = gauge[(r << 1) | s]

        for j in range(m - 1, -1, -1):
            a = sparse_product(trans[symbols[j]], a)

        for j in range(m + 1, L - 1):
            a = sparse_product(a, transfer[symbols[j]])

        return a

    for key in f.gauge:
        _, e, h, d = key
        symbols = tuple(
            (e >> (L - 2 - j + m)) & 1
            for j in range(L - 1)
        )
        i, j = h + max(-d, 0), h + max(d, 0)
        y[key] = dressed(symbols)[i].get(j, 0)

    dressed.cache_clear()
    return f, x, y


def smoke_values(L, cone="raw"):
    f, x, y = smoke_coordinates(L)
    return values_for(f, 2, 4 ** (L - 1), 2, 1, x, y, cone, RAW)


def expect_rejection(fn, label):
    try:
        fn()
    except ValueError:
        return
    raise ValueError(("accepted tamper", label))


def selftest():
    test_values = [0, 1, -1, 63, -64, 64, -65, 1 << 257, -(1 << 300)]
    require(unpack(pack(test_values)) == test_values, "lzma codec")
    legacy = base64.b85encode(
        zlib.compress(varint_bytes(test_values), 9)
    ).decode("ascii")
    require(unpack(legacy) == test_values, "legacy codec")

    expect_rejection(
        lambda: check_weights(((1,), 21, 0)),
        "C28 floor",
    )
    check_weights(((1,), 20, 0))

    old, x2, y2 = seed2()
    legacy_values = [
        1, old.M, old.b, old.G, old.w, 2, 4, 2, 1,
        *(x2[k] for k in old.op),
        *(y2[k] for k in old.gauge),
    ]
    require(split(legacy_values)[0].L == 2, "format 1")

    stop2 = old.T + H_BIG + old.B
    n2 = stop2 + old.B + 2
    K2, P2, pt2 = check_kernel(old, x2, 2, "split", RAW, n2)
    Y2 = gauges(old, y2, n2)
    residual_check(
        old, K2, P2, pt2, Y2, 2, 4, 2, 1, "raw", RAW, stop2
    )

    for L in (3, 4, 5):
        f, x, y = smoke_coordinates(L)

        for e in range(f.edges):
            require(reverse(reverse(e, f.L), f.L) == e, "edge reversal")

        for c in range(f.contexts):
            cr = reverse(c, 2 * f.L - 1)
            expected = tuple(
                reverse(e, f.L) for e in reversed(f.factors(c))
            )
            require(f.factors(cr) == expected, "context reversal")

        if L == 3:
            legacy3 = [
                3, f.M, f.b, f.G, f.w, 2, 4 ** (L - 1), 2, 1,
                *(x[k] for k in f.op),
                *(y[k] for k in f.gauge),
            ]
            require(verify(legacy3) == (2, 1), "format 3")

        if L in (3, 4):
            legacy43 = smoke_values(L, "split")
            legacy43[0] = 43
            require(verify(legacy43) == (2, 1), "format 43")

        t = f.T + f.B
        n = max(f.height, t + f.p + 3)
        _, _, pt = check_kernel(f, x, 2, "subcone2", RAW, n)
        PR = propagated_rays(f, pt, RAW, t, extra=1)

        # C22. Include one extra ray to test saturation directly.
        for e in range(f.edges):
            require(
                PR[e][t + f.p] == PR[e][t + f.p - 1],
                ("C22 saturation", L, e),
            )

        for mode, cone in enumerate(MODES):
            values = smoke_values(L, cone)
            require(values[0] == 44 and values[10] == mode, "mode layout")
            require(unpack(pack(values)) == values, "certificate codec")
            require(verify(values, stress=True) == (2, 1), ("smoke", L, cone))

            bad_rate = values.copy()
            bad_rate[7] -= 1
            expect_rejection(
                lambda: verify(bad_rate),
                ("rate", L, cone),
            )

            bad_kernel = values.copy()
            bad_kernel[14 + bad_kernel[13]] = 0
            expect_rejection(
                lambda: verify(bad_kernel),
                ("kernel", L, cone),
            )

            check = residual_row_checker(f, pt, cone, RAW, t)
            rows = [{} for _ in range(t)]
            rows[0][0] = 1
            check(0, rows)
            rows[0][0] = -rows[0][0]
            expect_rejection(
                lambda: check(0, rows),
                ("flipped residual", L, cone),
            )

            bad_gauge = values.copy()
            gauge_start = 14 + values[13] + len(f.op)
            gauge_key = f.ykey(1, 0, 0)
            gauge_index = gauge_start + f.gauge.index(gauge_key)
            bad_gauge[gauge_index] += 1 << 40
            expect_rejection(
                lambda: verify(bad_gauge),
                ("gauge", L, cone),
            )

    print("PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", action="store_true")
    parser.add_argument("--stress", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()

    if args.selftest:
        selftest()
        return

    if not PAYLOAD:
        parser.error("empty template, embed a certificate with source_for")

    pn, qn = verify(unpack(PAYLOAD), stress=args.stress)
    sep = chr(47)
    interval = ["15517" + sep + "10000", str(pn) + sep + str(qn)]
    print(json.dumps({"interval": interval} if args.site else interval))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, lzma.LZMAError, OverflowError) as exc:
        print("REJECT", str(exc), file=sys.stderr)
        sys.exit(1)
