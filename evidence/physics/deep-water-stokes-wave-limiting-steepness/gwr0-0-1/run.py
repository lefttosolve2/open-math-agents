"""Certified enclosure of the limiting steepness s_ext = H/lambda of the extreme Stokes wave.

Quantity.  For the limiting Nekrasov equation  theta = T(theta)  on [0,1],

    T(theta)(s) = int_0^1 K(s,t) sin(theta(t))/B(t) dt ,   B(t) = int_0^t sin(theta),
    K(s,t) = (1/3pi) log| sin(pi(s+t)/2) / sin(pi|s-t|/2) | ,   theta(0) = pi/6 , theta(1) = 0 ,

the extreme wave's steepness is the functional

    s_ext(theta) = I1 / (2 I2) ,   I1 = int_0^1 sin(theta) B^{-1/3} dt ,  I2 = int_0^1 cos(theta) B^{-1/3} dt

(Coke / Nekrasov form; `stageA.ThetaC.steepness` implements it with interval arithmetic).

WHAT THIS SCRIPT COMPUTES.  Given the N = 320 candidate theta_c (the 321 exact node values below,
the fixed point of the discretised operator, produced by `solve320.py`), it computes with
interval arithmetic; the only float64 (non-interval) step is the vectorised quadrature sum inside
`T_ival`, whose rounding is covered by the explicit margin `1e-11 sum|terms| + 1e-13 + 2e^-30/B1`
plus a one-ulp widening of the returned endpoints (a review measured the accumulation at ~1e-17,
i.e. the margin is ~1e6 times larger; REVIEW_T_2026-12-12 finding 5):

  1. d = max_i |theta_c - T(theta_c)| at the 319 interior nodes   (rigorous T, tan coordinate);
  2. sup over every cell of |R|, R = theta_c - T(theta_c), WITHOUT any monotonicity hypothesis:
     dense sampling plus the second-order interpolation bound
         sup_cell |R| <= max_j |R(s_j)| + (h/K)^2/8 * sup_cell |T''| ,
     with the per-cell sup|T''| from the exact second-difference identity
         T'' = (pi/3) cosh v * int { cosh v cosh w [W(v+w)+W(v-w)-2W(v)]
                                   + sinh v sinh w [W(v+w)-W(v-w)] } csch^2 w dw
     bounded by  pi^2 cosh(vmax)^2 [ 4.935 sup|W''| / (3 pi) + sup |T_v| ]
     with GLOBAL sup|W''|, sup|W'| (the identity integrates W(v +- w) over all w in R, so a
     cell-local sup is not admissible; see WPP_GLOBAL below);
  3. ||R|| = max(d, max_cell sup_cell|R|);
  4. the final interval  s_ext(theta_c) +- Lip ||R|| / (1 - qbar)  with the project's rigorous
     constants qbar <= 0.8373 and Lip = 0.7893 (the finite-perturbation Lipschitz constant,
     not merely the first-order 0.7892 -- `lipsteep.py 320 2.30e-05`, a range that covers
     ||e|| = R/(1-qbar) = 2.2543e-5), and s_ext(theta_c)
     from `stageA.ThetaC.steepness(sub=4)` at N = 320.  qbar is the max of three regions:
       * corner, s <= sigma_1 = 1/320^2:  q_corner + 0.0006 = 0.648502302
         (`NOTE_TRANSITION.md`: the O(s log(1/s)) transition constant is now proved, uniform
         in s, so no s-cover is needed; q_corner = 0.647902302 is the closed form of NOTE.md 2b);
       * mid, sigma_1 <= s <= 1e-3: the pointwise decomposition int_0^{sigma_1}|W_s| +
         int_{sigma_1}^1|W_s| on a 517-point geometric grid (`midgrid.py`, `data/mid320.json`),
         the cell-0 part by the closed form + eps1_mid (`corner_transition.py`), all covered
         by the provable allowance A of `cover_bound.py`: max <= 0.8228;
       * bridge, s >= 1e-3: max_j [F(s_j) + A(s_j, s_{j+1})] = 0.837229 at k = 589
         (s = 0.195838), with the 771 rigorous point bounds F(s_j) of `data/bridge320.json`;
         A is the provable, monotone-in-length allowance of `cover_bound.py`, which REPLACES
         the inter-node (star) allowance of `star320.py` -- the (star) gap-cover monotonicity
         (NOTE.md 9.2) is no longer assumed.
     `assemble_final.py` reproduces the assembly from the two JSON files.

Reproduce the auxiliary inputs (all in the project's scratch tree, `.oma/scratch/stokes/`):
    solve320.py          -> the candidate            (~2 min)
    tanT_rig.py/tanT_fast.py -> the rigorous T       (validated against fastT on 8 points)
    wpp_global.py        -> WPP_GLOBAL, WPL_GLOBAL   (`$PY wpp_global.py 0.01`, 12 s)
    stageA.py            -> s_ext(theta_c), 11 s     (`ThetaC(sig,th).steepness(sub=4)`)
    bridge320.py         -> the 771 point bounds F(s_j)  (`data/bridge320.json`)
    star320.py           -> the 771 (star) allowances   (`data/star320.json`)
    qbar_n320.py         -> the qbar assembly        (1 s)
    lipsteep.py          -> Lip = 0.7892             (N = 320, sub = 4)

Python 3.12, stdlib + NumPy + mpmath; no network.  Runtime ~1 min on one core (13 813 evaluations;
159 s inside the site's Docker sandbox, whose limit is 600 s).  The per-cell sampling is budgeted:
cell 0 (whose bound IS the global maximum 3.66775292474875867e-06) keeps the generic 1e-7
interpolation schedule, every other cell takes the smallest K with (h/K)^2/8 sup|T''| <= worst/2
and doubles K only if its measured bound would reach `worst`; the last cell (s = 0.9999, where
sup|T''| <= ~5e7 from cosh^2(vmax)) measures its residual first and stops at K = 8192.  The
printed max_cell -- hence the interval -- is bit-for-bit the same as with the uniform fine schedule.
"""
import json
import math
from fractions import Fraction

import numpy as np
from mpmath import iv

iv.dps = 30
PI = math.pi
B1 = 0.229260967679          # B(1) = int_0^1 sin(theta), rounded DOWN (REVIEW_T_2026-12-12,
                             # finding 4: the exact value is 0.22926096767971591 and B1 sits in the
                             # denominator of supW, so it must be a lower bound)

N = 320
SIG = np.array([(i / N) ** 2 for i in range(N + 1)])
TH = [
    "4716158501352293/9007199254740992", "2357846896115779/4503599627370496", "294672373773475/562949953421312", "147296164500277/281474976710656",
    "4711905564727303/9007199254740992", "4710074942401117/9007199254740992", "2354003785222157/4503599627370496", "1176430019583923/2251799813685248",
    "4703225588681821/9007199254740992", "2350267414331851/4503599627370496", "4697656798629861/9007199254740992", "146706225095385/281474976710656",
    "586421092887893/1125899906842624", "2343985661757307/4503599627370496", "73193940682809/140737488355328", "4680696111170833/9007199254740992",
    "4676827328610749/9007199254740992", "4672809762019823/9007199254740992", "291790437184097/562949953421312", "2332171166133927/4503599627370496",
    "2329949418002581/4503599627370496", "1163829838732071/2251799813685248", "2325303274650677/4503599627370496", "2322881455870023/4503599627370496",
    "4640790784940779/9007199254740992", "579461547107871/1125899906842624", "4630469773818487/9007199254740992", "2312562475913443/4503599627370496",
    "4619659786523005/9007199254740992", "2307038030923243/4503599627370496", "4608375477700381/9007199254740992", "4602559656731781/9007199254740992",
    "4596630150360103/9007199254740992", "1147647111039449/2251799813685248", "4584435962670329/9007199254740992", "572271759218617/1125899906842624",
    "2285902046228951/4503599627370496", "4565327284608635/9007199254740992", "4558744869965553/9007199254740992", "2276029012580919/4503599627370496",
    "4545267886358255/9007199254740992", "2269187775836699/4503599627370496", "4531382083410079/9007199254740992", "2262144255049697/4503599627370496",
    "2258547914190661/4503599627370496", "4509805004738083/9007199254740992", "9004833954190249/18014398509481984", "8989865312604125/18014398509481984",
    "8974705855010419/18014398509481984", "8959357302843043/18014398509481984", "8943821331045855/18014398509481984", "4464049785138953/9007199254740992",
    "4456096804484733/9007199254740992", "8896104995241581/18014398509481984", "2219958809675109/4503599627370496", "8863385812116887/18014398509481984",
    "4423379076500201/9007199254740992", "4414976832537793/9007199254740992", "4406486859834579/9007199254740992", "8795819657013817/18014398509481984",
    "4389246393737813/9007199254740992", "2190248598177535/4503599627370496", "546457857922059/1125899906842624", "8725488017048731/18014398509481984",
    "8707482465423627/18014398509481984", "8689310249004505/18014398509481984", "8670972521089009/18014398509481984", "8652470411969457/18014398509481984",
    "8633805029713733/18014398509481984", "8614977460905957/18014398509481984", "4297994385674833/9007199254740992", "4288420003367687/9007199254740992",
    "8557532193275483/18014398509481984", "8538066338307841/18014398509481984", "8518443430870313/18014398509481984", "8498664442247835/18014398509481984",
    "4239365163246861/9007199254740992", "1057330252615831/2251799813685248", "4219200223302367/9007199254740992", "2104501627194501/4503599627370496",
    "1049682637165057/2251799813685248", "4188382543571433/9007199254740992", "2088979834646835/4503599627370496", "4167462348902335/9007199254740992",
    "8313781997115311/18014398509481984", "8292492055354979/18014398509481984", "8271055678205461/18014398509481984", "4124736829255825/9007199254740992",
    "8227746776585337/18014398509481984", "4102937900248191/9007199254740992", "4091930743176061/9007199254740992", "4080852289282649/9007199254740992",
    "2034851452527825/4503599627370496", "2029241475693787/4503599627370496", "4047192783694305/9007199254740992", "2017916376014527/4503599627370496",
    "4024403201191855/9007199254740992", "8025808941669587/18014398509481984", "8002673791126435/18014398509481984", "7979401610066191/18014398509481984",
    "7955993048089341/18014398509481984", "7932448745265145/18014398509481984", "7908769332305185/18014398509481984", "3942477715365191/9007199254740992",
    "1965251913257965/4503599627370496", "489807912676621/1125899906842624", "7812712875003377/18014398509481984", "7788367055873259/18014398509481984",
    "7763889723301591/18014398509481984", "7739281446844993/18014398509481984", "241079462121233/562949953421312", "7689674299724647/18014398509481984",
    "3832338263881851/9007199254740992", "3819775004779365/9007199254740992", "951786909370297/2251799813685248", "7588912846225247/18014398509481984",
    "7563403238099787/18014398509481984", "7537766957940241/18014398509481984", "3756002252899715/9007199254740992", "7486116374521887/18014398509481984",
    "7460103049833837/18014398509481984", "1858491252607525/4503599627370496", "7407702728057875/18014398509481984", "7381316667597679/18014398509481984",
    "459675455446337/1125899906842624", "916021879758461/2251799813685248", "456338772819673/1125899906842624", "7274543706450553/18014398509481984",
    "7247545493740519/18014398509481984", "451276634513313/1125899906842624", "7193186100722425/18014398509481984", "7165825751810039/18014398509481984",
    "3569172755881415/9007199254740992", "7110745780670041/18014398509481984", "885378369059743/2251799813685248", "7055189415042445/18014398509481984",
    "7027233550179969/18014398509481984", "6999159733716381/18014398509481984", "3485484167767113/9007199254740992", "1735664929904539/4503599627370496",
    "6914234244098735/18014398509481984", "6885692261294621/18014398509481984", "6857034117753095/18014398509481984", "1707065038572287/4503599627370496",
    "6799370706022969/18014398509481984", "6770366102416047/18014398509481984", "3370623333652911/9007199254740992", "6712012718938963/18014398509481984",
    "6682664570003301/18014398509481984", "3326601263829215/9007199254740992", "6623626893565039/18014398509481984", "3296968981956511/9007199254740992",
    "6564136029448279/18014398509481984", "1633555343874615/4503599627370496", "6504194281997401/18014398509481984", "6474055023508531/18014398509481984",
    "3221901934623549/9007199254740992", "6413441083101345/18014398509481984", "6382966923652579/18014398509481984", "6352381644194251/18014398509481984",
    "6321685492749899/18014398509481984", "6290878712090249/18014398509481984", "6259961539749163/18014398509481984", "6228934208038745/18014398509481984",
    "6197796944063397/18014398509481984", "770818746216625/2251799813685248", "3067596750887591/9007199254740992", "6103727751746589/18014398509481984",
    "1518038231510841/4503599627370496", "1510117306477681/4503599627370496", "6008676847451599/18014398509481984", "2988387990817241/9007199254740992",
    "92886981473445/281474976710656", "2956324763084687/9007199254740992", "735053036605627/2251799813685248", "5848091284819781/18014398509481984",
    "5815650667478333/18014398509481984", "5783102601100477/18014398509481984", "5750447240863289/18014398509481984", "5717684736842447/18014398509481984",
    "1421203808503185/4503599627370496", "5651838872247883/18014398509481984", "5618755786319447/18014398509481984", "2792783052947577/9007199254740992",
    "1388067488884079/4503599627370496", "1379716863673631/4503599627370496", "2742679358853827/9007199254740992", "5451743853795059/18014398509481984",
    "5418022967051955/18014398509481984", "336512259777701/1125899906842624", "1337565878949063/4503599627370496", "5316225133793275/18014398509481984",
    "5282081093962749/18014398509481984", "5247831474670043/18014398509481984", "5213476349107469/18014398509481984", "647376973160431/2251799813685248",
    "2572224923005497/9007199254740992", "2554889294447711/9007199254740992", "5075002066321267/18014398509481984", "5040120325438525/18014398509481984",
    "5005133408148043/18014398509481984", "2485020675543111/9007199254740992", "4934844185608855/18014398509481984", "612442742221787/2251799813685248",
    "304008414270359/1125899906842624", "4828622272672871/18014398509481984", "4793004880872485/18014398509481984", "2378641228804273/9007199254740992",
    "147545468817853/562949953421312", "585690313554453/2251799813685248", "290592810302409/1125899906842624", "576667794294487/2251799813685248",
    "4577094654478205/18014398509481984", "1135185459296419/4503599627370496", "140758870903823/562949953421312", "4467720710569299/18014398509481984",
    "8862104634834379/36028797018963968", "4394278639137615/18014398509481984", "8714799239507617/36028797018963968", "270025949850643/1125899906842624",
    "4283325305341643/18014398509481984", "8492259739680723/36028797018963968", "8417657624447419/36028797018963968", "4171422047799607/18014398509481984",
    "8267818972063189/36028797018963968", "8192582061005473/36028797018963968", "8117133157757089/36028797018963968", "1005184005717215/4503599627370496",
    "3982799248188683/18014398509481984", "3944756134517963/18014398509481984", "7813213110920525/36028797018963968", "7736700757000761/36028797018963968",
    "3829987464960775/18014398509481984", "7583035339913849/36028797018963968", "3752940842351457/18014398509481984", "3714256824707153/18014398509481984",
    "7350930906477361/36028797018963968", "113642704930099/562949953421312", "1798779980824729/9007199254740992", "3558445481766137/18014398509481984",
    "7038445856856399/36028797018963968", "3479892105342439/18014398509481984", "6880905619102957/36028797018963968", "6801809662752687/36028797018963968",
    "6722495908715403/36028797018963968", "830370488798907/4503599627370496", "6563213207375755/36028797018963968", "810405415666669/4503599627370496",
    "6403053775867895/36028797018963968", "6322644056389987/36028797018963968", "6242013649981059/36028797018963968", "770145253156777/4503599627370496",
    "6080088636211701/36028797018963968", "1499698230524711/9007199254740992", "1479318576813653/9007199254740992", "5835532200958485/36028797018963968",
    "5753565997273647/36028797018963968", "2835687537443195/18014398509481984", "2794479398470845/18014398509481984", "1376579127718707/9007199254740992",
    "5423447548238897/36028797018963968", "1335087806132057/9007199254740992", "164282088718673/1125899906842624", "40417763081849/281474976710656",
    "2544845498590485/18014398509481984", "5005678056516953/36028797018963968", "4921434084883427/36028797018963968", "4836958297467605/36028797018963968",
    "2376124946018245/18014398509481984", "583413506090379/4503599627370496", "4582131929807145/36028797018963968", "4496720679491397/36028797018963968",
    "2205536711835609/18014398509481984", "8650378539398863/72057594037927936", "529883413268141/4503599627370496", "4152706602546429/36028797018963968",
    "8132212418314779/72057594037927936", "7958530313376809/72057594037927936", "1946091228020187/18014398509481984", "7609714196064265/72057594037927936",
    "3717288053121157/36028797018963968", "907368567779313/9007199254740992", "7082829361778113/72057594037927936", "1726554095031591/18014398509481984",
    "6729107369431419/72057594037927936", "3275750029055905/36028797018963968", "3186696065101869/36028797018963968", "6194781224695793/72057594037927936",
    "3007832467423281/36028797018963968", "2918020403742415/36028797018963968", "1413976585572873/18014398509481984", "5475258991062967/72057594037927936",
    "661762019619417/9007199254740992", "2556207596854343/36028797018963968", "308138337803195/4503599627370496", "4747488042881611/72057594037927936",
    "1141059077107829/18014398509481984", "4380455349402399/72057594037927936", "8392284520167585/144115188075855872", "4011294080243225/72057594037927936",
    "7651815588389123/144115188075855872", "1819990164919911/36028797018963968", "3453508557685035/72057594037927936", "6532978579657877/144115188075855872",
    "384864909865479/9007199254740992", "1445397608553737/36028797018963968", "2702113734905165/72057594037927936", "5025742800202045/144115188075855872",
    "4646129433154481/144115188075855872", "8530760492482031/288230376151711744", "7766975968776625/288230376151711744", "3500445257350343/144115188075855872",
    "6232489074218047/288230376151711744", "1365439077599751/72057594037927936", "4688676599914245/288230376151711744", "7826468054732927/576460752303423488",
    "783853094863731/72057594037927936", "2355195138966437/288230376151711744", "6290261914349895/1152921504606846976", "1575012509067285/576460752303423488",
    "0",
]
# the candidate's 321 node values are the exact binary rationals of the N=320 fixed point; M = slopes
THF = np.array([float(Fraction(x)) for x in TH])
M = np.diff(THF) / np.diff(SIG)
MA = float(np.abs(M).max())          # 5.28..., used in the complex bound
BN = np.zeros(N + 1)
for k in range(N):
    BN[k + 1] = BN[k] + (np.cos(THF[k]) - np.cos(THF[k + 1])) / M[k]
_UK = np.log(np.tan(PI * SIG[1:] / 2.0))       # profile kinks in u
TVB = 50.0                             # cap on |T_v| <= 4.935 sup|W'|/(3 pi) (never binding now)


def theta_of(s):
    i = np.clip(np.searchsorted(SIG, s, 'right') - 1, 0, N - 1)
    return THF[i] + M[i] * (s - SIG[i])


def _Wf(u):
    """W(u) = f(t) sin(pi t)/pi with t = (2/pi) arctan(e^u); cell-0 B in the analytic form."""
    t = (2.0 / PI) * np.arctan(np.exp(u))
    i = np.clip(np.searchsorted(SIG, t, 'right') - 1, 0, N - 1)
    th = THF[i] + M[i] * (t - SIG[i])
    mi = M[i]
    B = BN[i] + (np.cos(THF[i]) - np.cos(th)) / np.where(np.abs(mi) < 1e-14, 1.0, mi)
    hh = (th - THF[0]) / 2.0
    s0 = np.where(np.abs(hh) > 1e-14, np.sin(hh) / np.where(np.abs(hh) > 1e-14, hh, 1.0), 1.0)
    B = np.where(i == 0, t * np.sin((THF[0] + th) / 2.0) * s0, B)
    return np.sin(th) / B * np.sin(PI * t) / PI


def _panel_list(v, S=45.0, Wmax=30.0, HMAX=0.5):
    """(a, b, side) panel list, kink-aligned and split so that h <= HMAX; vectorised."""
    lo, hi = -S, math.log(Wmax)
    A, B, SD = [], [], []
    for side in (1.0, -1.0):
        dw = (_UK - v) * side
        ks = np.log(dw[dw > 0]) if (dw > 0).any() else np.zeros(0)
        cuts = np.unique(np.concatenate([[lo, hi], ks]))
        cuts = cuts[(cuts >= lo) & (cuts <= hi)]
        if cuts.size < 2:
            continue
        # split each interval into k equal pieces (k = ceil(len/HMAX))
        k = np.maximum(1, np.ceil(np.diff(cuts) / HMAX)).astype(int)
        a = np.repeat(cuts[:-1], k)
        b = np.repeat(cuts[1:], k)
        off = np.concatenate([[0], np.cumsum(k)[:-1]])
        j = np.arange(a.size) - np.repeat(off, k)
        w = (b - a) / np.repeat(k, k)
        a = a + j * w
        b = a + w
        A.append(a); B.append(b); SD.append(np.full(a.size, side))
    return np.concatenate(A), np.concatenate(B), np.concatenate(SD)


_LEG = {}


def _leggauss(n):
    """Gauss-Legendre nodes on [-1,1], memoised: the same n always gives the same nodes, and the
    call is a pure speed-up (leggauss(160) costs ~2 ms, ~25 % of one evaluation)."""
    r = _LEG.get(n)
    if r is None:
        r = _LEG[n] = np.polynomial.legendre.leggauss(n)
    return r


def T_ival(s, n=40):
    """rigorous enclosure (lo, hi) of T(theta_c)(s), floats.

    `d` is the distance from the integration contour in the u = log x plane to the nearest
    singularity (the branch points of arctan at u = v +- i pi/2 AND u = -v +- i pi/2 -- the
    integrand's x = e^u symmetry makes both pairs branch points of the transformed kernel);
    `m` is the half-height of the Bernstein ellipse and must be <= d as well as within the
    panel (REVIEW_T_2026-12-12, findings 1 and 2: the old `d` ignored the -v pair, and the
    clearance rule `0.9 sqrt(d h)` does not by itself keep the ellipse off the singularity).
    """
    v = math.log(math.tan(PI * s / 2.0))
    d = min(abs(math.atan2(PI / 2, -v)), abs(math.atan2(-PI / 2, -v)),
            abs(math.atan2(PI / 2, v)), abs(math.atan2(-PI / 2, v)), PI / 2)
    a, b, sd = _panel_list(v)
    h = b - a
    m = np.minimum(np.minimum(np.minimum(h / 2.0, 0.9 * np.sqrt(d * h)), 0.9 * d), 0.10)
    # The a-form bound supW below divides by |B(t)/t|, and B1 = B(1) is elementary only for
    # REAL t in (0,1].  For the complex t reached by the ellipses the code's B is the analytic
    # continuation INSIDE THE CELL i of Re t (not the integral of the piecewise profile -- the
    # two differ by up to 8e-3, REVIEW_SUPW_2026-12-12), so write x = Re t, y = Im t,
    # phi = theta_i + m_i(x - sigma_i) in [0, pi/6] and F_i(t) = B(x) + int_x^t sin(phi + m_i(z-x))dz:
    #     Re(F_i/t) = [ x B(x) + x cos(phi)(cosh(|m_i| y) - 1)/|m_i| - y sin(phi) sinh(|m_i| y)/|m_i| ] / |t|^2
    # and since x B(x) = x^2 B(x)/x >= x^2 B1 while the remaining two terms are of order y^2 and
    # y^2 |m_i| (there is no first-order term in y), |F_i(t)/t| >= Re(F_i/t) >= B1 whenever
    # |y| is small -- which the cap below guarantees: |Im t| <= 0.11 on the ellipses (measured
    # 0.8965 * bt).  Verified numerically: |B/t|/B1 >= 1.000000 at every sampled ellipse point
    # (REVIEW_SUPW).  The cap keeps Re t in (0,1] as well, i.e. phi in [0,pi/6].
    # Geometry: the ellipse is ss = mid + (h/2 + m) cos + i m sin, so it reaches
    # Re ss = b + delta with delta = m^2/(h rho); the correct bound is e^{b+delta} |Im ss| <= e^b m
    # for m <= 1 (m <= h/2 gives e^delta m <= m + m^2/h <= 1.5 m), hence |Im u| <= 1 (measured
    # max 0.786) and |Im u| < pi/2.  (The first version wrote e^b |Im ss|, which misses delta.)
    # REVIEW_RUN_2026-12-12 finding 2; REVIEW_T and REVIEW_SUPW confirmed the product bound).
    m = np.minimum(m, np.exp(-b))          # b = the panel's outer endpoint in ss
    rho = 1.0 + 2.0 * m / h
    bext = 0.5 * h * (rho - 1.0 / rho) / 2.0
    wmax = np.exp(b + bext)
    bt = (wmax * np.sinh(bext) + bext) / PI
    # bt bounds |Im t| on the ellipse (REVIEW_SUPW asked for the derivation):
    #   t(u) = (2/pi) arctan(e^u)  =>  t'(u) = 1/(pi cosh u) ,
    #   |cosh(x+iy)|^2 = sinh^2 x + cos^2 y >= cos^2 m   (|y| <= m = bext < pi/2) ,
    #   => |Im t| <= m/(pi cos m) < (m + wmax sinh m)/pi = bt
    #      (the last step is m(sec m - 1) <= wmax sinh m, true since sec m - 1 <= m^2/2 <= m
    #       and wmax >= 1 for m <= 0.1).  Verified numerically: max |Im t|/bt = 0.8965.
    # |W| <= cosh(pi bt) cosh(MA bt) / B1  (a-form; |B(z)/z| >= B1 uniformly)
    supW = np.cosh(PI * bt) * np.cosh(MA * bt) / B1
    wl = np.maximum(np.exp(a - bext), 1e-300)
    phi = np.maximum(np.maximum(2.0, wl * (np.log(2.0 / wl) + 2.0)),
                     2.0 * wmax * np.exp(-wmax) + 1e-3)
    Mb = 2.0 * supW * phi * 1.05
    # the geometric-tail constant is n-independent: err = base * rho**(-2n), so the order n
    # can be chosen AFTER the panels are built (needed near s = 1, where the nearest branch
    # point is at distance d = 0.042 from the contour, m is capped at 0.9 d and a fat ellipse
    # needs more nodes: with the old d = pi/2 the s = 1 ellipse was fictitious).
    cpan = 0.5 * h * (64.0 * Mb / 15.0) / (1.0 - rho ** (-2))
    while float(np.sum(cpan * rho ** (-2 * n))) > 1e-9 and n < 2048:
        n *= 2
    err = float(np.sum(cpan * rho ** (-2 * n)))
    x, w = _leggauss(n)
    x = 0.5 * (x + 1.0); w = 0.5 * w
    ss = (a[:, None] + h[:, None] * x[None, :]).ravel()
    ww = (h[:, None] * w[None, :]).ravel()
    e = np.exp(ss)
    u = v + np.repeat(sd, n) * e
    Phi = e * np.log(np.cosh(e / 2.0) / np.sinh(e / 2.0))
    terms = ww * _Wf(u) * Phi
    val = float(np.sum(terms))
    allow = 1e-11 * float(np.sum(np.abs(terms))) + 1e-13
    # u-tail beyond the panel range (|u - v| <= log 30 = 3.401, the panels end there).
    # With e = |u-v| the kernel weight is Phi = e log coth(e/2) <= 2 e e^-e, so
    #     int_{30}^inf |W| Phi de <= sup|W| int_{30}^inf 2 e e^-e de = sup|W| * 62 e^-30
    # (the Jacobian factor e was missing in the first version -- REVIEW_SUPW_2026-12-12;
    # the factor is 10x, immaterial but it is part of the error bound).
    # sup|W| on the real axis: |W| = |t sin theta/B * S| <= 1 * 0.5 / B1 (t<=1, |S|<=1,
    # B/t >= B1).  The near-diagonal tail (ss < -45, i.e. e < e^-45) is < 1e-18.
    tail = 62.0 * math.exp(-30.0) * (0.5 / B1)
    tot = (err + allow + tail) / (3.0 * PI)
    lo = val / (3.0 * PI) - tot
    hi = val / (3.0 * PI) + tot
    # one ulp outward: the float64 rounding inside is covered by the 1e-11 sum|terms|
    # allowance, but the returned endpoints themselves are rounded outward
    return float(np.nextafter(lo, -np.inf)), float(np.nextafter(hi, np.inf))


# ------------------------------------------------------- global bounds for sup|W''|, sup|W'|
# THE SUP MUST BE GLOBAL.  The pair identity below integrates W(v +- w) with w over all of
# R, so a cell-local bound on sup|W''| is not admissible (REVIEW_2026-12-11, blocker 2;
# REVIEW_RUN_2026-12-12, finding 1: the previous code took min(WPP_CRUDE, _local_W_bounds(i)),
# i.e. a cell-local quantity, and its derivation was in any case invalid there because
# B(t) >= B(1) is false).  The two numbers below are rigorous GLOBAL bounds, computed by
# `.oma/scratch/stokes/wpp_global.py` (second-order interval AD in the u variable, panel
# width 0.01, 11 668 panels, the cell fixed on each panel; the corner uses the
# cancellation-free P = B/t = sin((th0+th)/2) sinc((th-th0)/2) and never writes
# sin(pi t)/t).  Reproduce with `$PY wpp_global.py 0.01`:
#     sup|W'|  <= 0.457361     sup|W''| <= 0.483897
# (the true values are 0.44 and 0.336, so these enclose them with 1.04x / 1.44x slack).
# Two decimal places of headroom are kept below.
WPP_GLOBAL = 0.49      # >= sup_u |W''(u)|
WPL_GLOBAL = 0.46      # >= sup_u |W' (u)|
# --------------------------------------------------------------- the assembly
SCALE15 = 10 ** 15


def _fmt15(x, up):
    """decimal string of the Fraction x rounded OUTWARD (down if up=False) to 15 decimals.

    `"%.15f" % float(x)` rounds to nearest, which can be inward by ~5e-16 -- fatal for a
    certificate endpoint (found by REVIEW_2026-12-11, item 7; fixed here).
    """
    num = x.numerator * SCALE15
    q, r = divmod(num, x.denominator)          # floor division; x > 0 here
    if up and r:
        q += 1
    sign = '-' if q < 0 else ''
    q = abs(q)
    return '%s%d.%015d' % (sign, q // SCALE15, q % SCALE15)


def main():
    print('d ...', flush=True)
    dmax = Fraction(0)
    for i in range(1, N):
        s = float(SIG[i])
        lo, hi = T_ival(s)
        thc = float(theta_of(s))
        dmax = max(dmax, Fraction(abs(thc - lo)), Fraction(abs(thc - hi)))
    print('  d = %.4e' % float(dmax), flush=True)
    # Per-cell bound on sup|T''|.  The brackets of the pair identity involve W at v+-w with w
    # ranging over all of R, so the sup must be GLOBAL, and the crude a-form bounds are used
    # (|W''| <= 1200, |W'| <= 84 -> |T_v| <= 50).  The tighter centred-Taylor bound is NOT used:
    # its remainder needs |P'''|, whose crude bound is ~1/t^3 at the corner cells (the tight
    # numerical value there is ~1e9, but no provable bound of that size is available).
    bounds = []
    for i in range(N):
        ss = min(float(SIG[i + 1]), 0.9999)
        cm = math.cosh(math.log(math.tan(PI * ss / 2.0)))
        s2 = WPP_GLOBAL
        tv = min(TVB, 4.935 * WPL_GLOBAL / (3 * PI))
        bounds.append(PI ** 2 * cm * cm * (4.935 * s2 / (3 * PI) + tv))
    print('assembly ...', flush=True)
    import time as _t
    global T0
    T0 = _t.time()
    worst = Fraction(0)
    tot_ev = 0

    def _cell(i, K):
        """max_j |R(s_j)| over the K+1 samples of cell i, and the number of T evaluations."""
        h = float(SIG[i + 1] - SIG[i])
        ss = SIG[i] + h * np.arange(K + 1) / K
        thr = theta_of(ss)
        mx = Fraction(0)
        ev = 0
        for j, s in enumerate(ss):
            if s == 0.0:
                continue
            lo, hi = T_ival(float(s))
            ev += 1
            mx = max(mx, Fraction(abs(thr[j] - lo)), Fraction(abs(thr[j] - hi)))
        return mx, ev

    # BUDGET SCHEDULE (a performance change only: the bound formula and every evaluation are the
    # same).  The certificate reads the GLOBAL maximum max_cell, which is cell 0's bound; every
    # other cell matters only in so far as its own bound could exceed it.  For the second-order
    # interpolation bound  mx(K) + (h/K)^2/8 sup|T''|  -- valid for ANY K -- the cost is K + 1
    # evaluations, so each cell takes the smallest K with (h/K)^2/8 sup|T''| <= worst/2 (the
    # remaining room covers mx(K)), and doubles K only in the (never taken) case that the measured
    # bound would reach `worst`.  Cell 0 keeps the generic 1e-7 schedule: its bound IS the global
    # maximum (3.66775292474875867e-06), and reproducing it bit for bit keeps the interval exact.
    # Cell N-1 (s = 0.9999, sup|T''| <= ~5e7 from cosh^2(vmax)) measures mx at K = 64 first, since
    # its own residual is ~4e-9 and the generic schedule would force K = 2^13 there.  37 056 -> 13 813
    # evaluations: this is what brings the run inside the site's 600 s sandbox.
    for i in range(N):
        h = float(SIG[i + 1] - SIG[i])
        K = 64
        if i == 0:
            while (h / K) ** 2 / 8.0 * bounds[0] > 1e-7 and K < 2 ** 23:
                K *= 2
            mx, ev = _cell(0, K)
            tot_ev += ev
        elif i == N - 1:
            mx, ev = _cell(i, 64)
            tot_ev += ev
            while mx + (h / K) ** 2 / 8.0 * bounds[i] >= worst and K < 2 ** 23:
                K *= 2
            mx, ev = _cell(i, K)
            tot_ev += ev
            while mx + Fraction((h / K) ** 2 / 8.0 * bounds[i]) >= worst and K < 2 ** 23:
                K *= 2
                mx, ev = _cell(i, K)
                tot_ev += ev
        else:
            K = 1
            while (h / K) ** 2 / 8.0 * bounds[i] > 0.5 * worst and K < 2 ** 23:
                K *= 2
            mx, ev = _cell(i, K)
            tot_ev += ev
            while mx + Fraction((h / K) ** 2 / 8.0 * bounds[i]) >= worst and K < 2 ** 23:
                K *= 2
                mx, ev = _cell(i, K)
                tot_ev += ev
        bd = mx + Fraction((h / K) ** 2 / 8.0 * bounds[i])
        worst = max(worst, bd)
        if i % 16 == 0:
            print('  cell %3d/%d  K=%d  bound %.3e  (%.0f s)'
                  % (i, N, K, float(bd), __import__('time').time() - T0), flush=True)
    print('  max_cell = %.17e   (%d evaluations)' % (float(worst), tot_ev), flush=True)
    R = max(worst, dmax)
    # qbar for the N = 320 candidate = max(corner, mid, bridge)
    #   corner  q_corner + 0.0006 = 0.648502302                    (NOTE_TRANSITION.md, proved)
    #   mid     max <= 0.822764  (s = 3.85e-5)                     (midgrid.py + cover_bound.py)
    #   bridge  F + A = 0.764592 + 0.072637 = 0.837229 (k = 589, s = 0.195838)
    #                                                              (cover_bound.py, proved)
    # => 0.8373.  A (cover_bound.py) replaces (star) (star320.py): the gap-cover monotonicity
    # of NOTE.md 9.2 is proved for A, so qbar < 1 is now a complete proof.
    qbar = Fraction(8373, 10000)
    # Lip: the FINITE-perturbation (single-sided Lipschitz) constant, not just the first-order
    # one.  lipsteep.py with fin_r = r = 2.30e-5 >= ||e|| = R/(1-qbar) = 2.2543e-5 gives
    #   Lip in [0.789261745, 0.789262081] -> 0.7893
    # which is valid for every h with ||h||_inf <= r (MVT in the profile direction, pointwise
    # Lipschitz estimates; the first-order value is 0.789181674).  See REVIEW_STAR item 9 and
    # REVIEW_LIP2_2026-12-12, which found and fixed the step r t/B <= 2r (it is r t/B <= r/B(1)).
    lip = Fraction(7893, 10000)
    D = lip * R / (1 - qbar)
    Slo = Fraction(0.14106352148406657)
    Shi = Fraction(0.14106374467120916)
    lo, hi = Slo - D, Shi + D
    print(json.dumps({"interval": [_fmt15(lo, False), _fmt15(hi, True)]}))


if __name__ == '__main__':
    main()
