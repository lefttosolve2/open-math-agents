"""Verify a lower bound using projected residuals of a right-edge potential.

The tensor-train anchor and the generated-tail evaluator through the raw drift
adapt PR #221702 by stalkermustang and the width-27 anchor from #217812.
The projected drift iteration and integer verification are from PR #229014
by minimumnz. This version verifies depth 18 and stores only the boundary
values of completed suffixes, while averaging over all hidden tail states.
"""

import base64
import json
from fractions import Fraction
import os
import sys
import time
import zlib

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


P = Fraction(10740632, 16777216)
DEPTH = 18
WAITING_ERROR = 2.0 ** -21
DRIFT_SCALE = 1 << 29
DRIFT_ERROR_TICKS = DRIFT_SCALE // (1 << 20)
PREFIX_BITS = 22
MAX_CORRECTION_STEPS = 56


def load_cores():
    """Load the dyadic candidate from PR 217812, with nearest bits first."""
    coefficients = np.frombuffer(zlib.decompress(base64.b85decode(COEFFICIENTS)), dtype="<f4")
    cores = []
    start = 0
    for left, right in zip(RANKS, RANKS[1:]):
        stop = start + 2 * left * right
        core = coefficients[start:stop].reshape(left, 2, right).astype(np.float64)
        cores.append(core.transpose(2, 1, 0))
        start = stop
    assert start == len(coefficients) and np.isfinite(coefficients).all()
    return cores[::-1]


def check_factor_norms(cores):
    """Check the hypotheses of the roundoff bound with exact dyadic arithmetic."""
    assert len(cores) == 27
    assert all(max(core.shape) <= 24 for core in cores)
    factors = [Fraction(float(entry)) for entry in cores[0].flat]
    assert sum(x * x for x in factors) <= 12000**2

    for core in cores[1:]:
        # Tentatively combine both slices. This bounds the norm of either slice.
        matrix = core.transpose(2, 1, 0).reshape(-1, core.shape[0])
        columns = [[float(x).as_integer_ratio() for x in col] for col in matrix.T]
        denominator = max(d for col in columns for _, d in col)
        integers = [[n * (denominator // d) for n, d in col] for col in columns]
        limit = 1001 * denominator**2
        for col in integers:
            gram_row_sum = sum(abs(sum(a * b for a, b in zip(col, other))) for other in integers)
            assert 1000 * gram_row_sum <= limit


def mix(low, high, probability):
    return low * (1.0 - probability) + high * probability


class GeneratedTail:
    def __init__(self, p, depth):
        self.p = float(p)
        self.q = float(1 - (1 - p) ** 2)
        self.depth = depth
        self.size = 1 << depth
        self.boundary = (self.size // 2 - 1, self.size - 1)

    def average(self, if_failure, if_success):
        columns = if_failure.shape[1]
        table = np.stack((if_failure, if_success))
        for bit in range(self.depth - 1, -1, -1):
            table = table.reshape(-1, 2, 2, 1 << bit, columns)
            lo = table[:, 0]
            hi = table[:, 1]
            updated = np.empty_like(table)
            updated[:, 0, 0] = lo[:, 0]
            updated[:, 0, 1] = mix(lo[:, 1], hi[:, 1], self.p)
            updated[:, 1, 0] = mix(lo[:, 0], hi[:, 0], self.p)
            updated[:, 1, 1] = mix(lo[:, 1], hi[:, 1], self.q)
            table = updated
        pair = table.reshape(self.size, 2, columns)
        return mix(pair[:, 0], pair[:, 1], self.q)

    def suffixes(self, cores):
        continuation = np.ones((self.size, 1))
        boundaries = [continuation[list(self.boundary)]]
        for core in reversed(cores):
            continuation = self.average(continuation @ core[:, 0].T, continuation @ core[:, 1].T)
            boundaries.append(continuation[list(self.boundary)])
        return boundaries, continuation

    def wait_for_success(self, reward):
        # Iteration proposes a value. The residual check certifies a supersolution.
        value = np.zeros_like(reward)
        for _ in range(200):
            value = self.average(value - 1, reward)
        residual = float(np.max(self.average(value - 1, reward) - value))
        value += 2 * (max(residual, 0) + WAITING_ERROR) / self.p ** (self.depth + 1)
        assert np.max(np.abs(value)) <= 15000
        assert np.max(self.average(value - 1, reward) - value) <= -WAITING_ERROR
        return value


def products(cores, known, initial, terminal):
    """Expectations indexed by the remaining explicit bits, nearest first."""
    for core, bit in zip(cores, known):
        initial = initial @ core[:, bit]
    cores = cores[len(known):]
    cut = len(cores) // 2
    low = initial[None]
    for core in cores[:cut]:
        low = np.concatenate((low @ core[:, 0], low @ core[:, 1]))
    high = terminal[None]
    for core in reversed(cores[cut:]):
        high = np.stack((high @ core[:, 0].T, high @ core[:, 1].T), axis=1)
        high = high.reshape(-1, core.shape[0])
    return low, high


def write_values(destination, low, high, offset=0):
    rows = max(1, (1 << 19) // len(low))
    for first in range(0, len(high), rows):
        block = high[first:first + rows] @ low.T
        if offset:
            block += offset
        destination[first * len(low):(first + rows) * len(low)] = block.ravel()


def eliminate_explicit(table, probability, double_probability, low_bits, width):
    """Integrate one output at a time and introduce its second parent bit."""
    for bit in range(width, low_bits - 1, -1):
        entries = table.reshape(-1, 2, 1 << (bit - low_bits))
        lo = entries[:, 0]
        hi = entries[:, 1]
        keep = mix(lo[1::2], hi[1::2], probability)
        hi[::2] = mix(lo[::2], hi[::2], probability)
        hi[1::2] = mix(lo[1::2], hi[1::2], double_probability)
        lo[1::2] = keep
    return table.ravel()


def explicit_weight(pattern, inputs, length, probabilities):
    weight = Fraction(1)
    prev = 0
    for bit in range(length):
        curr = 1 if bit == 0 else (inputs >> (bit - 1)) & 1
        prob = probabilities[curr + prev]
        weight *= prob if (pattern >> bit) & 1 else 1 - prob
        prev = curr
    return float(weight), prev


def profile_residual_bounds(cores, p, depth, split_bits=6):
    start = time.monotonic()
    width = len(cores)
    split_bits = min(split_bits, width)
    tail = GeneratedTail(p, depth)
    suffixes, reward = tail.suffixes(cores)
    wait = tail.wait_for_success(reward).ravel()
    del reward
    probabilities = (Fraction(0), p, 1 - (1 - p) ** 2)
    drift = np.zeros(1 << width)
    unit = np.ones(1)
    pattern_count = 1 << split_bits
    for pattern in range(pattern_count):
        # Fix the first output bits so only one block of the conditional table is live.
        table = np.empty((2, 1 << (width + 1 - split_bits)))
        if pattern:
            edge = (pattern & -pattern).bit_length() - 1
            known = [(pattern >> bit) & 1 for bit in range(edge + 1, split_bits)]
            for bit, boundary in enumerate(tail.boundary):
                factors = products(cores[:width - edge], known, unit, suffixes[edge][bit])
                write_values(table[bit], *factors, offset=0.5 - edge)
        else:
            for edge in range(split_bits, width + 1):
                mask = 1 << (edge - split_bits)
                for bit, boundary in enumerate(tail.boundary):
                    factors = products(cores[:width - edge], [], unit, suffixes[edge][bit])
                    write_values(table[bit, mask::2 * mask], *factors, offset=0.5 - edge)
            table[:, 0] = 0.5 - (width + 1) + wait[list(tail.boundary)]
        values = eliminate_explicit(table, tail.p, tail.q, split_bits, width)
        for inputs in range(1 << (split_bits - 1)):
            weight, boundary = explicit_weight(pattern, inputs, split_bits, probabilities)
            if weight > 0:
                drift[inputs::pattern_count // 2] += weight * values[boundary::2]
        if pattern == 0:
            suffixes = suffixes[:split_bits]
        del values, table
        print(f"{pattern + 1}/{pattern_count} patterns after {time.monotonic() - start:.1f}s", file=sys.stderr, flush=True)
    low, high = products(cores, [], unit, unit)
    stride = max(1, (1 << 19) // len(low))
    segment = 1 << PREFIX_BITS
    assert (stride * len(low)) <= segment
    assert segment % (stride * len(low)) == 0
    upper = np.full(segment, np.iinfo(np.int64).min, dtype=np.int64)
    for first in range(0, len(high), stride):
        anchor = (high[first:first + stride] @ low.T).ravel()
        begin = first * len(low)
        residual = drift[begin:begin + len(anchor)] - anchor
        assert np.isfinite(residual).all() and np.abs(residual).max() < 1
        ticks = np.ceil(residual * DRIFT_SCALE).astype(np.int64) + DRIFT_ERROR_TICKS
        offset = begin % segment
        block = upper[offset:offset + len(ticks)]
        np.maximum(block, ticks, out=block)
    return upper


class PrefixProjection:
    """Integer upper bounds for expectations of functions of the next prefix."""

    def __init__(self, p, width):
        self.width = width
        self.size = 1 << width
        self.denominator = p.denominator**2
        self.weights = np.array([0, int(p * self.denominator),
                                 int(p * (2-p) * self.denominator)], dtype=np.int64)
        self.old = 2 * np.arange(self.size, dtype=np.int64) + 1

    def mix_up(self, low, high, numerator):
        # Split the numerator at the halfway point of the dyadic denominator.
        # Preserve the signed remainder so the division still rounds upward.
        limb = 1 << ((self.denominator.bit_length() - 1) // 2)
        delta = high - low
        base, remainder = np.divmod(delta * (numerator // limb), limb)
        tail = remainder * limb + delta * (numerator % limb)
        return low + base + (tail + self.denominator - 1) // self.denominator

    def conditional_means(self, values):
        # The two rows carry the last selected old bit. Subsequent axes carry
        # the remaining output bits and earlier selected old bits.
        table = np.broadcast_to(values, (2, self.size)).copy()
        p, q = self.weights[1:]
        for bit in range(self.width):
            remaining = self.size >> (bit+1)
            pairs = table.reshape(2, remaining, 2, 1 << bit)
            lower, upper = pairs[:, :, 0], pairs[:, :, 1]
            next_table = np.empty((2, remaining, 2, 1 << bit), dtype=np.int64)
            next_table[0, :, 0] = lower[0]
            next_table[0, :, 1] = self.mix_up(lower[1], upper[1], p)
            next_table[1, :, 0] = self.mix_up(lower[0], upper[0], p)
            next_table[1, :, 1] = self.mix_up(lower[1], upper[1], q)
            table = next_table.reshape(2, self.size)
        return table.ravel()

    def step(self, values):
        spread = int(values.max()) - int(values.min())
        limb = 1 << ((self.denominator.bit_length() - 1) // 2)
        assert (spread + 1) * limb + 2 * self.denominator < (1 << 62)
        # Maximize over all old parent bits beyond the known prefix for
        # each possible new position of the right edge.
        by_unknown = [self.conditional_means(values)]
        for _ in range(self.width+1):
            by_unknown.append(by_unknown[-1].reshape(2, -1).max(axis=0))

        result = np.full(self.size, by_unknown[-1][0], dtype=np.int64)
        for jump in range(self.width, -1, -1):
            local = by_unknown[jump][self.old >> jump]
            if jump == 0:
                success = self.weights[1]
            else:
                parents = ((self.old >> jump) & 1) + ((self.old >> (jump-1)) & 1)
                success = self.weights[parents]
            result = self.mix_up(result, local, success)
        return result


# Floating-point coefficients are read as exact binary32 dyadic rationals.
RANKS = [1, 2, 4, 8, 16, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 16, 8, 4, 2, 1]
COEFFICIENTS = (
    'c-rjvX*8E#^goQtEEzLJQDzb0?LA%BIid;Cpj2q0q)7uIg^(e0rVx?L$vnKhuj@JoMH)1hQYxWT(nz7{{(K+&|LgbQe(-y6Ke*Su'
    'e&@+PXRp0qXRmYCIeWjhh)9I3$p3%*&-{N~|F8Q0UETkk{(r~!|0_2CJ9ht1?Dc;z{tw3g!T5h0#)fnPZr(fv^Cl``%5V9$Zb=V}'
    'Z5*JR@oD_`{8spt{*3VBD&+HA8RulrgcBDtnSf(5_<y|r8b_1=BVR8+$NZ1%j9171D>`X?k*w{qf&Ws}kbLGZc%zSoB?I+XRdPOh'
    '6=n#Jh}<Cu;veFhWHFZSJPK<Td109ai$LzO0U(TAhqynzXuaqgWV6^((tNEe6WG;5+KN?>pDG=}o%AK(+AjkT`O5}=^GpNt6K^r2'
    '$1k94>3i7diyk(zeZhEq4#tz$MWCH(GmO^#3y+j6gU4tQa588C<6Kh?Z9b?$EzK*;%pDp~_^cXf*~S3b<q}Mw+$-|rNjdmE?Il?@'
    'X$=SB<?v2h7TmE~8R?}0yzk)#JbmIT^oU*z<5(X+Az*_G)j4=o;%m5b<rokd`Umv9<Y2c*7g}8?!Mvp-@%foa;FI}WIC80#*}0LA'
    'uSED_>#+g4d5jGkod{S-4Wl<;HmOre;>p)_@crRtpz)^!Xw0|)Ra%>w^A*xC*d+>=wv_|fa1M-JP>r?KpOO!}N`Sav0=Yy=;EE4P'
    'aAp7rmvt1OI5!oX(=EW}x2$3ERY|NOxC1<27ci<X!jYrY3aIhO0(NT9_;cJ|;43o^@7wkTDWQvClS&%ya~VM8*8{LjYZ2K^$>9Cz'
    'A#hO50Au%A_*)N&ug6TI?$y7*9kCc>NV8y|Wg4|Nf{VG%8jSm{G#vK%5))LinSdK?aQY5?n9^|#1gif-4s2VT++)PJ&q;)3Ro9t3'
    '^^36k#cZhPPvAvydhpVs1{`Z=fhFRlpvEgc(se%u<=NKI*W4V_|6<9^^-J-LrU#7O{W|8=>N2<(zCpVJZvnwKKf+y+gU==zBWgtf'
    'nz(x(dx|W;`G)|!uloR9T9kmUyr#g%YISIrlSytYii8fAPJ?u}VkUnT7Y5JEhG#nv-S2)HxO_5$`)>UOMFSh){LdJ?SQLr3uX+Uw'
    '9VVEu6R**{z9zh;Kpb9Mz7-kSy+8${yUB4sM|gEH3u5XjoL;>a>wT(VINcH8#zHyx#EJ#yJKaYwk_dR;(geod;Q{H+?eI*c0)F6Z'
    'fQxRFpec(8IJ8d^M}5%&fh(WFBx0CMI=mcTZC;4Y%s0_l9{0#|4SV6O;%~?>Z~?sk!vg+k>t(>B3MBb}1w+ZTq~Hn*tACjZ>OADJ'
    'Vp$t99<4;prO`+#(h$FI<wE_>Gx6u5Z>W^@kohrei6$Lqz{-)O_@$#hVjq-;?dL8Ni>(tF+s%JK#L}x|V6+g2|6GNY7hA)Gq=i^o'
    'H<8r-poZI@Cj<7ML`L}e5vXZ71*RR>qep+0;qB>{OhwdOY~Ya#zvW2c34J4wXV8z_kFLO}yB%TvCLx)8<Rn(p83ykpmVk2szA!df'
    '3@011AtR{>Yh;$=BQFf$pU}-r#=cm1aJv$erRTs~GJRl!N*2AA=T4_gh~jx`L<#?ewal4sC!zN5CTzxXz@@jc@bK$H<mVqGR@}G%'
    'ZnL@qb{zWx^eyj0X1g`KN~z&<>P=*lXCRuL&;U^0Q7G2Y%Pf-1!fP{Tp_)(PNVC8VolaQ>Zsx_J<$JZjnGgE#ujmErp1d1=8B7N='
    '`(I<*ov)COO)@$!u?M?^?7<Dumhh<?3wrnFF=YyVc)N%gc#^G#w>8S3c?&C%s@n@@Ec6xPJ}G243o5aP>Uu18+L^GEmxKu{S7_a3'
    '3BdLk9OL2-V$&(KebHGmMPxHJF)T%?d5&;)Y!%-9(F)#e=HLlK9h4gBjVFw{!6UB+B)_~LBovsSzW0r&Pvksl8?_mD&(6eZSDL_^'
    '*c=@7Vj5iBbsgL+m}&crW5%3)+6T;y4Pnmg?Qrf3BOD*`5xDiK!xe9NFmBdu__vS)_gLhhbypd9s^&3v2v7mO8n>`v?Fz`uJBar$'
    'y^fA{uf%BzTjBLr5Z*77fKpUB8h5(EeAH4WoTAo{${qjRS78y;u)Z41kC+46+9Jr*5f-dooPad-YoMA=4ZK#h8QgXmLV}z5`1|^`'
    'aC>DP+-=zf7Aq^@S4)m!;nf_hAuPt<_6EU`xuVeNwkOj|okQJu3&1B=f28*M4<p`fjUTSRi5%tfk=hy?=zqct)PH=4;BQ^v7a~MQ'
    '-c(~LWRI6`eTYsgmH|B<V_+3@2tJP(0bR;8I{4r;z7=#CPgUK(yZw|<oSq*F${7GwQmORvHDSO>2{TXJ*!cGOZwwV`4YLyG;(y+)'
    ';E+Thy5O1zip0Eeuy{TBWbO^fT@?vi?<4{HsR*X{<QhQC9Yv*rB6z~&J`#ET1AWi1g3|l*;j;V!EI<ARNo?H##Xrcx1s_WxTz`??'
    'wTBItS?NL<30<uBRR>P|iURG`LQooa25do<;CIJHsJT5GN8MF{+u!^IC+04N^E2jQ+xM=hqs|+2>Fz~=k}gp6l_GPAUd+@6@bG1m'
    'O*l{B$b4F714I6ce=tlDKfkyRI677`dXK+@!?z@$iQF_wa2`X34{L$eGd=7$nh2687JOBC84EA4VT{8rFmt>Di7XC=?nOGdFlH+}'
    'Ri%Owb4w9*V-gzQ{z3F|#qpwpEJ&rSW){5hz|B$C!1BmrbR=C72bnIw>!rSsE4I2J*L`fP_F)v+%4`L%kC`BeRqcTC+lvPWt^-fz'
    'FELid0v%y-F!cTq&-}hJbof$&wT^6qhnRh^ciIXnoMz$GTWXkqy(@A1SrPaw_Za%{>=vooAP==dGx$?G1W3FIKp)30w8UKjm#+y0'
    'Uu55--Y5S^lU?_4yybETS(0$DULPrb>LM!Je}aVcWIU_>7<@R+fxF97;L<yi=-);g=vG?=e>GI2?~Z<OAfT6#jo5~x4z7TbuQBL#'
    '(uV=ggGg>qJrkg(h*uT2!XVB0;Km_Cydr!d7JeSYpDrDMhn74+5l`<UyWj<QK#T>$_q;%+>$M?&nc07FEP$U==ELc!b2w#+X4aQP'
    '0tep%aNey_w0ib7*ux~i=MxsBzlbPyyOs!J>L!r><xYmRY!z;4%7F22{-NlpCUAI77r8<v6&|Q!LDK0p0bQ2i0}tasiIfSF{4W>U'
    '#4W_$*CoM6i@mtoWgj!nO++ze{ov`r5r+F_7H+(^1UE{X;G4EJ;B9Ru9-s2Vj*c&YW9~wnYh?)5vs>XZM@!@~+Zr03Uxf8L0)<Jc'
    'YB**29H{581C1DXqGN%c@afqj$R@@Q2tQlGWyv{6smUJ3yDWfOKKW?XUOjYgWDRuh^k=k>xWVex2KfGI$+ngi`*E7MBCh=|iO-3!'
    'p+lq${Oi6JJAK*&#b(xk*_F!h*uF==-vvSyy-Gs(XA53tdK1XK_J>|m;&7MMQS3h}3hwcc06T9;!-q4R;r`wyAobN8rhkJazF`su'
    'TdM4USnnaM>0k}@SIxn{J=DpI&%BTmR~NEFm%`Bb3-HS~^4R~(KE#NRp|*gJ!19Y9{OmIWt37ao7Yn^$=DE$_&M7vYHE;=eWS)ah'
    'cTRy5k(Xh>g%bR>Q6DBL+F=FAg3l_OnHhtD_~N2X0IWWXW{%!N-@h)zZKD+URqTcLP)>OJ_MNy=IuS@!Zy?t;EeHJR?V$7bW_bFK'
    '6nuVoFPxVkjZ2-3p}6Eh=<RP0HG?nV^&+=Hbe|P04dUUN7zZS^emhQ|)`jlbOBnGrcbSW>Z$axvO+0z96201x3}w>w@upL^$h&Ho'
    'bQ{26a#R#9-E<QBKWoK9Vp&)se+Eor9MQJf$v}#@jy!&@L&;azwsx5kwkNB)A<OF$_@J}`Zg3a}seh7y&+bQz(i#OoUf)10D6S&4'
    'PyD1*@&;)mu_#jh>nVD@y)|+6hc<Cu$(XvB`%n;qHt{E``zg<m5aIui1H87gw)O6iZaZIb3%k6!h@#|I;?Cwtq~4l<W^-?o&Vh<Z'
    '#l@QTqAoFMGQ<2e`#un>BO(~>=u^bsFf&@}z#Lj~y#YVgq)Omg=|H)tKj&X+N#_N2&k$tT<q0f1b`XJndbVcTzwz8VP59EMYxvtV'
    'i7&r0z=Ko!Ko<Kb8aI?eW>XQ!?Ufs;o^Xs@A~hG8^Q_5Tv;x!VT0#GEyUt%JElms$-K6X~<B6#b75>8`MZ(7^`P5pOy)@O%hjLP)'
    'Z6>$4wyH90cxGG?@4b`-@sv3(_0}YN`>ue7@G>yTtz+DmH<R@bkAUIONT#{!A{kwkM6MS1rmfD&GAc)n$YtNI(v@Y=#LyjGYPFva'
    'Wgl)Mv{Vw%J{QaI9RC5l!stCb?Lx!I8U)KnvhhK82<I<7jISnG;t`*xU^Ckp*i{<w(;r8YQqyV7C48Bz;Wttazq83*v%|>L2O-3@'
    ')sKk<#@X~`krZaxT3g=wbZsE>A`Ryr#GopcfzMZbg6Ho};vgVq+x4%De*G~DbT1NxuaXctsiJ{BQ}oa=ktu@Ec`Ic8k!b1<mpm~0'
    'Ezc{^08L4S^M|4Wm@uC{A|s}Q#Df=G_1dxtt)CL0_F^NPYVyUWJ7VE}w@cWKA+cw~2QYPk#?#(&+v@I0!J`SX@Rsl%Drhi=y-OdV'
    'Jz~}5s|jiH`cs;`^SPAiHkAh=Zz9RTU|D+SrflZBdnwoSy*%NZxq#G;zX5FTO5m?Tcd&l9But&Z9-dd)iKJr1+IsCC!tbhcY%4$i'
    'q%T}i!DflBI6R+&M-0>H9Wx4;!rm6rnN2ehbFa}(M_bUdceUhR&*MNK8Of2(&81w#dziI5G=LkN!b@Mywf(Ac416@n!>ir(VW~?s'
    '%=a&blO=LsI`lE}xvLFN6~7_JvyY=72@w>yBbo87*o_vOJRyhn{9{T~av4A0X1-IR61gEYQjqW|lc$GvkddCLpvgK97uS2hn+7v%'
    'CELD1@%~7VcHtDR<jdnDBG<7Sib94`N$6o}JrRGq3=T@n04e+G0V>V_FQi-<{miw*kGeSE7FWr9qqj02XU=CAt$HeKb`2-e)_5~>'
    'W#7_To%Xow@O`FCdpDGF=h$v2mqL8998A9dN}6`b!Br1mz!<(WOxj|Do#1X*a646as9-J_Y21#r{;LC?q)9XMLtW7EHU`MWD!0To'
    'H1SVtv?iBlW|5-uA85D6g*eP8ncVbwGx8394qu3M@_35(5$&sqGR|7HeSDFN^@bm#2U5D&q6OhkXHrnWkw2u>C?D*)5ya@LMxeLJ'
    '=jbillaSQ;t&QCgOSrfG2xz^YMl$iK89l*U&$!xWV_ohk?9;meYNJ$qQd$Q_WS_t$GTXr6MOyIGs6pGq^9?XaX%qz2twi3bMzBz='
    '8(4SVVa_3E($DTTb75N#Qn)c_wes9vVPBp-u{|r3IwoX;tuJY$Io}e0^xKBR2P=WNLjq>bm&5WdaZ=&G{Gm!-Me<i9Y>(ByhC-!y'
    'zNC2(G_<;p3~F;hh;<vPu(gCaMaPi6`!JYxSGGw|Rcn2%)gUy}n?)`uj3dlPt~0LkC&`?X?ocRa1`VV|VD7*eatz3as^QkqU3&%m'
    'P(2TXj%<fVFGS(Vz6;3GD-5O7>DV5PO~kELUFhouCG1t7hHFw)n%l2L2;#-Q2!9(+^2u9abgsw+f{40B8nrcmEbbogbAc*U3!053'
    'TfE`?kPT?v(nTOgEg%0~HV0K@buxQfP2jUoUu^&G0=jZenzVD&vP}wHiyr^I1Li7fv+j*77qCqY1vRjZFW185BS(hLOl=_yPbM<P'
    'ZL!$hFa?kN-i5+7OmNSWPJHaSh^<@q2GZ9i0pHeI2=jHmk&3^sV25E-s8-3vo9bPWRK6+Ek$DC^CA6E~1S)U>Q49NBTs2=r`9bTL'
    'Rx@#;x`Li))Iw(d?%1cp4ZDX#f$ZfGDDIyTnsN6HeDp^VVznf6eS=gR>kWa^u2Il>$PRO}V?k8rbD+H{5@q^aKrY)G8W!0fVjJ2q'
    '+}*C{sDA@%sUv<@>CrB2CfMpPqbe@~Q;kLOVYw;bV1E&l(+}XK^@_N!BnL@Kt--vFGujr8eg-jxy*SxO60fif#GQJdP)e*iGV7lW'
    'H|J+rJ>O6-*!;RoSiI)|A*!oQ%ZM$ZO$}n1{vr+`pKt=0I;vyjX9Y_x*x-RDcfkDRi}6_hH?XbxJ1X2V42EWjw8ee9hSj4(VEK%#'
    '@Zqm)*dlQQFn{OZg(`EKRuwyO0w#X8ijKrnrmSJg&i^*eSL!C5Z|0G4(jVxUfgjXOcN@HX_W|J0{t<b%a-j5TIm}hIgu$#Yq&uuZ'
    've}_{UWg{pT7D1p?XkrB<C?(jGk@T*JS|rJdp|*MlN;A>T$%^=|Kx2dE8@DB&LQU4Eg<v0H84o+8)+w!ifp2!;bfW*in#L;d@j3$'
    'f<}ITrlwY;lIaXb*Db`4wRYj|U+FYs+YK&_bTR?Y*Q155-BuxGf0|QQf9Iq->}_2!dW!ebvx(oiZzgSTx|L=%chF}y8Ulq)87Ti0'
    '3x>Vop{DjNpgG+NNF`l|I;>gPkbaE+{#Qfq7i_^S^Rvj^yA<93N<d%r5NLzD8@AqQvdI)#)FjaN;m_z*<(I9_;uk2brZ<fg5z$K='
    'nfU5Eq@?{vX7d447~C|%46(w2kN#)+{>lUJC+h?n-XH?c#^vMfiRJju@O}_JzJy`s3^Djg7p`8j(n>sPYqL_*ZFcMl6`phPX<-$g'
    '5iUIKMU+Z$nf>oVn12%)1dljRr<)!iK7~r+pryU&!Yvc<c#$X~m2+Ua>M|_*UKI(&jBvZbE<6+-hU%9s$4*zukjFcxhJ!k<n#MLh'
    '6Xe-q?)3ByUY|`UMLp4?<bS-OYI?Fsm7N>N5JxrAv_y~b0x#)rgIAD`A)l0Y<1t0L;;_#o4(<3AN#yYAk-tbFHfg<#8_b6hal8oq'
    'H0h{!oRYIqnja)+9q4VT`xMO^IHbata+&5|d-sLEwQvzXbbTLfp6W_huNY&>u4j<*@k-L$VgjYqm!K4@i$uTnIcPFIjK1INr7y5o'
    '!{ad)IM`_nwQdYX4PG6VL*5F_zdjUm?%2QM4vfdyY|Qf)&gU1jKKV1wuN}7{{5s|NrX#!PV>SPXcB@1>({hZsajTsPdbEZ(lRHL;'
    'r?dmd_C)mf{V(!bauqo8HGm9Wc@8{rasj3>y7dVa+AR65*DW7X3|erHCU=M5abdCh8Q!|MRs846V)?;NvBJD#n8%x!&YZ2RCN=Xn'
    'p<CHv$YS9gI;vqWh}^4&MH0k;A(4h3S^vTnx@;(6Y6JU&Ph%Z{iDlN+8?47k$(+Z=gy4jM9jBr56n~X{D`lwaOt<Se5<g=QQ9lt$'
    '?yNDUW8-E611B%E8XhHm=FTLXMlOTLF^iCB#2fOwz7aMK$ihda2T^&^Ol(D(Aw`~K{gJoJSPgNBEq9`AIG-f0aZ8`4bH$@I_#XN5'
    'gu9mB<h$l|3RT`oF<-4($OdmK=1FE98Tiu#<!FgQj~`1>$;1)dU@D2-R3z{x^XG6)q9+dek&ePFl1L9m!qRM+eUp~Hzm2CvRO`yH'
    'AmM9^65-#bNXlU4D*EP~YrN54{<QPPR{E+!0vWitf{8tIiu{)JoeWeM2iEL11_zSN32`HAC2<J_3u0leoDc55ZwCssDzWq93iI^B'
    '84df1tJd!n7qH9(kuCAh7IK!XmE$_zv*XDc4e{E$D|sQt+SDQ4IDXZ4b*k-VI<;<|JlS0-N_x9hQX+EosOWD6c__Vt^hpmPJMBlA'
    'r<*P!-zhohJ+Gvu!z#lHZ_Z(D+V{`KF)N8P>ti~{XwN)ud%iT+(Y!+VR5X&BbF-A6^LQ`4;Eg1)bIBdbOHY!=Iwi(PygNgczLrJ`'
    'B5d-ujSaQIWgD|Rvze?csb#LE$pG)O8RmRBwfgM=u}vj$&uwhPM_c~(<Z^=3^?5&(PYJI}N%4zkoAR5^3i!`58D91sA;FDSrDILQ'
    '$?-!Dv`feU)BjBaDQ)cpI@eEw&-tmyx#&45<@x{~DEObBHMeH*BVj{)_yp^!xDzM)9FN<@(h-bdUtadlk34n8l@c{QP3068^9^4W'
    '(#-yK#H#s9gseq0z3KEdrtIMy=5KcnJx3=T-0t@Qs(1zx`c8tw`3y6Ea|}omrq?7c`C@tDZ%xy-gP&}k3sg9VnFoSB4+{i2iaOMb'
    '6|y|PwZ_6TMiJEIv8TNHC`8T6)g$Py&uG(`F;v0tOLXkrE^z2oI(hSyFWCDiiyUWynGuaB_^6~84fds(_r&+tXJ}|NPKOM%%>FYb'
    'SmXTLM(J!rtFxtp(A)48SCdchUnY%G4W9!DYK%i4{FhFwwczo`7buge2l@26+$|t8IhJHKvqA7}HE_|OkRKMH1Fk8TfDbyk7T*Z*'
    'Mk6B2#&+w47G--`f$qzBt=|1DLKRuqdN$%9WqHSgdg=F#f3#UZKMU8RuM9Qw*}L!3;TH4J`Hdo=yXOS#Dd=Z59ZUzo=|#-YR5m_Q'
    '^Z@Sv<4KO|XV>Z(Y`5P3!?{^qY%xnxX=_X7bOJXzd=B^NioZNR15N%v(fP#hrC%w{Z3#rmf?DdzmTSBS&th6+)do6i&Pwv~nF4U+'
    'Sw3CWkU`$^oWYpvlR%q#t<i-+7tp?Cp~bV=ry7!nKe9|^r<!%9!~{3?`EX|LvTAKxbAdP2b3;(4@}$*!^cL^DlL0O9$&PxraYt*0'
    '-Ff1C$R?)2MuW^dp~r+aT_j#OO9K6G?##@c`XFZaQ_Oj>1|D8xT&qW3v9ghAvVOhsE}Pol&$(QEg;Qry&gHHb;pfXmaMY?bgip2o'
    '_}*_<(XnoGh@}UUsJXsp=)I|N%w=mYBD_zRIrr#1xeEo8cMkGV^p0s#L*1TnavUYwdXLnOK!Mf6Uu{i4;@`6x9`v&PCe)hlPA%jr'
    '^h*l^3XKGzb8C5jr=ReA9Q6ou>r~>f44)`3JxA|8uz-wtIKo)Zl%wNTk>p^mDSFYbMLI2e1a9)3pq5=C+Fa{racR9lqfbX-)72G0'
    'EgKXo1XgohS|5zv5G?t2On7Kvr|@(1IU(169d&KnEW*s;Dph<khFH|l#b2>$F8MT+#~gp+N!HtDQN}T8gyYf~V1d^$=F0I3a#_77'
    '7%9`cY`kuKaq+XsCU(Pjo3aF|skGXg?PLCjyJEmqsL`Irt6iMVdybayJ@%ZT{EkHtMw3x==IX12v`ek<)5KOr)>a*@SgH(mpk<7*'
    'T>$!hU^BVnxG_Aoksu@=>^0L)4zBOb-)Zw*b(;P4*)@&`xXqyoi@D>wi@6`lorOiu<Aqz#Rq<!{8q>jZHxd#tuc&!pE2(|4#?0BS'
    '6EsUApE-jC<l=)iB)k10qw_bFJZy3R^#<}ljEqf<>6u>3q;+P^3e;KlM2#UQW5I2~hFyhRM&L>j)iJyPBU_Hr30<o7M=vjsW69S$'
    'bCRbBR??rYR`Qn<DNMBCaln%rCJ#I}1!9Ha3}br+Ol35|E4!8PA4ePWp!syYd-Mg?e&%0Guj_y3emSApKc=?z@j7kcya##QL+Clr'
    'sydze@xz!HH7TGH;Bg{e=MQiEW;(H70nvd|CZO3inbiC_3nY!zkyRfQfnewf*|xftx@E<&b@(D;d&v4aOl!#ix2*l}uZTBj<C`p?'
    'E-Hy4vUo^zqKJNWyP1jlI6+)kc!jjtbdVY4Wz#$6%%WEhWYb{+9#L~QkyqfpfyZ|DCAPg*;QvqWM-aV)^15SXyX=X0o8^w%7=*;5'
    '6B`b}hfbql^F%t@@k9jtJ3)ev(J6%2z9!N#^$+bMbCuaUwwvs7IZI4&#fjmNG-B~jf_5>xAsjNd5-z;!O~<`kKy6<9yd|fH;6HkI'
    'h8S%#woThOgu`yu;5W0M!9D5o;VhOOw)~O+*t=puN}fJ=v?2*SKKq28I)4Ps<H-Tb*wtjO?GHjbN1J^66w%^q9`pS^SkgY`Z)k<S'
    'GHSc})z-;;Q$9Z=n{M@YfwL<A;ixM-Th;Zm@ZQby;Efq+aQG|44Ql!1-eQc*U$-ECZ3V{f=xiW4Qiy&VWipmuqM6vB2`0k7oj-W?'
    'AS1S*mbet@OU}zbNw3!<c}7weba-w#Z}-!uL`@h2ecWC_LwXd_ifPd5X&Y7>Is=_k55R=ML-^RFHO>yagueai1ChZE<aeE&jCoZg'
    'b9dksS<i?N?~aNvb|Ot=%(WOs?&MEmXW~hI&zLiLC%0Z$Ew%)m;1)yiSEo@u^#I;I`T#n;oq%Cx)A;04D^eTvgQm}7a7*(J&}8=?'
    '&nSL@DvW>A<*C}_7S9BP<(D$SAs?B`Z_}7isTtsv)gi{d@DcUO;w;lu{JK?Z>LSs7a2~i-FMx#+bKs~;BtE*M8aw0+B2>NzCkE8O'
    '(*HPT&b%8W1{t_C=M?$w?nZe3AO^}6m_G5_jY%+_2Y51UrdP=ieatUqg388-1H3ZY*X}L%%{512deDf>J1_*ytX_fbp;2gHJ_0tE'
    'ykUy}E_7_;EBNvEeOw@^Y@5MO!F^j6LnoCbcxIY6%seI!)(=XPT62?0wjUoQk3VCE3dP`*HU}uq_(~1xCkf&T^7(<)`DCiv4W={t'
    'C7#gIwN+|LV{DqLVT99iXx)Am?n?}V2d>Y=`dnXpgDV4tt=XviN;#tC&M_6CgG}bC^`P62K$UNYnNwR{FspxHdY|_uA|@t*vvst9'
    'l8!H9{G2e#FU-Q4w~xam?UVQ>8pEd-S-_k<f!Jt3h+J1)hPw}H<NLo=ajHWR@Lp5~n>6;2_w)NnVZaZhp+b=X`))Aor58a^Y!Vr?'
    '@C8%-H>#z5LWh5PIGI-2@P>Tx^b4Wenu*swlmyiI-8j9$*fwylIeFL33CMUBA*EVFEP3HQO#ZM1FB+D>KZln>=c!Pn`C=h9R<&ZR'
    'b~?a#wl`zpunb-KP{6qF+|5>M5vLE`Uc!X#Zei|iaw6^}?Zsg;O+lW=e|$0e0o0mW3T!jfF>m57T3`79x6e{*d$PV8=**SHzniXN'
    '`e-DYwYeA^a!~-YPMktlq-P=5=(Aud@h6#7h*(~J!d4=>ny{XJ#%RA;Nw1s;U|QWT!<QweAf@9BzwbGPhqc6EL60d^Ur~kx@uqP1'
    'q^a#%<PWpjTwsb~5o0oBkB;#Pc(m#_dd~C^^x5rT4@VcgFD+_1HMf{ou%AWKj6i6rqyd&p-9_3OworMSE5v=*fXS`XxHP;NM(QV_'
    '5gSwFeQFNAOFhRI$3<-KsJx_4g=xZ#`3xE`IfO;-JK*+mK9p5xLj6ZYvDxzyn}Xt$*5gkig%2~AlQ+``DU;}TWXaoBa%S&QxKm#Y'
    '`$qpn=Ig(MFLgdJB;`G-esu<)&iq1dv6+Q+QcR%ULN#=|sSDrR|Bi_h)w0EX+Ay(O9Piv-gjA1|H<!yv3Ve0-soe361U;QV80aW6'
    'XU`9keXbZllY7itZD~AkUJ9BUZiG?2C5+ZBO%xTAhJTLCf(QN`Ay3HdA$?73QM*helzcfGZF{THR^1y-#u;scdP9Lt->kAYlb`yz'
    'uI83>%cg$5sn=WnlZ<`L?9Wn2XjOtgC7s5TORTWut_<w;PqS_D>Se$+h(^rNFxsK@9NroCM4!_=0d~F540!)RVWlGE{tzSlQsg(7'
    'RpZBE8Je_4i?<84&}O3bbPN&tV+Ofqw;RLCm<Q@Fh2c!4dH4sqj-L50#=V_UxId=~K3?cY4OL|UQ7f6YT8o$He#RF(nzI@j*z}Pl'
    'Ngc@3%N{<yqK)@lEpB|f%!3WX?zKux=<|Pb8>pJzFZ461Fyc;;7Fb%Qjl8-p;XQ2`K;EPZcI}ykFKjY}YLC3Z^{GrO_jx0}-WUZc'
    '{w2T`qZw^qU9!;QgVA_p+7z1oDH~s(Q)hjTo5D$I%jC@;Or<wik5k${-F#L|6Zvh?67n~98Hx_d#rf%O5X?1$J6*Do@ns3fox2jR'
    'aJYpE!y$e!<%M^}_rj#d9&nZVd>EB-52`dV(AX&xT0akFMXN>&E@a>1%5vlQ_kxztRvT~8Dv=*)xT}Hj`s+_;gho>@H|@a2U!S4<'
    '^ZHR>UL?4^-vD~-vxXjL3W2r5PX?H5fm{2|Afr`Ts5C?mO?E#7_S=-f=4(MsyYP9=c~8aG42^--X^-9fRfCO<j+=JS6A6HM{H}{h'
    'I<EkJ$6`e8u*Norq*1IH38wyi0ohuAz~G6K=+UFY;9goAx+Hc6<K?MfaKmTtnGu7DMXOL$E#I2DY1fkV@damWpr^G)%YrIdGeBKZ'
    'R-s42O6kRaS)|L6#b~i~Gw@oz3bt?Vp<Cn}=$JkoMmh2t)=ZHAQIm&Z#)H%NyG%MdcTOG0A6pC_Dyzbsl3xH)B^s@(<=CA~YV7^L'
    'a`=MZVU*F=3`*rn1Z|E5#GAOo<hBp*nN3#=fI`M9xafp06Dcfb#HDS}sfutMo%4ZYiJYXa=e;H01W+(^!5S<oUdWVe3&CFD_mHRo'
    ')o`=+jLpQoUoF>4U4>hoI|&ai)!}zsZJ=Ye@koWlS|(p1mY#EG1JnH@AC(;VhS-g>@zLg5#7#Frv3+OYC9zWY_kt``>6-_CIdR~!'
    '^(0!}&<^G2CE*W+9acX-im+YxuHcsZH4&O>a)l3`Y^OgTcuQ@X>nSuEJVt5_8I#L;dKn2khjDAzj0)>cqo5rJ2;Z?a{H3*j$(CQM'
    ';gZAhVEUsB^dB}S?5(mf<D*3?7}SC%_FEgWP6yb$%dufs|IiR#`*B-1#yUZz_BqgZO$oB|kUF#TRy#3X6h)+T?*b>D%mVIv7Ga^z'
    'Ms$8C6WvG7@WNTGwmCvOY`$kEj+T$afgyc#dwnW7S6v%g6nj`%KR(yIE?84wap|GJ%}I^VFui<H?n)xy+62)(y^NHMe@7NwSO*5s'
    '7O?zEKcJtTM^~14BK29mC?SdqZx+?z%rXsp>3$Yc)G)x`%T4g&ze7;<SR{^rb;hdL<Z|=l6Fr<Q%H{0z@UJ{xb~f+iItQA?$k5WG'
    'I)q5a1YJ)5q&@eFfF)XLL|1q!IXqzqHw~OZQ@d|dtnvuZI4ctsEBoSI(lcS=hc?Fg_)+kF7{HC&(;8Aka&5MpnHF^4?QdPMRYb_T'
    'zJR;j#+l#HB;V@#Zy%w%Jd+<sucwB+L>N|eEis~`$nD#9p45z!0}ARfB&YKine?WVpBgufnBHKp?vE(asNV|AcrQWH9({{<4`72q'
    'BWOMwKa2bPWu`#sZYB?{Qs*^Yn@RgU%%n!%TG6+yH<G@M8sO=d9mISW1>&o#D~gj}gi8X}l3Na)hN4sJaEIwhl;zQm$LS?-XeSqr'
    'SI9zB(RsC1b6;AQRk*hl{Fp6tx9Q=voNjE*JNJpw-E)<W94CZo3af~x-k8`ZdymwdTSMqXClP4(OVaMVIUeOKBCNckK<LgKq^G3<'
    '@2onCZ?tB?8{e;??6uZd^~4v8(oeaKBKxA*BW~{mGNXSu<|!;;;tvI?xU-x{skP;QR&6Av42+0VLoW#G-+6M_XBoNA-kGMmhsm7C'
    'Ie3&iiR_<kK+O&XjP8c5v`?KM@v`zNF6<0};`{n*^|Ft#td{+2uBc%PmU(?;Z8Z!Mu$q0Ts2c`UZvu<f?mSHUGpcl)hZn#7@LKxb'
    '&I}Sf<dKCrkalw2j(pzyWkjn*K*YT$2CugRdQ2)PdTxcE?>z;kOLtg2l|Rr>Qj=tTf2oem>nR<<zwMaoomC`E6{Jwh4;<rPj^gok'
    '+25!kheG<cyfz`WZ96@&CzA0$E)A{?xsx-!!ZF_wK<8;?*d^Hv0wiU~!<lpNtbjLob+B(OCHkR$aTcq2pLA_=$F_}J=SP{X^OqlG'
    'kAC|mtXr$k8F+b;KA?JmsM@GX20Yg#QV%)uo^tBx^_pf(W<ddQ>Y^-OXpsgK{DaB8H&uai@+G=pQj_>}T@Op2+*Efa?v%Bkt6B4|'
    '6sMNaKjJNtYyDc@aO8MJ)zW-Vd|cSidPzYuIeNdR9$%A4qO-h7Va39?#H>F@sk5qVI+mx6vP+GC=;I^U*8c_hKII|uTUrB-YKg%9'
    '8rQ`hAyQ4A$Fr<jlG8bhvc_0mZqGPRsh6DK3;mQ{)g^vsibZSFlp*EP6-?U=xe$+U-X;G19VPDeY$OZx-HC1kA-X(}3LePl;LWQG'
    'LCLcDB-^SSRJX{%fwQ|7?+K1-Y)lPf&7Xe9{*j`@<{CH&{%(}!ZC)!!iF|3KeiR($+duOoDr5E$2OM*VBm44*v%A=&`<^M9Yxjki'
    'uX7JY^cWzsq+ck|<{fZ;%|Y1S4&*p?(wnrl*R7eD$yz#SW+VG3P@uH=sK8KnWvhGT3gL*C1%LmUokEXy9{iuu>8(}!ovFDszxYMl'
    '3u*ZmFDS?GBP6ZgNt7z4BKh;8<fLUV+L;jx<Ti`oJ&*2#C1r&~%kz`9St}1(sp(8K`pjD0{7F`kLx&$?yYuY1hZ<dZdYf+ZjB0Li'
    'eiiZQGo|_be<3FHcWF^-<=95P_4H9@Ue`wQ;V%x_;~PaE&MswABjj;O^cEobTACR>ACGmPMOw^njjvb!n$H^MK4R%BL<wXh*n(Rz'
    'Ck3Y`w0V}wn$&9QF7KdZzA(jbrO>&C;w7D^rfQdc5^4roFzGvYw0>D-i5@=w#Ypu=Fm77ck?x!dVBYHj=8CqUz6lZY4wv|P6+?H{'
    '7=5p?e~kzy;?<g#eSKd!EtEa)L)jEh>Z7MHWi*zGUmnRnnJ7muJamtG!ET_#&aEY`eoZ5{qgv9etb^>E^kXUxtq0#NpP~BF>)?aQ'
    'I0<BD)cArImWw}@HEHDdwM_giVY}X_<oH@B3afGgcwchHTQ7%O36Ds%3J01Yzl4`U#f19Oam%^%!{S6jKEs4eJsm}Ns_iDfOXkpa'
    'JM_WUt_q}{Pzo-)*@B88v6^M)CKmrzez4dhxT;B>ZEUkC^;Gl3CQi$27|Rv*<Zx+;ovo`*Tx@-qz!iSwO>sN7Yx6zT45+f`S#(2<'
    '?SJoRieHH45vj5V>D_n!5Od~!r>_l`fx6v3Ks8g`d|_!@U4?9bRleUP)~~aFnuCnivd*bkaW2cgVWo752v@q8@Y;7d2phzDTct+3'
    'ghS0pxP8Oz*7@uF=_mtbLNok1-At=emxki`S3lcP`)2&5iSl+rt>ipvSpT@D%6!n$uCk(WSFT2L?2OT7S=Ax-0jD;>_xE+2$fK#e'
    '6^YBKSwF=2!IQpJ?uK!GGBBZLQylv5V-G@+b((sVpF>^!F2#g2+cIM^YD`bhEG9ViA-QXH3aVf8*u27Wv_9!nhIQhGLpI9>PO|5m'
    'eA=R7eNG@#Dr8F!DhMBatK^*xpCt%fSWcCiT;$!`4XIx1QtHXrV!}(?jT)|%U|K68XqNYR>fW;=!ZA0Dx!}`8R@`jjrPXn4>%UIn'
    'UHRSE{J}bKSna=BKeQ9wPs;~WQS*^?<`#fF4-mwmO6Ju$Iq)1AlLOKR86R|ne$oBBH9+Sb@$XVO@p7Vve^mVzFDx*Zc<&uS{ZIdg'
    '5=heW&Q`YemuA?eY2ASxTi7V;T0DHP^A^}Pl!K_DIpFFwFO+o4mX6(3PX0}iN9j`r%=g#cWI^3Q!p`7~Kz-r`t#b7;%?=b&c@{5('
    'E>34@|E)><I-k9q-aj)4W=j(hb<wPC$<I6R$@?Nae&`eY88iu`ZMCt-vOI7JC8KZW7a}4z0c3R*A+w7*NN!vjq=)j!Z(hoT%I3X{'
    ')K5v~sKRyHSW}#Eye`WGE6gBV!aDgKPA<eVOH8YmY{QN#r(vo--&QeB91qXZg&(daLdggAc$=;jGP~LWzTKqJ)fL;oA+NchJ){~P'
    'F^Fa6d>3VIs_TF|!)<h^c_#UN$w_*3c{C|6wUYSr=N_dpDbAD*%kYOZL>aZWw{e-(FpTXOf^i<M@Xf6*yqlK@<3hu5ZP;PB@{bWF'
    'm9jz3VO4n5c94v|;l})xQD@|wWl*sEG;P?(A=iX;G0&G%O!~h@x^d$+ru64g@`1^0YN7rPu%^Ba|I_Ve<hKsNc(N7R9-D#^e@5_e'
    '-Y;gZyEK0PZ3KAu%i{v8MYy(p8r^A6pwy+k$(%bEfbpqU%+>I7<f?LpY_?Ye?XJ3Hd9W)<AHB}>Oezc0vrB2+W_@(6l!6;Z8Sr}7'
    'X}q?r3e&^Ys4{&mj5El`Hj_%WFEg|8nfP_Mf5&`ecsL9Ou-wV<Dh>3#W0WddyAS0p`9p<CUPK~dF{Hog6?*DNDK#vi&daWgr>nKh'
    '88;&dIO5a^q)p1uo;3wP@nH~jFA#y7tZ95n<Q^9Gy#O`2x^0U2YhlIdk0|MWEZn@^4A~p#kUKxWVZu{_z~<5l#>iO}2i2ZKC(mpF'
    'VJn3k+W8uP*<>vFJr)w0y=^c_cTStsFAnLzt;faF(Qs#QB-Gip0?T<^fjZf1Ko+#Y{fUaON81k!I+ZeMVdbRHylo)hu>sO*3nrL#'
    'vyn{d7!!NYoniGg2rlN$qcfPh3_1M++`1nFSN}MUx6BxXWff21Nxc-9@3|6dv0H$Zb~3tV)(PLb9fMbLHsY(*QCRz=8<~)u2?)~%'
    'NV`Rsl=LOQWYHZ^Yaa{JPR}Bh-WIYGty%n<-5K<bUHT}!znf9BeFSa4O)#U@p)fXF!&bI2hpD`}gxRI%31|2Cfmfn^xP$8tD<54Z'
    'KV6oE=MD@3V`Ee7(lVPdeX<d=vyvE$iqY<bXXL9RF)c=+D)hyXdCa0Ze^Tdg5z`Zp10(-_MBm_k9H=CO4K4}5Phk!GxT6Sa>JEUr'
    'A60D2mz+Q<kpPwujkxFBOmMkJ0Tw4Jfx?0uAav3|L7`WHt=CiLPt6>gbvMVkhT}Q3F8Iwn(_c-$&5UER9?~%NbPRkEVvC2DAAy}_'
    'lR!r975S_~1zQZ5!Hw$;Y#-T=G3;aI_~2L~@;%`M3>9o~Y>hUab^9x^@bd(UDNzEmltr6$4`ZQgpEi+<wosjpgJh%W0Qxby0^Yvn'
    '41?V6B4SAdtZ=*tt9oqEDx3_4S7>AA^JXmiLc{j($5hgz>l!IroB+Z!<KeY^9ylKy#jEWz!Ee=P%%S7zY-RA8YZk1<Q;I!GJ`vl*'
    '*~$4y!Y31C#PN7omHrrL=3D`#H8bGhucctn))9Xa&&FkYIi#Fp7h=!<g0`lMVE-#OU^3?xnOQW)R;|Mt3u`w(d-4r>IX<Vws?|i`'
    'Gib{X@=PW^54#b2uB~DGUQUwJ?`{M3?_MIicmxDn%D~MkpMad7CC=C%ik9}Q!kao1q2g;r;`4=#<Z6u$P{gdkQZ@}pAw<(Q<ilIA'
    '=jUBy`m~HyI+x-si_qf9r>-MBR94WNx^K{W7Jg(>KrAp+DZzPk3BK{w69(Q_w$0g}3?lv|gU|^_SRH-<Xe;)^%~tP${TECg_%;hj'
    'A1DAH6gH9y6(i_^u{G9TpV!pQO=u0pa#YX0+w>caK6(!LM;{EmM!vhKihftd;S0y@@zYfr@O$Wacyrq%-5C>xuQmThk$OEyYUVVS'
    '&Z~vATsuDJ^#bf@yF&g>evaDSE{1X^T%lKGwY8A3V;|(wt!p<dp>p3(@Gs^+A@subQVRC(nUd+lD9QH`mcQwT#v9nom|Fw%TQh~c'
    '7JVcdK{8wb-XR~et$6fK6l^yi#r;P_fXy*yEYuglWAjFUdun@Q+J|(`?D!MB)o&9Chio@K|Bf78e&Gt!vh5xHLfRLpMKohiX*c{S'
    'ZaW$C-WsM0<nc$Nxe!}=(!T1+_`;vV$YFLJ3^|bx*F7ZhzWF&&<i=Te__`Zjr(V^hw;@;H^`L<J(quFB#Wswvf7nE<oDe5HpLUVE'
    '7v80I1jkcV+oRxqp#<a=%|#BuqG&9^0qda|xahYM%y1t?3;!&E2JePQURW`hd0CR!x*!j&0<v(u>?M}VN{X`}JVc;Ws>`{ql}9ag'
    '-^-^>E)o0oc$3-v*O|Px^T3s_BJf9?B6P@<#&2&QXAa%q;hkqoP+#&ZMxZ8%o@&$~GnsUp&?SpHX5R(h_bvkUZm!gx7m3z$4tTR0'
    'OS1*vXQ~L>?MkSLlDYKE#ZJ`hPYv|^;B;nTh6;Fny%$_PVGK9lHN$bN?<BGNHPQt2c%EDo*zT|#E57lBEw<M1&1-x7^@B9<%#B9h'
    '8tZ`1>Ey;Ytr^Wni$yp(XIl74$Gj-Zmq+>E4K?Yd=Vp=)Mk|<`Uz*7?ex<<rwg!|RoR5u}4J5l)4{I&=#V)3|m<^+!P=<yQ5^+e!'
    '$3AG{q3S(o=A#?HvGN{bR>jswWqCB;GtOoY_1o~EJzE(6BA=?&Dk4;tMhOr7TFV?;dygq=(O@Qyslvu9_sQG5H9+*?V_-of07d&g'
    '5PxA#TX0Dz{&~6<v>R*UywRng-?$B47te=NddilM<TKcuFH5<HZh8xM+w}2+x`f2n{9)o~Wh9Zfb_1EU`U=y%I~B<Pss^iXb^`t6'
    'g<y3h7r9qxf&#@B<QUO{D_n<B`Ef6J5u^c$`K$2tMLqcVc6Z<*)VH27Q-uAnBhhBhp-a4=$eH{(Vha4j<P4JcynrznqZujr$NY=C'
    'x`~@}KhirF*OCX0MndxfM|f5v7EF$vht6a)yxF=L+%#m!x61Co61k(B#c~im{f<1=8#Q{l&T9f8hdC?tWO;Y5NK-+_G4JX^W%>`>'
    'm<en-Ocp0C1n2vW(Lh%TvZDU0T~9IKLGEKf&XWeA7j$8sx+#1V`J7q1#{)pK4lqcC;XQ6N^vr(;P`-k-SGf}VUF#pgj)RJVh;b#p'
    'xu}IO<90N?=)`5JRTw~P&;LlI-yoO`#iz+8(MwG1Ks8xE&Vw!1eaLs)M_RahCOR5=m(-Ws0>7@Zg4eT-fRvnguyDa$uvbN~@wSX)'
    'OADjGJ%6vbwLry3*qc_%8+aYhpA%ZjZ`w!FXA8!JOAd<A)|_WlJvJxzKix@mHtB(phnqmVLka_PvWf6F6^yQe5@e6mfLVnl!0ixX'
    'D({>HofT3I#YUpdCUqI?g&&Tz%9Yo(>Lq>=K4|^Nt37{;u!)#SJ(0|(Q=+pON!hPVh{|l>H2j(tPZ$K2LpD(R;$q&d<h#h_ZX721'
    '=im#4SD<RtLa0S5z@HTlnfKFDRxiFP*;E59K_j%~Et8!TCik@R%704}Z#RA=thRUa!;5l=iFksMIf|G9rizTP{zEt9TY{G1)lir#'
    'K|ecP$gFwx2(`#g0)trxVbI=Em>sEw2ZO~SjK60w|8ioZqWcB5`~7uXv6?f2MKbNYRMEx!kc8j#tEj40AE74s^yCO_ol?cb8<x^-'
    '$BGzFr)!KmR}q~pbisNVZJ;`9H|j{60W99VBu^{LpaQoO_)lI2UTH5~xBAIrme{@r&8wLK4jicy2o=TzeP74<)%G{}Gh>tJr~3xz'
    '%M}?!L4G6gqi~GqNE9%SWhur{36ld2nP{_{J5#db1JUtW5(F4NX3Y9_f;X<#ICudcNB7~n>m}D4;g1%Ud*t_)H7<$*3$fhR4YE=^'
    'hww!HF;x%lvo=w}+<JhgwIG%D=dGfztDdBd<K~c_t?_&rxu>M0cr-M*n+H{=;>nv@ov7!b5b$o=;P`)Hw(oodi@*Qa#ai)eh0XHx'
    '7LMk@g&f;1OP=YcL|#qWTFUu5qI7qEpe{BA(dH+HXh!iS|Dwh#{>w3AlK0^O@yXDM@V~tTs&uem<-90lw9N}`+%=mVbG`};=hZ>;'
    '!rApBS5%s|hl<(EZ1WV<I#~$5tjpup<W~vjR9f=aFYllP)era?g;(g|Ndb+{ni8r#l8n>JJyeFTAsE=%LU4-5$OTPy_+NBB@`^nJ'
    'zPd+&Prpu+6JjfoE0(i7b*hmi@VRPp@}enMOe>K4Eq5m;Cbx*URmi3rAIZ>%zl9Lq>(>xAS@-ydEG|$pv>ZvxGpfXbbWfVMb%0LT'
    '@_>MH;<(PwjSRT`6bw13q7zbO%)a4SV1|Fv;^76!*1Iiu%`0N!SY`eeEz0V)T-_8(IFsQ}wyTn<+VeB%1tWvJmkT1ejV~_}VKU3;'
    'n{Eb7d;ELy#=U&Xb&v<Z%v|Euxn}%NR7jdN|3h0EbHUy?EAX~4v2Ig+bK|PCH8zi9j0J@MZ;s|mu~rSm3*6D56#gPtH~#+HR>Y?v'
    '2f|7JCx3b3B>jEr0$p&*gE@FjoavSROyHb@U|nh@C^}<~dmN6Vs}1*<;}ccDP4_G~U(~;t@#wPt`c9>JWrBdMN+}Bls#^v3ufOA%'
    'Oe#>nIxF}qhqq7(x-G=j%xC<OM+*oo#)vr8<4kHvMUYC3XNe=vE)sTOb^OblbIF322Vgk+3o!qoj#b_yLAy`S>z;+aYfO79V&iyP'
    'Rj{(-3}?luRJQ9rY2n7H2!WhU1XXCG&#y|)<R7gr;8#V|P+!I{Rb+6Bc>J!B9KNT-+{%;&y<6rXm-ZTZ=6M|$Ct?ewH%j9gPZtQb'
    'DlhgO`)D;j-Q4gmHo>N7z(R0JZrsLWM^@{EZLP4}#f5LRNt5dHupo-2<oK7y;tBmX1mCRd2GJ2aN-ff?A^Y%kX3O#f(!u&0V;r*^'
    'neUxI=YIbI{)@)RFT0fM3Ql!46y%9D{a+NAhhL8GAH`d=OBzZ$EfLLU-S>4BA%%<*T1Xj1RwzW;J8cabMrdd}^^E(vu98q8TPhMl'
    'Sy5#3`~Loeb6%hGdVS9OcwMew?ftq~aNg>zV19Tk_vMC0(J%Ha(eG1lget?iyx~Wg!nk*8)aM7~RED7o^<_~hBXn6rM@?~J93+bA'
    'y4FFSwC4(ZKl~N`{NpxYpep)xcyR7i-N$woP6_<etg=Q;+hvYE^9q}NMLc20BLz;A)HUHTxdiSLZWk~1&SW0_$c$1mDdx4hw=kZZ'
    'QR=Ks5>p;yN}KP5^rR7MdayknZ81gS2cpmT>2NgqVKjIt?Z~qRukEWH%qGelO9D1GcYeRye47>JxZ%tvA#3kuuHjdAVR)()&n&%B'
    '6ud-%YErx*{@t9+yn1|>ceF(k#RWMarOmyJ<-HTM`!ad7XhSsf@jD;;4<zAVsH3{(nRH!~zpj1j7E_0LTKAeBZraa2RIDeAY#tY$'
    '$Y>U6zj5SA)t=zZT&BbOb7>XttMPUwL(hQuru~P?Nz<oSHyfb(L{*COA(6J5+kh5bze#J~o<V=I>;#`KH_X2FN5ZyZ;Yqt->2-XE'
    'yfKz4Wh#iZtP*UxdyO+EDv`6n&QMgkI#V>h`?<*G(mtL_fk;HOc@#fNL?ujgQ7ifSJj;`lX~o*Zbb0_o{j7OKbMA?GBiW}wC*U|e'
    'R2V1UGOxj|p>~uKl?#XJE`p<%Du7)$4{J}|k2CqLqHOhCI?TluC?1fat1}`{hR-J6u0Q2mp@%Ap{65G;cUn*lE3}yhHDb!8w~y!T'
    '?@#@I11b^PI%!+}g+G(K$yK>X+Pfv6-0W(=pG;2Sn>Xyh4fi7e^*$0^qqET9EIaH@{b7LmHhP!Y8u4J7vM6Oxj_y17meQwnnMfNQ'
    '>R3}V!|WRouL@bs^!=R2QLXD^?i`%!w2?=kST>71_xcA<ue%Cvrf9=;XDe}+W(M|sVT9FQ90P05JO*u*dcgL*0zMMYP~#FKyz#s^'
    'wCad45{D?zdle$ZC9#(DmddTv+S`w*d<}OV?jEL|2*O}Y<rf$=z;!D0pGH((nLq{gL^Af2f<eWpI8wD51R^2MJX?hgOib~ZSO|KC'
    '^^r`X7P|e<0{Cp1g@jknA?wRYys%wa=&sX6Ugf`KC_Al!`DnLF?BAeE2Z;Jfi0xZwv+*8WzEBVPd3D3E#R=qB!cnrJC={}0sS(au'
    'De~)+4iWtRirycaftIKDh_z(w@!jDaNb-{jI(qmoa+xilE#AClCZ$NxWUUV)PY3e0D;~vrCNm@g-=~|74@1Z8mGD@-L`$60U6`-6'
    '5$CT}BbPK9!6@4qR%OkF<<F&H%<4#<%k4CZVl@E%L20Z%8i&4JR|Gzaia5*Pm<G?|(U0@DnT(Tck?h_ICNXLT`1esvu12oIA&Yb1'
    'oa9O}rqqW2uHR0It5RTR_T-j*>x3lqF(6t}7)!tia?M-@EFNeF{@-^}lD@fEx>Xiz-q40ic;k$FM?JHhTSXuCh1{E88kq1<CwiNv'
    'J_&GY#Jc7;fvI&CNZJw$Szaz=>|7yCbGQY!uJ8e$7n`*Fc^D0y9c%w%(*zR2zCxYe-ieIPso~Y1a&h&t40M7_g~tCdzO^9`==sWU'
    'j8^{U$@wLqy|EYRC4-m9$wjhGr-Q%KC-eDa^Y#LgV(LNu^yoq3w6E|(gB*ZY1BtWeO!6e^AsVoE1S5ayP;Q4lu#b}m=9g2M5?%l('
    '%zHsAHjU6S&wdI5)~{!lZXcn`Y&1wkc?em!WfL4&)($HV2w_HJGbzCukTv}!Hc(c<*Y-VuCwEl96ODUdt2=~&=O^LY9Y1lx&wco3'
    '^b^KSBMb<oq)E^8x%5nhR-CZuEK9S}npb6(OvRs|!OVG5z}!%(MYsAl8mowf&Haiko^JjiYa3>q_AZ1yxi)~@zd?#!SCNR$^}wpB'
    '0tZ)*<K@zeNQ$cy(CuALHb-8e55_-4qf{KQ3p&;uxI>wd`}vHjRPPrXIRB*U-ZYVCCoIWb%~FzQP(YT0Q0#X92nl?U2`Otkutu!l'
    '6fjautD8oVM<?^4Urjpdteyo~R=(KmeJb#+3;>?1B!K^EF?Lw2;W$DjaZP%UQKMdpVBz*}ycO2R>FJ`Y@cDuim}N5?{&QVReDWlS'
    '$%+no_s-AQ63>Biu1#v0Joh7*KKU(NW%mLs6!p-9vg@I~yAE;7TR=VIext5Dy$y0b2l>%%U80|>WSA^pXP(P~YIJ4E2=K3PgU;(b'
    ';M0NYVEN6BBt_vgajiXwtZrNZe!4TrJFQj_-Zrgee7peHEllN=hnUjW{v9CSZyzDfz8P@-feaiLnuLzM2xqk<8gg;RUg6hMDd^TA'
    'SMKZlU#KKd6NDTng3n7B+&>hAM@^N<XD1BG!t6+XTmh+$79xj?e6Zu?AjmXQft^;5;4^zw(h@zzY4vVPI9DbOM7%O1>wiQvhk4Ev'
    'PVR9Rm&cScPD|d2*|QU9QI`T3?|lw9`?P2RYw$9T7IDz}20k64$Zw+>-1bBs?wV0Uj2$Oo3uPzd6juZ0EpUZ<Eqn31RN0oj-%h~4'
    'aZcpS1fTB%uM61SZ0?)`OR3<rY(^>oq6-N#(5J-+FVHI`0?ih(X8uMv^UD{q<sgg7?!AevObg+){$AvA^afnGdpbNUPpICBT;SVv'
    '4n1hXj6#(;iTk&R*i{reNI17}c8}SJEz>knn1(dEZ}*BZX;i}pwmqYJ4AaR<oxQ~3mIYM3kw|`OSc2h&_RwbUYEpZ08&2guA`j{Z'
    'AUpUZ+;cDyFyTk>uP5hlo99+ocO@C#9Mx?^dqVg@WjVs#*?!{ab@J5C@D3_XrCIEEGLoMBI~;2TjggW)JF!gaD6;%rPP+E+fm&QN'
    'z4&qroNlCrH4+NRmsMWG{!};Fk<f_Ky}2Z?Hx1ld;tVb%dD?5-J1_9IS;2k2GL}+xH)2`)w2ME@y+Ru)3<_)G*JII=E<y}ekh#4s'
    'c*xP1OgsA#d|xU77Ed{kuJ5fTTAGriIv|p`AIX5W*@xlr!~m$3yPgyp$AKcv9)9=ovjUcAqcFI65>I<sDs%a74r6ViLJzI!p}!u@'
    '7AXYuv8U|MBI`sSfRTG5elp;L6bES7(=rK89d{;PGp(S9SRFR+`GlJW4gvE44!)mLiN)XNP_~O7I@Ha-$^QLMwR!&7FHRY!g12%+'
    'kD0LkNjc=D(&HgwTJE$FPAZs1?DkB7lcV*>v7Bf+*=ZB(8Fm7#NAgjukrn7yZ^w(qk3-FWF`&KU1Wxmx4nFfY0j=Fu_Om;~9S_au'
    'YTj`86Z@3nFz?@$Wz_WhKGdC}Sl+$3O8U8*3B~_;6nF000#ES&;6PV9P;*ul%$P^P#tVt~7+=B3Cf}0a=e1b;;utwUPnWnVHIT1@'
    'EK>Z8-DoHi#d<!iU(m7COI#M+DHdklVWyZqr)Hhw(KAvSm<hu=I&Z%g`SigOUgNeR^HT>vhE)Kxo>K%Sk_!MUp%gAyt3pg&89LBj'
    '8tfgO1Z{SV;S%o=s4^#~v8ywvIb1YXV1B$(1SZFc>%9`hjiGC)k%wofl$}z@Vr&iw59$D@qa0mVRfBBjrHCG6lQ~n9$$s82t>32s'
    '140W4w`T~1>^T4qD1TypN6aK$@-jp}J<DEt?ta#9)@?!at2*AJI~t5FWHS!Z<J4j2Q;ht^ETr*f3XsaKp)H=Q#3qui(92^MPp)VL'
    '>+>nX$qNMbFZuz$-5oEnZz9)=b3q^fAAL8=n!Ig{hUXk2>~jWmSVa!!n|E)2Au22z5KaE7DXtu3)2<Si&|cqR`i<obD)+`}G~Z8x'
    'O81SX{aTVBOHe?39&@PG9;w87`2e;qOQC}m{Bg%*8M@3l8PH9yfyZxUB8)oH_<3l;p<gvgAe3Z_ZkaT4P0AC*M!nVItZiOs**`0!'
    'E#zV8Hd!!#bQcb@44}H~n?aPa91+h_q5I3<;XeV*SZ0n54(AQv>*;4eY*{GG;dJ2v=PYvK^#Xf^5F1vQ(GT{C_5+-4&;E)0e75m2'
    '3XU_2UQ1JBn@gw{rR$m59;fL+`X2S{dl$1Vw1hS|7)9y_azV-HO8WI!9+-3cJF57tOV%HZfHncv<Xovb*>a3WCZ#THOi?y#zN;i9'
    '{J~!%DD-aOruXj_dx@%fGuK8?pP*awoZ}hHNmpH3Dr7EFAhGoD^nA+mb1Ob|=sgZdZl|1Q7@*PlR`_H6Tyj%?4D>$@C2P-pz<a!m'
    'F<PhFxc-7n^YcSFf`6CdIa%TouGP^?T$dRpRLg@JDzi!~mijSF<<2`z>mQfKnp_^3WSNJ&8m?l6vi0QrL>St5QUZuhd6HP^c`#S+'
    'JiJ${NoML8F#)>A(Yfoo_Cb%NSrT^%TjIN$sJin$_q5RiQCIdDuR!uGwf93P(-iiSnK>9k-{mvN{cR<^X3Jr8Hlzd#G8Yg>O9|B9'
    'oy*HOb^@<Ay@bImeOR)tguHmS8H>aBgX+MS^@a(1`Hl-USi<U5&M9+SPJH-Z?v7g>qV1BJbaYg;_}Qv;^dlD^#P2;#U+|wx39HW1'
    'u{|p=&-W?PDnCO09xVjZ%%6jpTMRH(yogIXm*b8uFY@5^QPP(D&Ng-PF}|l{vm<M43g_SIE5cf(pyn6*7BTPr!<m0)%bD{m4r+dT'
    'k`hilW%LynqNQ(c(q+d+kZni|sOdhB_nVEPI-@CIEx#W4zKN$!JGz6FRocWM*OI(wDX91DNaY{5+1aE~m%*-SCG0JQAp#{cbJ2C?'
    '3@`1~VxH2fcxKaSD=MMqJJZ!3E24r=qJXu}(d$Y*yxLR(r<!Gun4}!2f3p|FExU{dZZ0Jp<|)a!bO;__lxa)7oaH#-HnrK_C|xLX'
    'y++tyv04<DJ&%`EvXqJbo=n|J^%1|Nuk*&Sn7RJtk*N8)1pQ9uBI4Zm!YFB`QlpD}$=fj}Xwvf$98}wa)|M{AI|D9}u&_#`tF_(M'
    ')5*o5Sy|EX*w#IQC(q>^b*4&kgU`R?4hmL@zg@X3e!ni8XF5j~ZAnn446eE`L9WA;AsxqL%$5POCuK9AwL-8%79TFX{uaG{u0*UL'
    ';hN^HB@ZpafcEcA^>a+F^G{SpIZEH;avrYG=3Eq<6F&J{FEa3*OYNBTPW&e}h6?|cLamxUhk5g7h3NOLeTc19$&}O#GiA=R(8QVu'
    '+||7YKGtgk-V!?G{ooH&@Z=VL{(J{69~rDerR|NylNL7d=g+f0e)@yMEmko{sQ;eZzQB!Fe7Rbj{@a0ZtKKUbl3gI~E-hdtk4I43'
    '=l3y{kEZ|?69X#E`VQT=IGfIFMr7uqFSye|i@Y#Iw35ek+<oSm&CO?@?KQerJ4W!Q3b>Kd9LbI};hX2FLYwDtV*5Hjo_=s7^;IpE'
    'y0J@xae4Til65Mh${wym_LJ<Hz@}NWsPG#d^*0e4zO^PyY8HJVjD>dwtAIOslj+Zgx7ikHIy$UbzRvOUst?UFZ656P(Q`PZHHn;3'
    '#bsjl&s*a5D2BJk=N02ihjY*EqNrI)F}&E$Tx7837^?JE5MNZYpdam6k33s9V&S&^@N<e5xg10hzAS`6qOJ7~{T}>@AkgG!;KV+p'
    'FBZsHvjp#0i$&Uo3k8l+XLzS=eZ}XuPhzID$WhdbHOzYTV)5oxT=YAz4PC39PG9nQjBf65!`lp8k@bWTjBE@b*PTc3nKUK%YFSs^'
    '*MGT<MThtCZ}e0-&R@Y2RE$OmHkuT0HhFY&r$!|4mYk~)Z=3}wJn)<wwW*e|Gri4S;P8af@RC4j=M(AOnh5o4&P0RfeXwGy2^e&k'
    'Li)R6s6IC(_#?Q>rs-j<{gMl5_Ueh9tQ9V80@=Sgf~5~SM69?zu6D1csIx<goiaYeGjeX^E+4UDR^PqE1ZK%n8<h=F&NmbKT68bt'
    'mUIm1+I2F0uB(9iO=%JqxdE;G^$6TjoLToJUbV5IFopl(fqPRzOriZ**ZgMbwWXZi#C5_0gDRrE%kOcoA6BQXy!+3`zAem`NDXGn'
    '!#Kv$noVn-uwtTJSJ6d@QRuy096i;1A+6)}p1!g+olC9MCKvTAZCq{`+TXLaaah(oiFL!_bF;o^k055l6~Q}GQ*KLjD|fNk8PV~R'
    '%XwMZwcM&4XXc`;EN^JTQ)WcMg4%QQ71N)ji)?1u(hJs}r}<~w8Tq2ijK@w*JovL2#~+QqG}^qO;m!Wp{C2l4{%kL2$HKm+f_qla'
    '1pYG=MCI=zxIb39i$k>DiS~M*<T-x4$kk6d#%Pb1GVXLbW82R~=0}dujjD;%S%q2R+%=h~b7~-7q27nx*vIh6*@<(jr`y{tkoI)g'
    'w{?EgV%9;&8*5cL!u)g1ha6rC?#J1R8rDwd{T(Y3-wE{RRqs-y$^&Y6`uUHU__lLQpP>$ls4k+)(<|wSnly24=YCqtNeg#9`-Ip2'
    'iKRb2;W#}Ve@|RDU4>b8cbJE(N{DZ35!h*a5lHS_iBBZQfacY)OpwM&+Qn%ep8fe1!`c>y_IXQF@zZ3P(_f~dCl-_F>UjZ7<JEUm'
    'he|Z_gg46j8hniT|Nf(_X6v-@+YiXd-X_JhS+vKLQut)W8LWNc44z-$1}0LIu%}@e)fifc23hlgVDt$!WnnnYJ}<}oC>r54epaO4'
    '*DIkvTb5J1T1S`w`3MU9kzlsJ*+&Kc92T~YNuryHwodnB>fnm`hvDVJlUricD}hO^Iy~B6i&H8SfzKobU^O)b#2);Czwj)v`~0c+'
    'c4rJnX7D%@ofCu#sF}1xiwSx@$AI?NRz=^eMU?jvX#~~^dEzUI^odVVFkE{S9u;v~bQ`&_<A@3T(-BMN#LR?B7=zat|NUCcHvID3'
    'Z4eo43)W>^0k-NQs{imY`el*^@X9+t@7_{F8y)pWT_}_;ih3YicjzcxMmJH8^#wc*;2`CW*YJV)DE!-v;f9Ja+`hS&%-1;z2Qnha'
    'v#tPG@mvz7PMtv_KNymp@gZ7Xy@xpxXG#ZWZUr8fYf-<9i1}r2fp;WA>e1eEI!^u>6_w*bhxDEi8wX~9uKqSykW~uYuDycswx@{y'
    'k;zUOGx;Q<^(^-KszgpKJApk+{Gov*2O83n#Ax3KMmBRN^6$KYZ<Wj9X}a+!&&Lg17iuE4bFGNdIfU+ZzC`V*0bHl*Vk*Z?A9F*5'
    '#AEpzv>>~b%s*EOO+Uy&xr}IH85;@5hoqdgch?iktAGTWX+Wu0!6cF@rha@>B{mZ8sO@W-unq14H>~3ELBkDb$Z>&KOX3IJx@emy'
    'YS{plci#u)RI^Er(;1A6#_+(yBe?WwJbA;3Be8Gyz|pVQiLYlceQAMSi`uRVlCby=FzOB@+Mm3^jc*<}o-L1`OP<90S+015`i4*L'
    'QXq-4#=vnMC3IV&#UyXYrj5I-z?eogQ9S>SC|9Q8gXIjo%H)zo32MZ2(;PB*N8U+lqcr$XdIYX+*CF2TRdI!4JicmOfPy=lXuCxV'
    '=|Npv`l$U`%-b+R@Ag_p+di7hx%e%H+Mhgu>Q0%Fx%-!ryKmh{f!{gOa3G&}R(F$40k=VAy$YNNcz~X+{0RdZ>&f?pb}*%q3!|iG'
    'gU|Q%$mhw2QKDW7a#C6kzAG5Ql8bY|0khlqz2}+c%uFNkWRo3C>81rh##aK|OHp;=c3XfWEr-e6+DR?$D^CLH(~{`gK2xZgsQ@&!'
    '+hApo4VgbJ3uGd5pr$2DM*P>1e-WC{b%qLwEaTwHPhZewC1Wtb3S;e0mY{YnImHy`8_~*clY!6LPWbi&3-*3SkRK6BWVsKJ=xY*m'
    '_?8Ua$5QC{+y6+n=UYnuKdw$>LWy%&6IByq1HJUR@ZiSl^sg_mnALipUVk<L=M`PHKYwO|Q!cZH(q(DlR~uA#%VP>?d)H3rx*-d`'
    '{WO(q-3;LDc3IN4d^Y}L(hA65J80<K2RFH|L(4x*cIr5(O<KRF)7AbNB(?4<y^fm%-WsdoNh`MEzOVuNt<~2>?ICx?qaV9P5A@P#'
    '{~aGdq~#(Q*5eKN!Sz^Ai3f|$l#|)redxH?5bir+Ml|k95T_=2Cu*}X*%P5j1vyRuvLTOwj$S1k(fZFPGJq@gZp2OTeAZj_Rb1Ck'
    '7umT_vuM@4ui~jnUr~~uF&J1~3;%;#aHQZYWv{D7BKQ5q<8v(Fl1+J}+rb}@QBQ2RQ3}3JGbIs0kBH8sK4`zIg(QhOfy0XF7@j``'
    '@P0wFo>iUD?E6A-K<h~=i8;v)`E{N)nP&*zb^imMe{Z4w-*({He>(5-^oajS7x;7XO{|+`K{QmFVa&7w%ypIq#WkLIWoa0>^t7Me'
    'v-~pY9(hRioQ;Q(qZ=LKZk}Z;CAo{LYz?SGH^j{StRi~V$|SD#yl3F|y#m72-62<mHl+FSO%m}fh5lvo7<5{<z^1<$_*QQ-G3}TG'
    'bw$R&)G!0++GT^sLAyi;Zt=+VZwX{YngsuV{0HGrvt>L{)qJ$)j2wFG*GjpyIs?rbD<s9rByT%1$h5~wWN*SoV)@qwC@y-8r7KsG'
    'KkJuZ!GHiJ6iGVOtlk4#9@K)2{VDikN(wL^&4Zsy%i%Tu_{Il2lbdIiF6GP=Z4+;MrbG=+M$EM!ni?OB7A|<}hp!gOwDgxB2Qtg5'
    'kZ4*udG$64UsF=Wv2ww%Hk88N8-*k*PmRdFi6+~W;)%g^4>+UX8hF-Z0&V+fdz;4{Y@xZiNGowCW$mjd{;DFw4&Na}$6FL>?KW3@'
    '<842gIc+IS%+$rx2NX$8YcbCMCctVJ_S073|J~rRE_thJNvtKCfRte^w0OoQM!cQGX@53OANuLAVx*G&rCx*6S7gc6`klg9Wp1D@'
    '*(ss3$wO#iggzs!mdoVG6v5&(vQYQvd7S#9RCIDg3p(9&hn<lwP;NgPzF++YRKA!=ZZ{ppoUF5eyJ85JIMm_8=HL0Jn(qqi8ba6='
    '=aaaFH*$Hg&GFR9W;3+R@dC<!RZKgtGQ<aVE`w9Pn8CqrBQlfgiu+A>!7$rwaL()qkeTy?j#_*N=T4^JTdx>6)t&<7dtE`|_gcXF'
    '^~LUuX*B<XA75bpcT8xkVaz;E3#N2h0;rNVXQ{%l6KF%2nAx{_CiYsgmzdv?hdq|MV0Ez-_U^DJ{@;pFY|jWO3-g6FuZ+lE>!Xlr'
    '+D@M238BmIVn}aQZcNWDWj%{{(R}duI^G`@b;`_Ql=-?+pWbM^oId^Cna<5n!qpY##Hi=L%o7csee7v45xkFRxW-}YJ`=FR@CeCy'
    'A_t@PzNTD9s<E-YKQMa6fj)vS<nyxf#sTQj+;r?$)AS8*x%m|pyq$d|;^w#3)apYSRO?AgdUKN@_FvHt%qmntZl4k<I{y^C_@NA2'
    'x-%hLaE<<>m5e7mV&I=2eEd-K9``S~f}$2rfnKF!D5AF1zSfCmIU7C`6tIc7*kvYF8>z}D*-FxRKZlsrFpZu!O%4awNrH*=c;K~W'
    'G4b3~gx2!!fT}C*@SdavPyhwEMt%~I49JDqY%R#JpYyu4SHg?4rHKru(q5UiV7+TK7idc=@Iri2xW}3j#OD@;)8`UvP>RGPJm%5M'
    '98I{0lIImM2}{<Z-e2*s_HHel6MY4FhOa06;oY>ZO%nYSuL4smWdK|A0{Fd_!O!kI1KMNNjom3pjzB9=U~s^X>-yGRwC7H~_%6`p'
    'z`OgAcWE9adTtMH)z{NYHQ3-{wF>G=yZ{zoSAm;jUZcOtML7PGD`@Xr1m0Sh!3Zv7YCBiLnl+LzILZ$mx$4`vSlO<5f#V~=)Uv0X'
    'V<T5Y;P5r^I?oj9wsko(TeF$k>qYZ|?QfxdpMpfjk<+NZtEQnVrz**luZRiJ+)c;l3xRICAN|lsg8ZRa@CeC=ssC0JvjITf_xjmS'
    'IGVDqRrRqAW}X&S>M>j!txn!P=Y`_2^Q)PCPv<kYsHMovI05}Vcm`Enh@s!iw`Rx&c@nK^OwOsc(3dWML{;emX6}6r@@`oreQ16$'
    'd>5@o=Ks?sC7RjxZ6^X)<>zj)?^sXg#2yuMv$t>O6e%2I3cYif{&P-@iFO6Gd0#!+)vb+NM2;YB(;ND4-CX=z?HKWX_K;pSl7nt9'
    'olU}HrNQ0>jc}^hU2sYMAN}xTIrzIHyYXE|K(k-y2SMAAp6Dsn#P!}<&Rz0JkuhHMj?pxUWiEIRF?W}xp>0dVXn)-)S|)ag9y_xY'
    'f4R7v=yJ}{MLW67KOZmLKCcm1b*}-BUnIktStE>wa~y3y?Sb7>&s4`-m!eswZO1vnZW*rbvfCn6%h#f@Pdey|^D+icNunceWYO$@'
    '3G}{*I%;2gD6-R9hSj}l&{9Djl)RY?j&}Y6U+&C@`wY90nh%95-~GjZ=j<Sf8+#hsvlW{@eEHIx*4E2*v)2*%K#s`i`aa5Ku!EXy'
    'oW$HRJc`aWE@8TI9y2R+H>3P}ov7E*5PK9}1@GPzgQa^uqD3iT;9tROu=@Q0ka#5(zf%(6*=waqsja%*io8z_1&8i99=dRzy$yV3'
    'pSY*My~Y=F6E>8KIf22vi;pfdTW@+Zzc$IBz9D^)_tYt%_uv4^Cfjl6bO~T0nMr)6pM}>R?SYnCtZ;8(09-$kPol?TpjwlBgE%$4'
    'X+hvz7ANnCP`lu(aNK=9cV>9Kc<H$ms@viT_4WI1aYbQ`s3fw2VP&O>J)LKvTT3PIyVR9v{sad}$OMv7W(Rb=U<wysUIVVL+7FCg'
    '#FGOb!$4Hj1KV_!e24518%JQ9#a?+-PcR;B#O-J@;C;#}7E_!y-U_NvJmP7KhAur7-_X;fPDN!?Th<(<zxFnxf-yNpxY`v|ZR{Zz'
    'PB&re+tZ<Fy#&>0$%O|t?ZMWp?)pa@=_Ui=Y)7BXp2FVAeuDj1o(nZ%)y0+{45*-lH@vg_P)1QMgz~k1%-itWl2UEWK=S>D^wdgQ'
    'y0LW@nz7~}$ZX9btxrA4jJz`N$!h_6X`BUC6;t$GH#Zx%f%*1xqrW+*Odf7BpD)FZHvcMg^HLB`TP!1f&^<1mn=ywud4)>_kF<!t'
    'qp3_uX9$yT<BTLDCW9%n?NH#*1KRXsB<;2F81WS6kZXA?=yiPu+W4XXM+7gbbF7SST=7w*sok)md1B99_Mh-x4pG_637Oc<Yq^`l'
    '+p;8{`ZztEnP=t5>>a&9<*zPbmb$M+^=(21Ol&}R)eg~H>@)H1aV?S`e-O{BJOlo;Dbt~pF19`P!1hu@mP3I>j-%hXXDqj#G{J(G'
    'VVunM=A3=Knc_^pD?HU7R!s7O?@V1uE^qV6BxXjk9&=51I}L}s=&foZ@w%c2RCj(7i1Hr;u}-06U5*S{R`DBTUty6Ei3jy)b}3(C'
    'BDu-#7A^28k>q$?C=|5SEELVVB*(pH(<oke?+H)sT_|(ebpvyc^@z#=JH)v+)#z_;uF_h{xm4`VF51IqHMsDM3yx2bBj1a65aT2t'
    '@HO%c?o)EIJ$d1m{hM!h9WIZTILJFL6Xdd3oQ^d`!mu|VL{WKpyho9e%mzDqX4j>5-n_Sc%+lPm;=Df`YFuI!dNRWjh5DDG_hXM4'
    '<A7+)H93VgSNp>#b}1U3Bn3@2In}$p?{5@XCh#lyKUh0uWP~~&j0BY)n!Nl4?V?bLJ;D=9-f_RByb~WjSi#etyPOGndWxzwEEDC2'
    '96=6x51DNPub7=v{$t5gT}UZwHfWM^g(H6IIP1d?aH#KJZTXtydI>{f&#`K18b}Imx)Aq@{c@oJJKw^E>ucc2d2x7_xM0CXu3qzX'
    '-h*&Q?yt;xs%*9-DjSSoSb9#hws#)w>Db6?pD77m`)oo{p9Dbl!6(cL55-eX49%%>^|rhDYAZk3Po-&$wUM3tbBi$albUeoco27J'
    'ZLz5PL=q1_o=2_j{=uWOLa9xKdQ6(>Aj2<iWpeyy(bIR$r^^H#^s;q4>XdH={cKYxm>e^Xy^8g~o1aT;W-A!mv(wTX?o_>O;<<S{'
    'b{HIE&#9>va{R_Q=KDf9_TvMb-EZ5(vt_HqW!sl9VUHeACfhhnt)>sXmD@rUacgOV&<Z4XyoEa1@QCMK>4!PZ!wfW@PabbvT$gCJ'
    'rg44Itww`~&5mv}HVSTU&0rfhd}Vh|Y!toUHOLK39Ta&tT@kN6a!ItkW+{`j?H%t^jy+oG5KbkI{-9dt1v3pQfZkQvPOmhOMW-qn'
    'grWXlm_tX$@vJPa)8W`RWTsO)yt7Ulb9R-%#Qj-#k$Dr2-WP!V(&KT#N@aR)l?sp(nt+{B9n?f=23q7@NQEC>%~)@hr*G9wL5A9y'
    '%pDgqr1nCCY5n2Ev%D0}Wbr%1$5z@n^_NY+>(_3R(k@TH%RNmV-z))#=hXuJ$7?`CM>>er(nsndC46R=DLy>>A8te(qivp)G6Sn9'
    'YQR$pN$%FA>whLt_j_m17jzXVnU6cfn=(VGuN%+uTqbFw?PGRM8&{u&tNv?KlU^!1{oas|Ay6ac)-~A0J`x|yxsUv{UV;lfkHFcj'
    'jzI9#2#XgKQ@;mGnb?1t^vqTRG#A;Sg!>0kW=lO&X#apRuU16KeZR%X%ZyfZPJohv5g2%h)narwkWA(plac5c*zc$S3+3P9*V>7|'
    '(@d7+OP6EIAs)_|d>cF%6Hpr2Wwgx4A@nz^6kS|fMdxdl(vLn_)AzbO#3mLrohI!^|FOHrJ74RKtoWnQ%5e-Hy?cRpMqdHj;Tu>#'
    'Ef}8H4};q`xRXiBv*45>RXAPU4C(||&|2snvsd{J9aEWsqjo)`8#Fa3&nNm|0%%fP6?Je~{-yYn>`Gen{<V1B#S$Rb*a5%DOT$v#'
    '0djeDAsqOq+(OjTNwVra(BJnD^z!A&y@#vFubz1%B>w{@?~~Eg{nPMJ>OFA4LK5)D%aE;w6V{6(jCr0hwl!T$^+w8Lr<buJdT|aD'
    'CanQdM2#?d+V=mvRFOjoS@5*lLh|}}Jn6~X43}3;ZP9o$o!lK=NQ4#($d}k9u<DZrkUefn7_KsX@61!6**^+e_@01eYzl7w<@1>1'
    'O8A>j8doM+1}*<_hz@L61!rev;{^eV1k2ju&sEVd|M@v0R${?My$0y9cpN`2QEL&@cR}X&UF@B12Bj;ngTBe9vH03)y49!#PhL|2'
    'cD?8Tiq*<6CZ&gd^Wz9-S+50^y5uy<p1l+E9@diSbGymj^glS|L@Sy25=VAyzkoG<5;&GK0k`dy0;fviNzS$j0QFY^L-icIz2YER'
    'G2IG1ecpjG-wab_M_Rx%>M2_H`wrR@7ADO5n8bWI{foYLU@qJ{&z5XJ4x~3MnJiNegA4uo$TZPGaMsF-D26<vyRB55f;=xmC8c^?'
    'ti>fVF-9O0S`f+e-6-qf9m?+9Rh+Ivk@Yr0+&GE>9euVrcB7_vA9oQmbN@o{cKsU^8?V(et?&?DF}|K0-zei`@6(9y%O_y>86WY*'
    '%a>5=dlB5VN}s%1p9ALIYC+rpZMdX&J-MxBM*diR!k~9Aj>w;m+pft1))QaW@wsn#`(AHn{t2>aDUY9M@1cjJ>y{bWz2*TN&z=oW'
    '++U7twdcWP%^H$7VuwB#z9Z{e7SemhFOZf>7Tnx2fNs9DfbXYC!em=MlNP=SFARwRA9f_*{R5dzsgajB&!5hroR8{Z?})vOMSK}*'
    '=xZk~RfX`L`+K0GZAMC*hw-MR*Fe;rRNUYR;VJ!kXgc{0I6N%ZvT~a}jF!Cs=G$b!@cw@K`4L5UV#pgO=GNh7BaM#Q|C&V_4@$%h'
    '2?N5!*?UlK;s=~($R!^`gW&TSY2aam8j1dwOg7w8gQ!IUo{yVBw%Jo;SI=A6_0%604OXBTaS32`Fu^6&2)>-U7ao1Yfd=aX>5{k!'
    '*1_x;E`76&vvGYo&E}_2Ov_W+-%tT3_FaW9-xJK<um(8D3UPgt6KvaJPLR%VV&#EBLPICY-e^pG4?4jQ7jF@BhtFjCj5uQ55&$-L'
    't7G{yhQP=CXEVQ2U39h8Ui@TwB2_Bd%gc-ELtEY1SjRvI=H9gcu98#f1<xMijiL~^)5D#t^1P1|hqn>M=q6a0{}eO|D{<^CM|9L8'
    '5T4D0xD}ixpI!}<1ce_!*#<f=+hhf8Eo->zHkOMWP3|*);1FG>upj+Se1(5;juYqJhr}dYMCV;?BsJe=(uS9N@Pg}oWH=}n+}cw`'
    'WR9_5+T2{67dQtfD*eV~$EO1KDL;X(MFq^b*vNn2JBhnnDo~8VLg`sgCD154lX~kA3N9orLc8{-6MB9zc_3Z{ZY`NdQs+y7aw|um'
    'd2bTjq+AH7rDtFzP<6WPVMc0qFd*XGX<)af7<(KDBkv?1k_hFk4uc^^Z2hwLg2Z_tyl+sB`u6hzBNsW7qMt{ik@<F5(OS91)bcFe'
    'm~odb+q#Rqf3*zkOKk(kzFLuAIRiL<Z6~qo%m*8SOi0e*P&grZm}D2HqvbCbk%`3~{4?-_z^nfkr!C8inI#=4-lIB+QG9X%U3!;_'
    'pqeqRDSk)1W;u}|=~)2J`hqXSBU-w99-NxOM?dBGP+n##X^VdhJ}LB59rLq^k<J=u9r_ULQeFp{E?LLe;Zy9iQ^(n1AE4+-W(uVf'
    'Va-UKeoyUN@d_OZZKT#^ucIeB#KO6%o5{+c3a~nmFk;XJ^v@lFohcT?)lGwZQ1}Xx>W$&z>#y;lq4&UOvIsxsJi)Z|<ff(5uL+zD'
    '+SvC5!`vq4V)2d5=NR)RHZ*$}p&Q9jXqxvNFlet2KjiKpDyQ|}fJ+AMr9I(Z)t5kHTPt3rtw+0y>v3txQ~ay<6g2Z2L8T3isK#jw'
    'SnBrM1)OtXbrorIUb#kdy{jCVxeqo|YUlkZ?<{jvbvz#J^cxn(Xv<))vkByp`E<C{QU{0p+74cHEP_3m3#r=!EyRQ8OALn!$*y!W'
    '^5tm?oLQ7i*hjO;LEeRisQshO*+E_c&*2cU&kQpvkVqm;Cnx&P{hdhmZ34Z)Q2}c;Nx%>9g2~q7e$0!*SFqIcV^Gz*9mLk{6bDo}'
    '5S7-iSVodYA?7c^)@N<l<<m`aETIGLFi)|c;;zC9&**6W@k(3VeWjN7An>gCZtiqyOQ$m<+cldWeyEPU*I=wyc^r%-{lW0sXIghn'
    'Bfj90Ns>NJW5Bo$W+#LYkzo_Qy8Z)@KTPAfwd!OoeUq90Cb2Q#=ZmIlN|NJ#4e>6HK+1pBPw_70sq{rJWx8=i936J{4?1vHA3eKQ'
    '4*oo!Po}6#fn$-$I3Ur3{K;vdlLF(gMsO>FTUSBpFduSW;s+guQb<Q}EB*8O1N+xGvsfi-A_d|i1KxM~r0~&~&%BJ~r%+0J0XndJ'
    'D){I?(`!ry&@`(wddbUUG>AG1r)6G(myQOaut$z?nyUiX|B3^yORvBO799Y;*A;^FJ4yJ*Bu6@H(m-QU!#&55Z|VX|-FR;Ebb0O!'
    'uTb7CD>+8xb`)aA%TY0Hnz%hhmNE)c#qH`#>3i=_f(xtUV9^V097SwFqBBC%UOEFs-MNG_Egtx7wt|W(4?yt(ODOv<%if>zWa;m|'
    '$qws~7QLyd73s(S5nr3gqIOPdpe9}WNPXPqNsV<Py65dMV{}P^(UXf~WUAVrR{Jg>al!-0Z2t=^I<Mosd8_I8aAz|0ZW@t#?*(1+'
    'V`1f{oW{v1?B?!OPX!yle&f712;pw}E=k!fyvW%vB`-b*JeZC3<!I2_f-X7!8og+Dpx?+jQ8EklVauEu@QMTnP<N)`-TZC%)O=MO'
    ')2NM?yon?IuX%9S-?=cYs<|<xF|v6f5D0c2F%Yb5O5>jPSj?UAA&x00hbgPac1);o0;ftRf$sNRj-i$=D7&hHO>C!uqc9V?{t2c}'
    '=NsdecnxUOWscW+i^!3yjW{UI6RhZahvmOD+dH}*Wp(Vk!Pb%L;wWn|+?<^<ysA_7%+ZIcv|iOIMrYA5b1iNO{kT#Bi}_`A+iWX*'
    'zswkjmdC-o7kXf;T`<%1&lp^WQFsX#;A!s)NqL3`n7OGA)t?EnpW-lu)mv!DRywwuGkG>8YLcDBUE5X8JJL4|1!rBPv}E(q53@b='
    'dKiuT`f1cTe~{TZG6nxGe2i{6RuUbZB<x($0_GXBNMvLMt@B)i_`h+ZB)#Sm*-x7r?<EX04H|n13XBujDhp+}H|uV3!_zi1+b({l'
    'bb%oy=UYS{tT5podH;aI!H_PSbs9Zp`C_qtJLtX=hliPL`nk_0@LsM7>w{wO-r_MfQrAFsNn-39b+}>hHoK`#Wm+@Kpi+=<K$?@D'
    'T*5u=JA-GlF^9L7ZN}Tu_K|tqG0M|R*GAqGLE_o_7UQ)MYp7|8`CzmCU%F&l8cA|HL!yL*Fn-Yq-n`u}@aDxSa7Oh);yXXoPW|<D'
    'N1bMi=4(DvxYJiiiH=Si;~d_n$rRUQGFjWE(VA1Txq9=yhzqv)GU-yW;-OSe+P~TWP+L#aE;1!ZF2|ef*nf<yYh=Tl1*foy-+E9i'
    'a)Vcdw~=GFWyA5HJN%aiU7M=s6bcSW7YTkyK<<_~zP#}#V%{uIG4D>u32{y65?Z^zjgj*E!pro@;$3^#f}ZAlr!KCL74!Xi>E558'
    ';4F?2={#skXqQwZA8texpS9A3n@sII{~9}<J${YPy0DsaFVc#gpZHf;c_C1IW?)SG@lhu)*dl;A$I@WhinsDqKh#j=%TCbzs-@_4'
    'W)hm}ZGhINt^(FQr{UefXc96ajW?Ka@S?7CWLB~cZK!IqjdJvNNPh6zq4;PZ>lObYJMEgc=xo$9@#hV_qH1kN#xpTZw0z}Mq?W@M'
    'yCnotMscF%j*4CMT@Zve?%#>lwJQVj?df!U;wI8nI|T;o_!3!s9jw|?&K%IZQcneV@*hoH;qO#A<iIPkVuecE{Fk9z!8y0-;@f@S'
    'c&a@{)Ln;CUYg9P*p`dAQaOdxr;~y7)Wc!)Z-=cY<x>Xp<4`+T{qh&S?U}=zG_fHP&j;v~<+G5(smTrevh(~Q?c%1xtGt`PFLxD;'
    '<eD_kS+_{E`BEjXm2;50_i-wtshmsAPAL{PD8(}Q$C|17w2NF%7k#|X-UsEs4&!>OI^*njCct#H09yB)z%qaD;yVEvP-XdKyN|Hh'
    'VY@=Hqg#LqyJf05M{ctO$F@LMH2PadEd9b!{I+F3r8F&>QYrn+1T8bB?YMH(>w;#%_mVjDvg#4z`$j}d6y>1s$@yqWnic%8q#d-l'
    '%HWl}4iH=&ZL4an?I1t$#9><fq~>7N)okT?aYDVI`y6=rn`rL$?c#(V`jkc39EM%fBetlXOb`2A6<@yunAee6=wkK*YL3T7dQZ6l'
    '3ecGjW~KjQ?we;pb6)}0y7mop%|2Eyx#n-9QB)QG1zVRLKBCD%AM`lC4E}2bI@%(6<CUT<Pfv=EsLL{B@i%coZz6@R_)re3bQ%9t'
    'A<|xvMDgaeQCF;+k@Bx&bYFHkIK%RUJF>d4gOxHING-Jq%I4YsJowGdELNNKVW~wE%1mb)C`$<!3}uTJeOD9}@4g~h>Eg!mtNy_&'
    '+jWyW>aK)-x{OjfcI&B$<&gGn5Yx}c<mib0wV<HY5?wu?gqID~fQRE^AaW|HD{<c3$nV#6n3VFtUP<LX`=Vj0FnWuosP<XEsOo&X'
    '=s;&P@6IzH#^lImsz^{oEmSh5YULZLbI<Qn!53X<>)L$U;_O9qc(WGWqJ>cG28;|Ys6pADM$|K@pw8v$>PD_cE<a_@3|5TxJV&q5'
    'Nu14@0^wo<BD`>}f?K`KPXwOG^TuNNV#_6_%zfT;wDXH1&%ERa8Vb5Yz5hz+iQ{~Fma7R$X)CA479IwlZ^h%JNlV~MUXIPEZmxY~'
    'YKr|#9=j=IbETmBekR-KMFZ#2%5v_V^~2m-@4kr+j(*`Sv~3bw>g{H#dk-<6bUo<CwtQx`ULO_J7DUZ?5z9!5Yiad$CiMBfb4>0F'
    'C+yn&7o-R9obI1^K`uF7fzdOPaCc!joUtVhf5~abCb~Z0h<7}2s#uQjngw`NMnDJGT%fe1i|EQTA1Jk$FlNdIY5L3yWm;<KHRjPN'
    'h(?8S)ZVaFqDX%yM)j&D^*wy9(+-s{uxscJF`#MyNBu0}Jt_qH76>$d@y4tlnYi!YdV2S{`9SFlLfv!)(|0);S*-lU%pY^7uK50B'
    'j+*JATmwQaR0njyny+H#L@UmpU><dhJ0bpZVlG<v$lfV+RSB%?v4K7+Q=GagGw?a3spO-3DM<GZ03F|x=@NH6;{9$XXni~%n4VyR'
    '^y8AWl?%lz?mtXjG?+}cIW9(i1t-wD(Wz97QZH4p%MfW;xlwXU=FzE((_wDX5L`cO-||;JfqXy)gncgtmSX`nJ2VN}1+K*hyDXv3'
    'qaNh<#0gJb(~s3ll<Diem9$O4aa47_g<f>(JY9XciS7WCQOr&~#_fSV4gV$~Yb#}n`LYkSj!(d<mE*8y&IuwfbsG58Pe8*w7I`u!'
    'nCOdb;NWUsGR&_77qKOzH+C}Z`diS1ggM}oN__15b7bBbLeH*K1O=ga=<-fWAV^L_9aekMsULbwYv4toKYA0ck+OrAbM6z)seHJ('
    'L$l?6%v?BIZ3I6G8o*g0tDq>rh?MSHLZtp(2ip|tk@~saIM=fe1Zv6Rq`CprpJ9m&iqF##7Pff)rK@z1r8f9@wNNx~PAbzVArBN<'
    'Yv6E)I@)%onG}P)(CcUt6gI}dC2oGir$@!fEvOdg;+15_NGRk;%!X;}Qo-BEnPmLC6VKK|0rDOXfdi*=aP-UhVEoo7lea<}SiV2Y'
    'RrA$Ge>F4dI}+RB(1u97J5i6!vYn3Nu5Kiv)7N2_{V!~m7){cQe94+9>6Q`aaiaJj2k)HH0~B7#K$U6N!R4U|W`k`#_FvtBx4CTu'
    'Uj0%~vnv_b#Ge(W`Pee&A)k&IIS#nn`TsFg6SO(J2wu2`i1Jo{GUwn&G%Z2RsW~B!qz)?Jc^ebSswg3z*&L2_sxrVTy)-2M`xAA~'
    'ItUC0nt(lWXECW(1{a@RMN>pYoH&IzYP9SZ@@cap74vl9K@C$Ff58U^EOLPMN(03CQv*F|rv>rM?8G;&8nnz<m<3yNe^dLGn?to)'
    'UF<ckM~0HOfpM-fmQZydY||M~^y?Pbcq#?#@~viN1}pO<FPTvPN?rcbbdz>tPj?!UW5B5UT#__6$>}#&fX_|6jUOtl1e>fT(<%B5'
    'a7Ed4sAiOb#iEyV#Uo3|{t^sTHt4{Tipk`I#w2hZoTGQ_5Yo3bS2k-*eJpmC0hC`IM$tX}bmg@tFgE7{*d8(ri{?HCKNH-s{`Oel'
    'Hn$UwKPseqfAkP7zegx?M?KtnMV*9Cn}H7(8W6*HHS*2-CQ@ssz=!ZdxWYXFPhosnN-d3oo9mSr4`2e`rhTUNY_F!<Wd%^)v<#NT'
    ')&ld{n#40Q4yVef5}8Zt;6R5b%z2hbSehK7yi3|?>Kjwo@YR9DROFBrwPA4YyfXRM^aSKbKES)p!kZ)V3%Efye0T>Yr*ak-`_g|('
    'hC%zVKAaJ~8wwB11V=Pq;^E6S#M9B2R9(^}mlo=isAay;;uS+i45COz{2O$HRfM(9{{~Nv^}^Xz8f2&IPIBN<4Ja1tva_i|u1|{%'
    '_xFaqv;_YiWwp4L4%)O7m3a-4PrT<Kf74TZDkzG&I&U*P{=$L`xFkU39SZP@zdgOV%9|`_d6PXW+epOEUh-wP2h29=1ldD!)RnZ0'
    'v_+i00JGMKK<zYfbqb_n-`?gad{D<eF)lc3u?yjeSK`5g$@pN08Lcjr1?^_Ik_+}-pkrDtnY_0FTIy;+mkZOOweAF+MP|cA7v6!I'
    'gYl$JV~|J&G~%oJ+nahDodkU=0!3$M>j>R;_fTO?y0|k#9z0xn1GC&y$f0+)$P;-6yH8Jsg>x<FHBJxl@4X-4>8ty2nP)BZ=(d3O'
    'zjS~Q)jl*YSC>dT-o?9b7ve6<OK|S_0>{xfIZ?#59X#cf1f;?|qaI9GVeU)B;hIPzeEdivvAtPLW>(vwsu@yHQecbzSbPv0gpV@v'
    'x31zx$*DvYYddvll!3DcPGW-_Enu7JUofJ#7Iq&VAsOoi`J)*zg2H@zb_X3S4qiPWPNCDNIE{4PrBm-vZ^kIfKds)fjdK7S#-7GL'
    'QA^>JXbDiiSc6y&UIzEuWTD2H+vIB6boBN8WO%daJDBo22i{83#(rN{lJ5O?93Gd-a%x{*5}xd4QD&j(yj$PWDI2RZblJHM6u;&n'
    '3fuI9G^ogt9|>dl?bT;s&Z()`B`B7xX%LA!4eLnYzB>FqI}U$%kVe;Z*%I~LnIy*gA#-4NID9_#*+D5Ig#G07F2OxFO|kQ|GRn`_'
    'g~5+ws1@3m=%J5n#IiVzp4ht*-D?|&!~T8r@hEM?{q%-zG+zMoO{K|ZmzT5#_JXu>G~}CZ1yj_20lv!s-I8Yo#(F>Ut8y{~H362K'
    'P?rE+k()G=tGI;u7}H4c-<8nwigM{gyS;GE8Y^7?Wj<NHKp9$E*aD{T0`UKJ88G`gaObAuc=u*Gd}Yc$?BaEptn+BViPxS2p-Cc&'
    'S#*d`{Hz4$FK~tC`#ePNHSYb70`vao^85cdDnyFNCL~ezc#Z2i=cuHCN-7C$746cNLXr_0WM@`VlJ$CdUDr8>v`L{<MpD}KE~T`T'
    '@8|m;Ja3O*?)UqXF`Q=455KyX_Z?q>jZK_!lM)0c?q(C;Pi1ItpDjHbphbR;&LiEPC#ivgGWbwbL{~&xp#8J5QS!qa;%9z|#w#B|'
    'Mk;6N;;8M;&o#q@6Kax#f0L&%j~kVF*%t$#W4Rd*)0N?ycca1Wxq4W2(KcwRTaB#MRmkJAJ~F%E1dS&4^jKaL^t~e^ugDkpdF>`>'
    '7$QU?4{bz(S=}h^b_EJKs#h82Hm!Qnt2x3FU%-4QEa&w6WX#q{R{W#$m7GP8F;G(0B!>U(AS;G7lFwStV0TFl$dt{2H$#sg{k>lS'
    'RqMotL#xp``7)U5n*?X>zX`QF4A3)mcdRvWtW$z*rSq`;8a1~072ItvA3oHzhw1LN#u{?t!S!`p!5O!&`1`i&phtF&XdAFdxn>-+'
    '?@@-|O{O9JmKnJ6@GdfT!YVLKU`gc*R?~t1HWL*l5gDo)k>T(DIr(W%5cG{Glx{sgh1sa7EPiqfv1cVWvBP=~@bQ-(X)jK~{|cG`'
    'xugqY>u-V-g`KpzJ|88RoZ}hwap*8CCfW;+L#<O`q%`FUIX$!+wmB~&Wtkdq<}}5sjsM07azD(JY<4{(Ub$tu_>kzPxZEa#FAnhs'
    'O;M^?QgRziiqQgg-aM`h*bk;HN+WkWe?W&Dh%{-(fek;K*xLC<@PW1!UB|s91AG3!Y@ZVNNkxy&5jHq=yp9yK9la*BR8W(B-hW26'
    's6mwv>dj*F<j?Q{bp}|W@eV)wLNb<IHpb^em9UpM2OLakL@)1Og)jG<f@dI0V`O?%7OsI@1j|wLSWWt}z#B<c#?pOZO_kQGy(MAR'
    'ucQl1pg2^wSXAAt!3KV&qP32tY^d@vaYFn}u&k_+d2;D1KDVxeHM!Qx%YY4<xkDShGV+ES&NhPYb6yhDA_xzu-+<oCWIA@389MO9'
    'j!x~Rl>xq+B))!e(nY>&gqa7Xh|5}ri$9H6%P*{t;CEGbG8$DU*gozb=XEQJ(7wkYsNDjteYFN|_9;XzrY)>lf(A^z+X8KF_2UVt'
    'x6#NtO%km%1P5-lK%-aGY4V3Xg3bvih4mXeM7lO5;;kQ6Fb2b{_}vdp@C}Vtc8-<`xbZfRdwtWIROLqkzg{2M-%$s=0t(P}{s?TF'
    'pvxx}+Jh8>XZS|)Tj<x6No^zB;E$hY06V3uG9klD(yla98h%p0#&MiT{H--q6sA_pHHT~B%<8vnu)-<)$lnH-HwS^#o)|D~_B|PO'
    'yb6Q`f5Eon73f>&MPhm}g!~y$Kqy@s^tD-{lMZd<TXijQK6b@vaFl~U)pnaut0`N0SejoWbW!2VCrx0lIu5cOFEho76&Jw~p%wd0'
    '=`tT!JseMV4ZyE`qT${Z8AP>rD=fWk&B~_Ok`<q0;M)iDVb_I6aE*rx5i1`f6%O@|f9k_s$ZJM$IwDE911Qwo21BwX4Uycxz&VWi'
    'z&KI$SVjDKZidXpaV{uW_?ih<Ur)-mszb+%`DBuxJ_%wIsh4^J5;7T-i&KOSTNJsSsdMS~8bB|VRaLCj|685$Mp+QMYohG>wQiBa'
    '(v#A2{cBl=ogRDx6@$#>PVD=+Q~6~^lNqB@OW9cWL*QJ!1z7{S@shGU@ZridnyI%PiP~Lgp{oUHUfxSmij=8^(^673az};x(c#q_'
    ')aO*M{G1>?v-5*g6t-OK9FWS~G^pc}msfMlh7@K_7K`<VX5zmMznJxt#^T){%JKVaI+zzZh<~RKF{WKZsIg!Po%nk;$`0sY4+XT6'
    'Wn13h-n31QSMG>i9%>G+x>3f8vKPsVyrV|Rx>uj%EMFgCMBff_#aq|2*9xC7ljcm|E*=~X6bjPts>8ncsLmZ6%4pz#N$NyC^&$#?'
    'c7m=vW(%kICK3C0xnS|Ed-#X*><Xip)~a7ti>sF@Y;^hda$?QCGlk+6CL*S;Xe;+(t|#B#T*zdP^T0#zY@|{8Bd~?(d+yE*1-w@#'
    '250n71H*hJ_+a`dayNJz60Cj*4*8g%<bxN9XwODI;KppnPil9ZC!g_h@y<FSdEA{PxO+TN)@*-V96o=9Y^m)C)};R|6KJQ!nPi-0'
    'e1E)QzHYw3>Y;_$hcm(@p^Lyu?WH(iK|5JxI0#>!-AS^9+NkkIG<)OA2(YScpnTf2q^i40LDlav6(suW&q;DDmefpZnIIeXIGIzf'
    '`6YgLDVAM3`~~+b=Bdzodc5qyR2lCsYh{U!8OfP)1(!vc<Bjv@kuC*!X!7(t%|7EoPx)n$CZ%Ci+i1Wc&_3IFj?p%kHEyp2)`_m7'
    '+U^L^-Cx&bZ*1+EL?1<_<=}q)(ui=`4m=4TiWdRTzt;SOFTa_u!3XhFmFd`6B^6J+cm!LI>c_9ni0MA?A1FvOC4n<K$f;@74kleQ'
    'ojZEuTuNq!NygoD7FPWYtVtLWiT%9nm{QemV*gtUc)jj1?5@~UE_=*4a8_55Rcn93Z|Drd$8Kwa8wwA2&dVLI7L10w=gr3Se>K$L'
    'Jd*y~E+Hq5RF^C5a;j>Lxn1S^X|(VbG!gv^$rPS-3E|$`GqOJiCo?t=4A{c5Kz3lcJ7e)BpI!gx9~ZDDnICO%9cMnI?8jlX{3PiF'
    'GS~SisFVC4mvd&L^dJ3XI8vf>=Gr<~c3gE*d?#>jN_g)Q<e*yp^!W|RRg=`3ulw@FOZu*eLuv!XC9@WDTc5D(#y^Y2CSRYiy@#sV'
    '-t5)je(`UX0UPn$J12nCqMb0>aSzl!SxMZsjYj*Q*5LOclgn?L_E-L@FLJU987H}@t1JrdIbY+J>mlo~(PyeZ^oqlD2ROgcx@?{G'
    '9kxp#V<Q(F;`M$$7tf8H4pQdWgDZj@yye~!-pq0}>k{Av-vmFxz79eZ<C+CWrot<S5;Q6gFAJ-hHz`3-zi^{dUgtQGzU~y+q{3EF'
    'RAZ*>l4z5-bnvarM!A!-ig)6}<=29Uu#Ymv_bl%Dk<CUQ{e*|c{01O)B{%if9_&^Y2jI;@vir6#O%HOmciR)<<X2td)ZGzNRlLbk'
    'ns}v9usuIml&`KT``MH)^9X(_3<3IF+q5p3Wwtg?(=u4T-vy*BJI8Ok+{Nx&v>ji2y^Oo?FdJm7ej_3ggkN_?g{;qgO@tn-Yo~TM'
    '<>%I;glbBT@5w{nzVT$^zBV%6(+fHqMna>)2q1Yn8!mO&iQh(?=l6^_4`!Y*0wc56vKnt3!0aXiKF-Dz*cmy2H`-RLY%rEvLGLqW'
    't|Io=PFq)K{}mPPX{C;SA7P@nh`PIE!r<^mI7aMEz+fUdvO5;HJ)245+oFKY*CI9!pTcJ!T48x*0k0Av#QXb}vo|b_@ZL%XESsUj'
    'ztjt1_MUmjy}vh>_phFf7tVBcJz}4V4pxjt^N^;iVtOLUpQA<1j>khL7QoprfATwbOhzfHW<*6}DOr=}3k{64!M~~UTvW|O_R-@G'
    'e%sO*uuFUzScFvw9i`Q*YAp+H4vS@ryH|i&lTy&Pm}f|kW?x&{n?diN(Wm!>QRu|GK72k`4Rs6kq0edoJ<uM(4&UGopImrDJnsjC'
    'Fvmh1Fk*leus3n6RV_A5zlf`S@9~2p$Mfx}BXBS+z~jb>+3)+~@z?f2^!?pe<hL)5Cj3i;_7U=~iI#(8qw`AI8>2<JmJqaWMGR4X'
    'W<z&Ra0I5dPjL6DC1m0+3AuaaA6ES*PmZl=!~>TUNX)+RaLtWz@O|bsY@gxHk4=%nh3)szW4%Ds9)62@97{o0tMzMNSK2_u&Mvb1'
    '3Wh^^LG)gN3fiFIkA^O!!s}M&F*h|A<{6xTd3{yzoVFF*Tl^cm4N-=DhsTrK_3mV<nF;)+T`n8fAI;xB@Ee%BpGRL$7~vL`I@*5F'
    '7RAjfNBaU+qm_64P-fBa+DC!9bgr8ZGD$v)s*b24E53qAo#p8!i)P|t;7mzP8u@)oM$YH4P|mm>)DBL7r(){G&x);Z(&sbagGMCs'
    '5Y8m*QEMu>t^!A$*QI^=uaNWjQ*cD8FH%}&j1HFmhaw|XYCoGs;M0E5B<hC<-Lx=dUBCK64e2TPM)f*bZtnzRUv`ot(`%%3QB#e='
    'X-7V}tsVqC&4<(Pa0tE6NA(|L(bVqC)U?x_2CO}T(;tkl?dh3|ro5jAeG+4-Od*DZF4_aVo?1hTB}-u5oV$2yLORj;?gJ&s;s0Z='
    'n2g(a6ECu@6RrHPneATs6Mu1Wpx(0K$ePnZ_gG8h^tBzjXFa8R-<$!P?oC18rd)yl9@w~g99w}F8;i-}2t_Jsy-#d|rEt_hEGe6M'
    '4Az>grJfmjDC<=@`JuTKZjRvvr#+OJ2ZqB~ca5oJ^GGRBo@VHp{9q8etCtho=gO`Z`Y*%E>vy4piw1rtH;sv-CCKcZ88WOm2*VDK'
    'L{;E7DQw+GdqFFiRXLh!{1br<3X8dG<1x4#?IVe}e24p|H=bP!A7kHD82rlYLC#lLIKFiNEp3v5^h;;q)=}nU>a_=SW<~&!q+F$s'
    'J50&zo^o2aP?=8r(Toof8x+(t96cHP2cK-xfjY+9;3C@`^0nl(AYfdEXy&44oZx~5Y&T><V!9OEuP8*?#o0*f>nwPFye7(d;0mq&'
    '*DA-Aoxu0w+fk$&ON$N$AmOFANdLMave|GRz12L71hLaln$0;fKZK<#OWKL`y8+478}r4lYeq8Jt8R-^F3kh}TRWjo`9~Q0a0}YE'
    ';fw6bnwxN|iz@m)ateCi1yLENNl&WGN0ZkjAkU90Xv*XvvaZb*Zd_nS9d%zJowNz`O~Xkv>&SOFUfxl9A@7_l$uv?{tYV3O%=pc>'
    'idnp1;vM`){1eR=8_~=<V_I#Sk4qX4p|>StDeB)!Cu|neZGrRPt4awvI#->TxL>8gnmN=VS&NeH0m5~@XL~oDCqADYg(j}a;&FRl'
    'if4bw;&3J9EIPel-$@&oxI7Zg5>A3E&i*4WgRL=E%14Z*34QqCHW^!1g!YcEMiWy`)1Xa7aBff(4A{oQ8{fW?zLrRIT=fdAp4tnI'
    '&4yf3ipPt%@0-Qn4fip}^zZOGbu-~i?-^uzaTXjgB^LR|aCB{ljD+l4iXJP>g*R^8gqa_I)8$TnM6dE1U1?TKn$q9F;9@!A>1T;j'
    '6rE8E7{V`AN@(a5U5S(BZ;`{*tz7PyQy^KniXZ3L%XKb13SYaPf*JSsqBq&eRIM$K+aQaEkA%m;@>RdVzW6b8mhdjQlcGu&W{h`T'
    '*x$?#j4>eR57iR+HXrI_ZI5bg`_bqZwk}6kRSDmhBEiUjRm`MscNqtLSN^Q#SlsvA0CxPa2R?<mwS^G^5*q%6_|LLNT{Ve3xZ{ZY'
    '-P6IJ{zq_iTni0fu?hM={Ro2x!->Y{Fd9Ftk7&+YkAD3(u{x<tt449!BGIZ;ZC*oG$gREggrBzN3f_C756Fk9fDB)S+Wxvaa$vp&'
    'P1kFJf1clj6&Ft-!+$D7K|2v0zbZia8M-9w{3xiFeh*IfIf$$e{)C@)9jB#Q@l{3_N+c*8i7G5sGFe_F{Jmv<Z1z)*Ygnv~<s;Vu'
    '<J1UTFY%?JbtQ!UizBMS-=Ot`B1~*N4ksLX0}ZoOz*?`1$WA!}xq8`<>;-SI$~HOV6m$kAERA*cN_Zqt@7PsS7oN_==Gw8E?}|km'
    'OB<Nnq3O8ZM25$XaVGAfVc0umDM?<~1v{@5Gf%EKLzm5|K>3yoDy>o=rc+Zvg_kGJ-)W3EuYWj4J_?QckwXgeA5>K?36To!E7Y`k'
    '){AbY71!L+YT(X3QsoP;e#I#otNC)jcDx<yLS0EWjW-y990droccRI(h$^I}E=PN}ulOHdc>)rb(#en9Nz{moG}-6~g?YL3<;%Oy'
    'TYjDq4v#q`NPg5P4&9!}*`1pNpo<S)|KB^j==^f<(@Khmt|^hfwomD^Ru_2iP8XS|7ESM?ji_l>3%oHl5iYy<m?$_#lg*!k5xglu'
    'NrCya!Z{1Qb?9_(xVX+`-N++Cn~Xqato&teqCyXIXjCBo??ayKs+Tg@7h?)dR?mgr_4lCPW1gf>bmHs2_k-N4!PNZt6L4^TFl^hr'
    'nK~}8CiZ)>KvA+DIwdrwi*GftH;<WCII!{6My`f6dkhP>Q|xMfaMS~)Zk#t>_s$f2O7jA~y+6S4;p!yDUjn=8?CAV4{b1t`RWMj;'
    'PWKJdA*+r$!L>LP?5oj0E{Av0WIu`{Y7(gW$BSh0Jhdvl^~#b$zFvqM?6|Xj7iBYM9^uQ{--2D&uX8P4I&jpaJ9y%==ip56d}uh*'
    '1coMrphriN=oQ&0{PTtyS(|D?FMr5~j`npVC+`ZhSh<drRjU$n=VxT>UTx<sSR{GvzDgpQQ!4XVS|L*}IxqfF`+`**KMc1BSAe!J'
    'njq%+Up8oK0sht;2bf={U~f@3@jthcv<|egFCw3^+@5Q!bCfBqbeBhOmOm$#<dUJ^+eYZ$Kg`*uH%+i%N4e1Dua2y9bBt`l4HbU<'
    'sT}sO(+S>q9D{duSOcT>?ZE7FKD#5s0c_r>22<H<sNCiWDf^O2Hp~o1w{QG}qu=eKT63I`r$n7N^t#cg^SddXpj7o^<w{9gPmi=p'
    'F+nV>m?h1+qQyqNtKpoZG(gqbGXCL``}ocK6MVkb3-DoQ1b<H13%^`|(6{tqbj*t3@KaqiSZOGaLdSn3LxvUb!AFLeZy7`HRrQhY'
    '1?82aTIWb24vVGXzQaYG7cYxq_GyVuxLNUko*v`tYbP>GuYco}w0)RkAPt_-AA|LrMKI}II$V~|(WTNBwv_U`>Dn!1y<`kt^yn5^'
    '<0S{vpU<S}YISgne7Tdyy8ywW&qAT$hdkkQzeq8cmd4n}^m6CM8sH?eVSrg>il<Ff<E`a<;gW<$y!GxCF!u8jU^$(mtq%^ttK>NR'
    'xT^&`eCUr~TMR=>QxfUgu!;1#y%lar>#2l4cSu$}ohGenTOyq=)fMZ?MTy&QC~@<B6tVY6EwE@>1n_Qj!Ao8};@Re0Tr>ASHhfA5'
    '*mF#soYap%V9{~(TkRc4uD?UR6#f#=yzPigvRUL7--=JQJa;nPze+GUGf?>8qg09x8`orQ(B)nQtzZnQKe8tJcKn2ESMc+PB0kGA'
    'n(f^zW2cV##k(3M!>Kc7!vzcNp?3Tzc%^s<bO%HctLxS<@g)aU6T{%R|4!nJKkqA23y)QIou48J{cn~usFMm0Z?a-oft1l1cSEf9'
    't3`ZvvH{+f{6;k4djU||7Q$+PmGIJ}OyayLja2ndN9UJqqjT3!LNlTh=}w12GW1CWB99T&{<J4rGx3RIfx<|E)iZg?933lhKuJoC'
    ';80{u{Khoi>1UVh?W|c?JkZOgzYy~ee=G8-hpqV)iW#`_vMT&CTb^XR%7k7wj49u1h32~pXhPfzer1^k8eN!8&Rk80M(XD))|#1D'
    'cYJfL-qh?NEl-|Y<2#Tn_L+B$i5$ywa-Z&Sp53Rpk`2Bfza$8>u9?bJO-jKH-zVbngO|W&k9?5cd;`yz^oeSE6(VcR-Dt+%QE<YL'
    '4XiaAL9Pml98GS{bNS}?(Wxm#Nu>3Dy6F2gAQRm_!MU`r6i1h^(q~>r`N~ms9IEnXU)`F3jg}|k&`0h#sCyV(s4yQtwzdV=*Cf%K'
    '+p1CU^Nn!H?X$!`!;jQ9q?4i*Nfr9<l&h^j_*cI_qAawVu&BmY^hO+t)-xl`a=BZ{3wf`oM$W}|2iUF~%=>h>f#!_SvJ>-W@z>PP'
    'VRpkvc<0x1{>Ru@plW@JeoxP5wm&Y1Y3c%4)P4*s_@3l=%v9cGDA~`Y`4^NvEGZV$S3Que*r&{>WT-N64|*BF_R*YYa~G3leU=OP'
    'dyE?j83}5auEEO3`k3QpgEjq6c;NQ(9!!xF(Zd1Jq{w?T3O2lhHyOIY#ql)`@3q{W&nGLn4E^*HtW-&GX)Z1loolwK+2%Tf5myMf'
    'AD0)fJ$3F}*o|1GHZ74Y>nUb!GjsU`(~QZBtxrLAjt`r;)st``dtkEM3FIR93M*SLk;2P;&`YhRT+wo6RivR=_2p$95<9mYHFNcL'
    '*W8qNF#0=3aWG>YHyAU8mmVC?>Rl9L{~#Yg<6YUAkqJ!ehV$66F#}}$s^h0xP9mGCOtF*k0@N{aKRKS3N{06Tg$z)1lzoVEUOUgw'
    'C8RW7l7p3n2C0vw_oB4LKWG%QVcg1^x1W;Pw*~(@uYQmjW-O00jRV;S-uk$EraEh<6b+;vX5i(NOkR>Snmj*f16yC;LaPp%qqG4V'
    'X5YYw3gOYCRlzq0tJFiP1-_rZ3$O01ms)K?+`_y;*%`ec##*w2x3iqV3j#0j1Mv&^Kr3bOEuH`PM>{e=<@GjJMO6<RO4os74vZ$d'
    '1?A+tfh{_f(hir7I7+7KB|4-&R(HM}5$&ueJ?S!Bb(eF@2a6irbQ{@CODg`-pu%L-*$O19QkX>lWxQXFF7xi|RrWxdE1S2q43Evq'
    '=VonT0pDOt4vtz*zJ0m@7pNzb<Xb+}Yvpfolwy3j>yTa5!wsztPxdBA<~>sr8ANB-yuFkllN@zoD(VZw<i!Z~`{yq1-iGJ=^*+Mu'
    'zD(eaM$G4TE(^!%LN{)Pb_Qrx@Wh1|8W>}(WLRt3%(y-Cpc}>i^Sp*uI~%hWM}NiT&dktx$*7!VRlMSF>DrW?V$*}x!k)ps;x;pT'
    '@!hgfT;?`wzB6?yzpE!24=_UZjPeuw<xm)~m{^Mc_8CF7X$?FZE(G_4!@#Ypmq<Y2a+Eqm%DM|(E7!bgsoeAClXF({Si#cj;}RO9'
    'Ch6-c5L%T^6+7l!l#K{5mFez1B3|m2$9*r(<#YZ1@Y3UESgu?NIA6`e-NPYhnWF~A7G?7bUi=nc&G>+QobJI({=hY%r=9MNyNWCW'
    'KNGp=9He$9o-BI&9A=g;C#Gvwz}0@oK^U9{H=gX}ws~0N{NXkK^AiAO$IsxW)tG>)k2CnU;al*#ZB6{%M~nFrAeV8nDwp-YT)`X7'
    'v2ktw)rZEVKBT@oG|~CP`Sj1u9O$_J5xLgC75-A+Pw2bT_}>*o`mAf1&AVp-=LZFNU(<Z7J9jvH^p7q6uttZCUA6)IFlb~gH%?_I'
    '98KotY&I0nd1cEU_FIF$&3AT9s!m2r_jf~?WSncD)=6SITMPNfN0FShe?fFZ1GA>Y5sez}M((ViNCK8dz<0_cKwsTqw&md%_Q4x%'
    '(5NoMwT^Rf?FUWvm5~a6LmUE*Zrj7R7DWJq@0lp@YzK;Ix2`olc!>r_YSB3(!s*pgAu+%TsC&;PFyCS-y#svUNa+UNFsqL=jHm?W'
    'AP>}Z<$@v`6%e-LJ$Upv7`$E`!)|I?!dOuy?AKcYs&%%oN2h1tbNA(3drp5rBE2wbViye?`iIr3zUqK)Kl;;cNuNoV+IED(^ytU;'
    'H_6mba&YCeDP-=c9ngPO6q)%x2U;h&!Z{uX*&n<!4A@<PuiV@RS5=pQ5K%1OH}^WsJllfchX~Z3!%?~Z6KHX%zUv>mV%XOhNhTaT'
    '0~3=&=#NbT^u`Myl4}HitA*f+Aw1D-xD8f3drmsbSCWq3T6q627qa2?31E9NgY3~oMELTK>`zT3A5#AUI5p;>t?uja!HKtN^U_B0'
    '&gBU`X#WN-xv>;o82*PUYHvZAP3OpzomnW$xD7T>y93>>&n8U3IMgLrh}NCf!Hqc`&|0w<AH64r4b#UH755k7S1*OQ@Wdssd`3LF'
    '_gszatz&7u!%6b_^Im+n<R_Y-bswBgpMfU4xP}xvwUC>OcJ1U{>!4YUGu&0Hi~e11Av^UO$lsYQ_`pyl>@QeGW{oc-H+Q^(Kkk34'
    'Ijm*Pznyyz6#HF-Q#$L=fd5G}w&pAyIW89&w5O9PU4i87OpDraU#^4cz3S+&P9k-RVn|$O5P2D=3)Y`FL{@r7!!3ei@IGEc!mnz;'
    'wzb>H`jivkLFp?|_{mx9T*ZDoJ;s{8A9@Xo3dSJs+F{gsA_W)X+vxdo(NGUNqRe;Jt`h&FC~;^Ul13&IM`=CuUDrWWa$7N7VgXmT'
    'c9Nd(Bgm#ei*AWFBa${ba;K_IU|ukS>3q|~EVW>X#?kY@al4VLXQ387bLtZ5f1%{sADs(Be%8W$!|i#OYGXLczYx`5vqd+T+mO)2'
    '8E9fq7pSQ}jFMLS0gXxx)Gv+$Piqr^W@`!-?q4gZctE%@D^*!*@0WP9TOQD=c#h6(e+agI{zB)$5p=`*cGz~%hTPt64s9>KqYn$S'
    'sqmK@NxNNwd~@aLN7Yj>tlozn`d2`-Y=%JcTLtn*btTM}T!c=eW(rrt%@MDPFXzU;oCE{E90ac_szIm6X?n@{DBU&Y2Y+wFc=Y6x'
    '4s3uvz$17fdUG!ty+8JtxOFY2ldnXf5PX^jPW(kpBD=^b`vY{9b^sX{dWbHzOof|HdQ10uT@XFrk}m#k9K*Or&IIq@*TamzMdX;?'
    '463&ynrL~oK?}(*_(1B4RuE+rZJ|WFr<tJ^KQVP0B_pe5`k>Ns6&P{E9?f$9LNkO%(MY>wbnKNn6|b|CX8+5R`HIqH*58ltM!Uc9'
    '+rOM<(a{62TJ;BARDYB<UGbpv`Xsm%I8jrRZRqVwKYGD3l+Hg8OO|$W$ZV^Srn{6PtqVqI4cQ5A`7}Z|!DZYXYK0E<*$8jO6^lnr'
    '*(&Zn^n_`(ft<fr44iX*2#@?+M8}-@hsRA3(zn%-vUg1kUF4I9xT25b^1>_>zwkPp_wNQ3A4rEWN({MYk%tr2J78D;YC73!8l@u{'
    'x^>|y!F2Cj(d<`|;$4qVF}o};@VI_66z_I}4Sfg6DTU*x(k_ecmmDV_TJ+&MW)=#%mH`t!{-ITVUhr8~0sYXKhGtrSA-HM_JT!Fz'
    'o%D1It=0;L(=_wY=t+?h-GC~Qzke_%bIJreoMZT@KPF?1)ltME>>2Uc?v18|hS0O8<G|YKI<RlnNf3O<4RR{!bjgBRxS$l%W6V2x'
    '>$)8bRdOZHSMp(w|7oN(y8zZa{Y+nIZL5~}K9^<{&Xe|BUd=6>n9e=aN??rLGV!)d19)KRdY~U+==wNO5e}G&>B6vUkdHPZe1n*}'
    '7K9QG9ifh8IrP`g&+wNx1wOpmkLQ(JQUra_a<y=jWwhSKcCMkQ&ag^4&-@*eZePPx{8j@OR@}muRzCx)>~?`1Uq#om&e3q|%aQba'
    'P!F^TvZ9CPpQK)+b`$Bf1Tvh-K|7YY;-$$;pjQ7%n5t=uUdDz{-XVobUky6V`)F5vcIv*GRQ*_Pmd8bQmX#Yn*CLqvwp)kSwqJ{H'
    'DXjo^LslZ@+8J1%8VGA5t;yl#t4U<Rc&N4Y6tTx{a8G<M%IlecPA~Q*4N2=s%!`S1TmK1Iy!%__-a|&!uWp_aO`UR<2~Tn6@1)tw'
    '?mgYY8drzm$%z+0Ys5#e{lhCpcS<9<(P@HL-%!96=Z+JD+q1DF-ADeksj$82da!r(bi7ZZikdIU)3}0Nv`;mYoEX#MEKFN0bhM|!'
    '!IuKrvfdbRh<7F<n}0!8w@{uO|Lw_t3Q~mL2kNnZKp^c^=|C5^%p#_Gt6|i*dK71Gja)3RLH%LvWCeuu-n#o(PA-lHSm&U7&AD{q'
    '^V?M$6;q_E{^?bV#@?45DC-jcNt}ouyimvPF`f8GL<-)Jst472Gl0Q8BYNQOQ}nmQ8{V#8gVZ$+pt2S@+LrPNzL|B8G^R}@*+ss{'
    'MbwSXXpBH3J5Qs5Chf}hTOX?%OB1DvC-!nWUB%4hD~kN1TZj3Elx^JPLOC3s%aC1n=8}nvFw`qIBQ1;jz(83cj-PBzpSM?omBl>N'
    'kPD@;j(X6<_bu*>bwU5OjY1mn$>2+~ozs-_)aAt;6VXne1SZI4EBmBNl^<QP6B`dx2N$pnW=AQI!LCVAN7oq{pSXf87QN;FJCO#C'
    'tmq~GofE;v+!oMN=Ld)BeuQ_|9-z)=uR)b{(Wsp}K@M!ts0vD}tKRC|CUm%N!;MlMluhm~;rE&U!c|S{@bcF`z#pJQ*eMEdX_yi8'
    'HOhvUM1d%`cMo-t27?PTwn8ydMefI^k>(U#6#o1SsW~_gI;Z`?5u2<~Ta2NzhS?Iyip#pvsTa@4Mk=dtqY?_3qbGjyO^utm*?SIw'
    'h+Rh5)$u%=7}EjVY-KpjJOwH>-6Kao1VBdomtD3}m5f*=f{TV}phJ2}G~T`qj&d}E+f0uT=@nz=H~6ezVbp11qPeAP%h!3bjR8ZP'
    'e|<9lx~`E88SaKhRv!hr*<w(7yMQ&Cq6RYNc)?p4<w(p`!G-??)56C2wBp_ZzA7~dX+{l^b3gJ3<VRD6%t0L*=2b_;t0d1B-IHz^'
    '!-=OZ7+uq>HHLM^5$vO93fMNsA7{L(!wQ4vd0a3PUog4`kYhG()mVUns$M{OwHkc4@ClZS$|IFu9Z*ku7>R4NB{$1%lZ5z4sQf(3'
    '>2rg*U|_{3LGuddnjHyaYs`EVYkGYjaC-fx_>ut;H|VAX7NX_+_jM8A$Eadr?`=m~59N~^O82Rmw<)auHNc);vVg1^T1W<rrD&d6'
    'A6!$t6v@pmhhJu7R=QjPl9_rflE)%b>4xu<WP=_h+|{`e9Q^Z<cbAyrv&rV5`#NC#GdF?B8DV7pn`z{BlqMdMYoNL@DIl=!FFXQF'
    'Ac=}215NK>P~Re2w|E2UAJu{D@Xt!iz=IOQe@0S$&m)4W&=%3*(CLiAvSQBvw+~yr+Zcp-CbL&|8(>dS8cu-+z;16v*qXD7j5?AA'
    '-+w=Vz9)syt-V9|Nhd_^*U!VQ2c=|W1VEZ<l;l|rI8EQ1DDbgV6jsdNFB<IqB>ggN9Jk4PF&m#XnXAgP!8^X$VZF)Qc*mDr;$_9}'
    'IS11Nco#~B!Mi^34_BAL;}fHR_pVu_FJB$yIFI4k!jaUhGzk_j3nF%&PL+FSU929i6DheJy;wN9#7oq2__l0TVjPnxOl3`i8`zm&'
    '4}y&PZ~VY#C4ArZ1@_s}jiY-cuzayOIrMl5Z8~s~`i)bEv%=MB@1uI6Jo+atu$YY;n|08p|0&9u=l?nX9sX0`ylaf?;G3($(3W6X'
    ')A23*@sHp6yFSJ2C-sZi?A8{>XZ#s<P(vHcn{^DNK1>0k3wp%l{vF~L`;HvwS`PiD5#s5&mt1vEg4ZUmgMX$@fnArsI=)`(=VEY{'
    'aS6%(<?_nzi0Ey=H(6@tA13?wH%`1jl{J@SGHL-CI9R~TY_^TVGp!zi3)U_CbGi=<#0HSEgb=*c>>`zg-$iyNiRfW=8I=1ynk`><'
    '825PhRcs5}S$#-cR#k9!oph$%mYQjKSbS}8DwpHETYNJ!k(;>fEUUBmqd0M#05I3&_*3D*U~&Wl`Yw!tf`23Uat}W?Xy6B-b#-X^'
    'iY?H%-<;T3R={PmyUG6E<Bt6vaxUFHhA#Q>vC<@&kElguBv<C>#e}-t<#uj#W_5E{Gl%B~<8av#{3=$;W^Pf%<M}$)&2%g|R=gY^'
    'Rl5UzP3gy<+waqA3qRty;wb#yc$7aptN^}$eWF7B^ZP1WHIwSTH5tOYB_@J4)8R~$%$~_DDrN%rYH(j~FXoz#*zlE{DPOl{C$s9m'
    '`FL;FHel+fh8NGv0t3}j(Ac>UX8z8noBrp-rtRjaW?d*d@bw$4LNN|nCq_8$&B=B)_l^=c_BuI-<q%O#pp&?>;kIn}-058Qc4szv'
    'j5+5xAZ4RH;@HJ)N7)TmuW~>Cj)P++)q&6p@%VUc16c3Kku~=tXy51&bWW@tX-tukZvipoHX_5Ss&Cy@KmE=~hCMi3<7A;<)01+5'
    '`)W3U*>gIBOLpquQgZgN32D(llJb-9rCZpw3-ehzrwm974}(7;e*A%-?$A)~0lu(*5uMOv4!eXYBuVKR3Epby`1O09vq7M`OUleR'
    'Ns019!SkjD=`ev%6q0^|lS^)wIhYi%Pd`oJRP&no%nOl>!N(-FJIN5YRNiI}%K3sy`Eva0>~~-@FaZ2l#SzX=M$g!+Ms^Fl$eR6='
    'DvmuZs<Mc9Ty^fUgFs{Oqp&}0bxpk0IA)DWtvFdVo@rEz<Za~5_*Y40oWp<G_>XEgQ)6X>Q@EA5@<S7I=xIF8I1_|-*&}F`><4d1'
    '^yr{%J)|S^Smt|v`KeI-D$_5Us>Z6SRbSjTtom+kt|%raMrM}#RQxm4nFHUBiT8ftxSMHWesbVKR{A}IA4(tOHvN8%$KYo6v-}x0'
    'B_^KKR(0djt-Ubr<Onk6X9~JyG#?+lo8!PV0OxCUY303JuL>UK|B&hzZ4~L~B+1H)5d+7}6wUEB;1f?BX8ud?VV9}Ofy*vQ?6vP+'
    '?9lNXJUrwbtJ}C3xIHVu?jz!XLu@+Sk(3UuDJ@29Od<3w(6_y6zsqs+EGK8#-bzXSq*GPlhs&fWHeRNFI6(I9x2{+z^qjEwnK@_a'
    '|CPH^QNuU*#N%u6AK04G5pdSrWZ-UY$;x?}kiBcafzi)(#1`KTNlW2+5~MYozFlc#BM@j-hIUj|2F&(xIXziTqBB8FnyhPDBk3v-'
    't#%wGKH1nW3uWa+ts*6^<CC7OsqiviI%x*KDl!^;{2c)_|0x33^SS@)kFDU&*j0cj+=taH7vcU*HN-L<y5>A=qm}RL(B{Qz^p{))'
    'lHo+Ca^nq|78*kqNOfV%vUHF?#|hdMoAZ<Y<}lfz4Orb^9**7G%xo8G1Mw(ho{T?&4a9-`@#~T7MVBR90%yrrzK&vdzMkUhxV#T3'
    'E`3ZlciEx|_Br%$Mj@&D+X2-)(qQJyDMXl*jhBzLC%a75+3+dxd`GDacz+B5%i8>8iBnB*P51}qz@I44Q|QAgpAX@`Y@N>dRF7gC'
    'GQ9ZU4TrGuUnf_tA_3`W7Q!FpI<Du^vf#s~>NIP36hVW!;KVQoptehdmM&jKeA>Oh_Dh*WbSRz=G-~GUjBapq2ZKTAscZO&g)x2+'
    'k;PZ;a^W(QBEhrq)$FbAlfbAoA8{>hXx(|s+AJ4Jcd3p-DbshLl0%*3>yi?<evcp9aBdd8rnD8#R-FY?w0hv8?teJlv<mkZYz7Y^'
    'lR5hS6X=(Cfze*W_`+5@Cj8!Ge(}~SZ1V9md!*nTZmm>sHSGJ0n(Ein?Ng7E6}`h;H^gfqshtPa?v#+Q@w?Gy8$%lXI38Xa2qPEL'
    'c0kR<0CFJo1WDOZ0IiaiLC-m=Sh8n1v3}RWy6wq_K~+h(r?8C27n))3&Q`R~`XqV_N@-$gA}!mjTYK-PCi4C>9LD8D!zj;9)KeQG'
    'iHSW;vG@eeJ0Mo!;Wa2#MsRHXBNBLEKbf07i5X+L5<WB>&)B$LC;K)}g3o^R%1)su-eh+pcy=-qDIU6jm&DyiO^(jc;noYPJYpYt'
    'x;YTdoBoBGSNkDJ$aZY>p^Wa+izk-g32}|~CC1Mc(Zzd#$m*#NQF8u7#%%Tj7uKzWuLaI9?5qOw?9Oy7sE~p;`6p2Mqe6VJ-UDsu'
    'ybe2_?4Ub>y3m3H(KsuRMX@;qWqtSzZ3LRGe{QSLgx&6>NIC$ME<Ys-`~ZpYQ3X5RW|FnFk?_+A5i#P1Q{h52nNprHKm7V5@JW0b'
    'mQ1*b{``%hI(60P(epU;Bp@AVY$_-EZ>?(oSENvT%RQVOa0<P#YzN==h@fa_J2<d>A9-X}3FlXAfKOj9g)OR=@RrRxh}5VGJL!xN'
    '8?V)2FZh1M7d}j+GsiSQSE@?4E$@PTMJ~vGWf{f&pP|7K7c}OIi|ZC)G;QmdNCrz!z=q?C$kT0=r0d!peDi-S@Z2_x8vZ#(MdS6*'
    'l+CVuo}(@(ll~R(b|aV-R$0ui-_9f_D+d%?8`lyq0|d-6=w#E^Xq-zTjQUgtrHg0dv?n8}_U9AypQ?!VPCbiLlI9{N&79YIAC7{>'
    'N3nvx25lNWmdubP0k}B>9FU8ZNH11$-6nsS!1T8`ASV{|uIQno{}z#Xtyk&HRrxeSRUXYy^d!+cih${7MOXEnL5OXZL#ste6wIAV'
    'uNbDnk9O<m>@f#P%lr@c+%YX^X&VhynS3$?j!Tv03uXT!C{tTxPRws)V`uA3@JsC!eKyAn70+D+`*R&=^1<u)qlpPQzhWaYZ{CbP'
    'uW%%1k{#*DhraajC?B*%d$g-%`!BF%@B}T-wV)QS!_oGFIq<*k)54zqiK6Eo#<KB!1KgtkSKN2I05%*7BkT2E!-a1;VcHcrYWnUa'
    'c_dv&!xV?X@Pg;$cg-8<y}F6q`*0U5ddARRnoJ6E1vEe73zhe|ikdp-)8n2jWd@amA=VM%{D3Xu@J;8qT>lRC(}5B2WB3&~ef}Nv'
    'K(7WBJdZ#JjCe3E;vGCw7K!Q`57VjhO6dagTkL|8v$RZCA2}8*rZ2eB^y4EF!s(`QKYwN8FLPti)r0cV+*f6?eEa*N&dzWAvDF5m'
    'nHy5zkIesY#i>eU@znr*Ub7Je?`^<ep0>dt-Hk|3)0$q*wns-^eWi}y8_?3))7UMV!_FP5&|G#Fj=Wq#;$6oe2c_e5eGVs>X{avV'
    '-jF7yPxWPS9xM2arah#p|0;gF5|Jt81TkiF=t+S)8SYdA*+w0@X~`%OG^HE;1%{vz-=iMB1kK1&pdP8FaCyXN6!~^PI+6`h%E&;f'
    '^82m?{bwi05Y6Y-yf_J71Oa}_gJE#7-ER1Kyo|hW6`>?eIU1_p3KF&?L5uB5@Z0SSk}>u@GW+v`B##WGdDCCg{6(6~%~#)vx>^$H'
    'EhwdzlOsv-m<HsbeY#roQK9CMAYHm5e*+igB;riQ<TFcZdO`k#a-exy7d|i@@9Gd+1V*iMqV9eb#J;l^P93yFAl?`)i}#>D;xly4'
    'f#Ik=dM<porUDH7z6?`T<I&*}d+47<CtW0_#-go9%mnZE7crJGjm%_kE4=$>2iU!2GMN2m99%Y4+4Y8%K0NhMg_ef6k*JVx^e{34'
    '-H+W1C&qjQpXv(H>hjsZW=aAa{aJ~4K9iBl|7FtKpZ21Hz^IDmcSJHwIjKhTUnZBg^%8r)*qo)6a?Fw@GuFs)1-@+*1g=)BN1ulX'
    'e7&;_mxcR7@s~*0stk$BPG|CVK@W)k`w6Wan+3ldi-BFmGMJcXKo>jgBTJfV9Q$+P1%7{vL`97yjK&^Ee&*eB#%_H&|MAmhym7!A'
    '_<unl>B4I9cvVV<Oc~%X=Qx`ecoH_ecnE?Ge&CSd@;K?f8@#Yzo|O5>(ObJ&<a2WxefH%ZsMu&<6~4J%@}`TEHp{ki=1)#D<Fh8R'
    'ZA+H3PZo~_TTCi=_#%?1j2Dq2RXJqm)dBO)+#=KMhCy*~Aj(u#f}-(t(Dg8)SJwW3adleIc;tE-wMYqG%DYZFLY$rVJ9Y>hTJ%L4'
    'W(S!-jZN(O?X0XwD*$*}YzBA!=<w6tLo(9c6t3Rjg}jgV!GpK$$%uqIAjJC>EF`sXgi|wL5p^CqXn%wuBTu6f(_={TvKc7jlMb3t'
    'Q|O#IU?!AxZx*Vb{VOXz+$xUwnJb?08nS_61!DSnJ5F6N8@v|3$0J7S(U`S&so!fyG#1V!wslgvYV>9Jt?(6$Phn|kuP$xbWD8lZ'
    'VaS3nLS-jPkY8AO)jQ37(kHhJgqv1vl8HC&WXgLdfY&7sU`Qni50<sy3SJJ**0}`UJ}M>$rZ>~SgH<qW+<a<$MMRs%xl@0q>+p<c'
    'BDols&0jgDLMvaqqh}LO!K>xF=+73ds-kB})m@ufgtBWBxhvM%oLX-qJ4yE^c)s=;&MVpu_N=obLECkqY|<g97;}&8NuNc1eg&eJ'
    ')0c|d$B3cjtX`O*xDKDrnvd@IFNVLnP7`}WE#i=yNW&!Ko!5H-$wiyBQa%pJ<mWkX`j$d|MPnnoE^aK2Bh$gNiAv;>WIkI_X9jH^'
    'yF&NHGNPmK6s~<Zl6;vk6->*CA%5%kKsO6jbfQ%gRSh~5m-4G1#q)m*2yk@n8gWrjt+GY9J6|k&_@An*z_p9XNMFbL%rXW?6sO=D'
    'b~k~e`wdpI`V0Sl^DmsE8$z}$&!wHo#kgm|Ve07}KtniZ*yFex{i-_;gVYD1yQd1d9yyt=3}LE%$uE)U1(!=V(;o5j<83aQqZIg2'
    '@%Q*#&u_AtcSU$`Y94m4tKc8#L}SfGdALRMCHN~?Pj`EtBZ2w3WFSEwyO%B@d)_#p$RR_x{#FW%EVUyn%*EYfk5}I78!c&X%aK$r'
    '^%6x$rU(-{ZDiV1$PLs)vYDF(83{JQzKW08mTwLG;jMSc_L5`_osJUgs7G|~ICZ+<s0mI^T>y7&uYf<4^O10#0SYmhNA<Q&g=ftZ'
    'out>N2(rX$1h<y^3H2A%iwZJ|xZ$@JbBXg0vjH&z@LjBqCjgf36YAsI8|fsgA`L&B?TF_)-lU=F%GASu9KC;e2YIrf4gO3$1@Cyu'
    '(Q^kQsQ<V`@<Y3-QtrB~WXqI7$y%p2fm{SD@=#yPy=#$UPi*ky)i33-ry`|%bV@oeo3RQXxM@Hhk9NUEp53tfx+2wnT8`oa9PsFW'
    'x@42~7{qFt(Da^ce$2P$@XM(#IOWl0r}O>+f-^z3g1m*iXx)Tr$vJs>=E3cgJl8oAVDrEH$>210+p-{jcKb4Z)8=xZyQ>6bv`r>g'
    '*m3w$yF5Df?*e?4tW2){xeeQ6y~yze@@RGVd3floKMd??ateJhO`z=2EVyXhFO6M!v}ROKpD5o@D%;d^le=8yipQtT!y^I^sA`M@'
    '=Vs5uW=@A$wcYb!YT<rdIkg0e<sKvRKnw6*X%P_2@+U!a&fv(NV>GNG6@-6mu3S6SN>axtNb4P{M5lAqr5_Ss%J#1^=loaavaU4='
    '>?C6X-fsFQ);CPxU&~Jedl%V&KVj2hk^Ox<EZGwtTX-9)v@FLv$NAynziY@jtNp<DN)mxu3gj`FSQ)4uTkUZ}quSpiN;qlW)tZVY'
    'OSrfKZPtsQ!zP`y<C6?BW#4{31`@FuIPmv1yYx^Q_&I$i-nqFIk8WBG{ePtLeUsCW&hs!T7m|d^ZU4cJdy`0deggFTVeZu5ne4JT'
    '{=D-<x#3cerQss;M8KS>h>%t0XLCo+I54_H7x~!!=S;v4W&C{$<>Y>90O5a&fN<suknz+Lq>NI-Qx@!j2?Oh?lfx)j<?jgF9kR#='
    '%P`{QqEIokd1=+h=liRMpFSzvSlccQIoBpj>YgC(EiPqVS`yB}F<*SSu!~*h7Y?Sm^)exc@8apNYk=<v1HuJ7!vl-W$rlYb9BMq;'
    'RTbOO-8Xok>ElGs+4Msl%i)f-|6H8!e+Y3-zjZ{a=Ta)oSko@fy<@<X=Plus|J8Ci%m((OpA*}6tb;vfK8e>k5|6j<-VY8AF2b-y'
    'lQ7dbY#aH%#_D{HuHS0<Uw62oDC2ZseS0TL{G?kxe8=%hmm>Wt-R4wD_6=AyulT;mZD_UFY}0yS=Q=B9*jQ6O?fC)**x%w`MBZly'
    'cN8)n#{$_`frkJ83&2VN$)N7}6Fxoe8H|kINF9~Sh<B3@(6WgJHx&&2H*l5HWVaM&m0#upEsLX~^3Uh0pC!g|JIBRyT4ygX9(%o*'
    'e@<!q#B0&G;9CnH($U8L`#A=5%;vyEA1&;y8^KJsaUe@#-Qc539@P8C4j6wZ3F^J&_`^Xy6+L@#m7Jq|byLd`LEZC8iThAkjbulr'
    'c&y_IMgS%;OV(ZD|KtFffnGcty5E{ToLI!Z{-Te?ToovuZi0^->jv*yw-ZJn#X+)RbkD1ERPCaWE)sN*2C=teSJ^G+(-CK#t0uX*'
    'jE(&%ZAnh8dENL)yke3_guRY%Pve5wDHq-_vq$EL4xWbC>~l5yc>GNKWM>oqMsXtl>68>$A8O_oY&Rln6$06He%dtfKSZ8oCzFN3'
    '4ds6OS}XZ$3ROm<JF6@wl{!pm?XGc?j}u?fQDElJTFd?TuZ&?fb#Zy0kMUUr>-p6Ehu9!}9ae$)4n8lB1pHlh?(NniWMRe#EYYT9'
    '&*>~6+((h>!W`%vzRDrsjFR)z{l=BGa`yyA^|{hFkN@Y2bD?;HvKm7bteDc$IsDdh(_AEK7VP_G!ZX`9^O0fen3-<~Ft4%!Gw1`B'
    'skn?ikN*TAf78ezKPe8}zxaO+REj4RWncF5j;iqY)Tx@i?xG-YVTyC$^25?szT0K9ms}SYn_LtX_m38z<TRNpr}LTMJ0c7VSK#y)'
    'LLk3H3y%El%3aj`!5Xgm2W~%vWKFdeCwq}a@^(7GX*%Zgqvm&;?p_tAx%E{}KmRMO9y*mJ$o>0NGUItx4KQG2^Xv^}C6~U5Jr~5v'
    'EYhN7nTD6R@A;>A#(M>`s+fSP5f%KT0G`WpJP9nvnvsXQih*)m8{XzS20RWvM#iYQx+>jnp+mdtkm6qxs`B|Hk|vyjd$ztMyJd;Q'
    'MDZQCvojm0UK&sKc}-)t=i6dtI|m-}^KtTu3}(><Bakp`Czu@7z|KlEW7}Oa*jJ_2oZHG|e*D@aY#EyDy4#}<?fTe3-?`60ZyeI-'
    'Te(t_e!czwC@$}Ks=qgYTahiZXc!F|GOv5@=bR%_B$PxcDHTncv`b{9ND(5Ds6;Zad++C*gUkwr&@jq~_R^y9`~LoaUa#l%jMwwL'
    '-_YdaHTX>Q7t0S`#<wf=ph1%Xd*bdR=1sK-`~2PqG{?sAw|Gp(uZs5L$w$lCkAW)eYqQg=MT{yxXG#d8@zb5X<q?N}dRp3E`Wua='
    '1uTQRy(ig9f5?SpM-(VncbGukZZWAZ0;~N2y{~Wte%9^APZnN+K#Ie-TSl@sk6&fM#X(T~Zyxs8uMSea%i&G!i`c4PXTiUwS4{Yg'
    '>p=JIO~m{92w7JfRWuAfq;Kv^ph%;wXl#`vEs1e}N=4B)?w<=PntX=5-Che_4#X3sO|yvfzb0ID^cZuZp$DsOJj2_$)E_T!ci@}P'
    '^JT8gd&=%!n2UE?62?(ngs&OO*v^gmfV9`GqMpU6WcEC1ThsnoNH@fu9@=_{%&k03?+PZNj>-3c2R9Rbl+A$GyA8>Ay%N&z^%#$R'
    'Ehe6`r-L0EBgv{-HCEwy8ASP9T)*=LTie_PAFgagnQ>W2VMYcu^o^vy)paUnbWcJ)b05Or7gj+(y<NzD*oOX&kfm<7pOWmEJ8-M`'
    'HawzQ2ro31f^T=b;EOeC%;haHaHxMOIJ@yF(G`z?jfH<jo8_X|Wuj8RDM>_o;V|Ad(t&<F(gXZwPpG}O22IOaixQu`MOm^uYV-!u'
    '&wnz}mADezwC4}`6h_JXXk$8g$$Z**=^&iL`AdA~CNpQ+f?x)6gv;`^_%<fa*!gfJaP&z=K33=0B!x9-C}#-j{w$<-dy3KDKsVCk'
    'XhTC~F%1i;L)<kF=qAw``Z&Xk<SeR%d7mhh%U44Eiz)UA*iL3_&wxKrHP-nmK?hx?iN3v4U_a+~fuF)#aR1)>$RPU!EeOKs!_aml'
    '2%iq8ZTLlgHO;Y&^-Low(}v)-mZKC6cQP}WbkG$Y3Qov>B(1xjfF&}n<h-6MOwjSh6?^<hRzeGY`CFU!Hkjql4<EqRvQz1j2}ST?'
    'n<6y<ccGQWc63JZG<{~wL$%%W>A)>+1>1O-Vg&)oN?i?ovu@(=0bxXaQ7S&drNC=c1KsS1p(XofAswwc(A6WwHt_YzXGqA2-7VIL'
    '7o^UEfnSsH?9{2Y%8xZ^QRD-3t*(k%ygx|JZ%Bh7u`h8zXfX0h^Prs{c<9&g7<73&gZf_$M0bk#a9_eg9OABm+K$bEFX~pZetMU%'
    'XGlKheZ?()YxFDe?Ypl);qz^H-IXqcpMHgF(IsS?a~~Z!szO!s0?F}H_rSwf(iO&P>Xi38oM<;qL>;zKh(9-uhU;drUiF7b``tF6'
    '_QIMZ?72$THEo5?E5$a4*LU(X9vl=W@~6S+KZ`+Rpfe8DNJJU;_379FeX@4D9lAFwfc-Q{gRm8ul(StHoxE+pysZK#qGKPLkUxh0'
    'TE(D4*?KVjPY$Yb_C!9Ne)LJmP5j{6-ExHm8lu+on2WA1WVGwKz%TP8xl^(M9%?^CWPTE2Fi{tc-hV*uo(ZOnQqMut)NLd|>K0Mm'
    '+Xu8Zy=7xo6=1tP^Jun|Ctdln8y%JXL@%%W4G(%QK#~UW9D&Is-j7{``|9Fqw!=xpw53JE=W7MfRs9Z9$_ho-%1$FKyExn;&n4Qs'
    '5mJ0pjRrn-Q-AFg_~n@%?e-PH$#!PoiM}Bk4<zaS#~%rao<x^)Cn2e#9fFFS%c7%lk9oTkcjCuQ9I+4{ghPjn$QI2abnGA(T^9!+'
    '<1;?6R!@sKzWNEv*SVvk5~<|s2bl^9#R#-JaR|n1u%vv$H*#%X7M!@I77oq!LS{`x)Wv9!(-a1HytOI3`87`LXZ%pSOPNdh3PQm~'
    'ix3c_CvE$FnL9b>@*RwK9VY!R!$|&ROIYQcir(K^h$e)8q5od&N8=4k>EGU7Als4z%?{h3wAMWc-f<?b@QYw%YlkqMsEC(OS_72U'
    'sj$n*K^V1e1FYCJ4kT_ni1Mzl0%l#F*m6xOIXCPCr%rzfT?BHrBA*zl_P2>_Q}e}F&h{di?+R#MS2D?bpG-4HpA(tCe(2Py+hsUg'
    'Rk*#dsC?tYL*kH99}(wU2$Q0x0`s0-W9C0$;16kiThcVldy)ZArrtcZgPPIa=MpG<#xhiMpqOko45WMYqR@k$4TM`=2g1(Dz+c-E'
    '(D95dRMIrhdfx+G?%0hy8}2SgzW3ZNzTYl@eXR#U`OmMc>Q7rZazM^j?Dd`fwOj**qx+D*E1sqhThzYH7Wm3m!#$Tz!;e$0Q+MqG'
    'qHPh0@y4md*E5G!%r`-5(z8o7t1QcT@+m@1om_Fc#BFBtCJDyLty<JF7|OtVyYbP02q5=uCp~1{LR?d%fraM=vS>~;ob_{vlwXP?'
    'bBv$Ti~H26(Rx04-ChV^XtqL5uo``M*oqvzZe?X;qGjXNR=}-Xn9n!0pU+-pmoiSZrEJ&HBJ3F6%xu)u#))8y_}-IZc+_Qtsljn#'
    ')2Il@RA+$b`>$B_(w$^Z>3jYmnLY6B$48{fV>Q})QjSW#zJYT&i%J!nI|ZwLh|3f2g@_3^k?&eQmvQv#=GR7>0UxHCeKI?Xl<F;j'
    '8tU)JiorWz)2SbDil!nINX$l2%P?H@*8y#{K1hVk3RHFJb1-J;L-T*90G2~Y?7&j1>k)4`3SHXV04F#8wB9|;nXg}X2?cAx+um*9'
    '=&sf5&2|s+O=CW}6TE~L={dmTGb&*Cgmh4Ocs_LX%7OnjT_rYVOE7O#iY{1o8pY-5)5RwG=-THmFfM#!sY01#dEL(Q<uk@j;}@Rd'
    '2qj}U?2ILrc$?Qmm~gWgu!mNIeW%QD?W<v8HFgDUC`m@Qt}8=>Ter|{W(X`lcaqYq3ow0d3TghqC63}xc%o@6h1H?7(RGoP@2ibA'
    'earR>zQ*S9TosE%dh5qyK4XTzOP&J}uO9(Lqn)@vIRxm)o+U||$!N!>l}N#KK04W&4X@k_MPk2H^5xzGP_twqe2_X0jm&CBk9W(n'
    'Ozr|Cd@;w$e(Miwo9o%-1*KB_C^V5D_o;;yt?9;hmTdwt2OHTfUG`8AU<n1B$IvPn!>H#wXrYl04f*znDCTLC|G*Fq3u9r!hdA{7'
    '^I1H3*cSd>C58ja&yj(>Y3Ywc5vAF;<87`TWQEr)9QZQ0fjNwyi3<)5F!z_u#!dsr;PRB8{DTn}p>t?0xgZ8~_X$JV_^^i=%uXSj'
    'qwAsUi&XN;QXXC2>qNhwy-KEL%pklBAu(MHOS{h86twP`TmIN)F>meL3tTUmLNU)mgO&I+7a!#qg5pM5k~{K3oTxN}f9s!wb4--U'
    '=$-_$IB+j9S-u~=WbZ@wR4?k4VTw@mF7oiNG_|pcBikoSq7~mAt-LIjaN;`7+B7+gh?YG|5$>JvkiYn>BvAJdvBwTjP^;q&8f&W9'
    'BJcb7LOB=Q)6s&b%fpasb~-R@`U}&ATZu&Te`dN^9rc_~z!z2H$xG<WKXqp@_&7b+(#dfO=hBK0PC?Xq;n@v}oH*O@d`;7jB8%Cw'
    'Y*no(EA+DlGNP&Ajr1#an$BZ56gv?L{`~_xpR}RdLT@CRkc5@J_A#=zDqzdRaQbMuI@KPTjIIRT5%*bSm&`n{K(M$-Uf|_fS^nx+'
    'kg#vtA-=<mI=+*63fom@j&-*P8Lp)*JNe0EtUnq8+pma0w?hF?5GA2gr*<JW=Q{ZU=F+n6PWUDR<9lkJa82?K6xg7QHt^4vOuQ!}'
    '$eIKMX|*n#+k<~?9-Knr{?I>sJ!JvA<%B&GY+u2?*xAS=J=zGi5otW{b{<v;d<*63X3@?14M<o26tsW15r-?gks}h@=$xtqa;nV)'
    '$;sQpq@QOkcQosB_T)XZ{@A;YE9LWmW1b56>NA4aJ|9)EI=hVRD3u4Xn-?*<KOXUm^;}?3VVGD~qaVMz-VWvjEk<@qAHdwbveY3q'
    'f?XfElVnSG!iP#m=u*jaI7jWC<?10T&Tq|Rj_e0x;n~c&LLdL*yyiw<@n(T0f6K-N_;#um<~=aQTi=D@q~kl;sS_Qr#a9m8%u^>9'
    'OJd=;=pHy`)<NZEWq@)+I5D3tWb$Lf>GMJ_vLf+83F|*Yu;yZ!VCL>@u8y8|xv$o+NV_w_Chq1e#%o_Gb2_~Uq=HL4#}O|k|I#Jk'
    '9R8JUyfqhY2pGoDX)O${)`K?bjl{cK37YM7B!XoDAd6>D>K3FEOAE7-Z25>X`<-Sb2WsBfbUuD5Y&E?gzTh{NS*N>=`P9FKy-=gV'
    'NZcO9VH-lR>gJoE|3M<Fz&PTL$aHePDiD-a#?eVf@(ABvAJHY}(URcjP{KBkFr~`q&5rq&E5goLUt4TadL=!({I&IIZp2U|e>f~h'
    '7}a%NoXfh4tG{HhGIcvxgJ1z;bf}xZ@%RWUR9OnX8D9p*AMSz4E{Dj<pP6_QorwOVtH218Y<PHLFxjop!%D4kE_(E?pyZ)IvUK>{'
    '4jZwxO}WSV8=_l7tni`J5q@02PVv+Ahxt}@AH-%8mtyYwX#6>$7Bn~-!7PtCSV}O1Nc@$9;v?ZuP_12I?zW3|>bSuGX-u{isiO0n'
    'mzei9=UGNtXIVUU`YK>rd&;+tzsfUzUCy)3ROF3JpU9rdE@cA#NVCm5->_CT`uN1Hoj~Hu6=1RVF;l(OhJ4XUV;p<_fR=S1=vyn6'
    'oGV+7%zf)w!-7m?9Xe!I|7Mw`Qx>*N{dI=peEYa{TT+eiQvM-P;iU5%i}4ELH>GCGkI*yxr&qGrZn-v=yJa=&SgeX4j<Y7MS~B3m'
    'ooqI)CK~Ly{0k072O(+CRA{WhgBb%i$(xM#g#&%jC6##|rSG<)QkUdI!ip2qg&)>L^7VHX@w0u)#5;e@5;c2gu?DqaI7ZHfd8I!a'
    'XilAr^?PfvWv>luDyd4eCv3xaC#`}{z4>UtiOa+@*_b$J+#wSqf-H{6KCr6Z@W@K{agw0HB8Brk?Kf9$--u{jPnvkhOGdnZZvhjM'
    '<Su?>>&TcphO<v!Br|X1mx968>BKsXk3Yqvk-Y2AnG=01o~Le#-j!cO-`H*#K2ZlfQQJ{$ruVE=_Vk+4@)b)3^Ipkt|K3gJ9=zHk'
    'l9CM-P1o7XcmL+bO23Nd@A`L8v}d+Dps{m6miA%r@Km$d&Q6Y>I42JuUw##|Y>^=b-(G@EmJ`vh$U>&~%}1!xt59?$>R`#jLpMu!'
    'u;1$OfibIj#{Yyn1LyFJa+UcRpCiSBck0Y8>j8dbL>9B`$1PUY@&voG3Nn7%KY<-J8gSO|6iCbufiL6c0p+)QiNzC7_U+R~RJG+h'
    'ytPBxJo`tkrTd(V#o^~uI43SlEiZG4u~9F7&9!?R!h7y?j4wH9BRgff0pGOtwb)esGF!MUfYEfVU{tamfUQ3&!IWGha6ik6$v#(t'
    'Pnzr^o+X~xb)OyDA~6$6i!a=%%Q|d+J-p6x`=bPb1~e*7d!AO7vu+8`y|G%vJbEm8xpAo|_lP3@@WbtVTcx95SztcPKH7}e8{NX+'
    'rmVvmQ5cM$&<VazTu(~N2Dl>&`(RH72J1x@Xu#>x{CSLPv6^E}No#;9XNhXBV8@aaffVTDUMLpu2DXWK?gsP3Qpbu##@;}@tig%D'
    'ae)y#<?$A_Ecp<={#O;>=#K%5o-YFPzeEwYy>i4OW+7zK`@!Gt+t8<Of$geeO;iq6BHUm}>E{?kdoIH##sg#-i6t-U9s@0p9PoO+'
    '44M1Vo9THNiaXr1!T6O9;7IFd#sEYD^(ue9eCj$zZ|)q{L-7uqo)O7kUSGkyNb+YjY>jPyrF}xj&-GGy_07mj_8hHt788@)Ru~R%'
    'Lh$Y-7ERB@ihKWoYVDb9aET?rqs7>P1YxUDA!~6W8b7kXEqZXxmVFj1%UIZ5W-e+wi6>0B$#zY*WVB&A-oM$xmLC{}($Z2uC(*SX'
    'd5@t%g9LrEZy!++)wA(RGokW4NcWGNfv?RS$oPd(u&KljyTt>>xg!xAD7}tne+|R?ecrH6gR6lR8^cuFrsAM2()h_M76gSAqNc$I'
    '$TW6J#a7LJ+GITd=eDdzx_70h-nUWUJd;QC_qw5uKUu`8s2|qVYLgqrPSEhtF!u4;j2G~h0q@&d;KAsAFjps^y)(0mjWSdPmg<S1'
    'hIz}>EfV3@$>VHyNPj?&PdL)D*)>GLPs+9~YA*WCv!w%1s<HQ(6Le#w4jQ+<K-{B$8W#VqBreDI5jVe3lK<iqdF^wNOw2hf-t+Ma'
    'Y`|~$acirH|Iz@aGF}B6{2GQUK?|~wD?tza&(Sf5{d7^iPQ}o4O{5z$9wj-;!PQsyA%`?Gs;o?iqlO$k@<bi#{b+zU=d6J$OVVMQ'
    'Oew7V8Hp>hb4b(l=dAtYm(cNNG>-OH5)XvNvl|v%0e&{;(2Hsf(qY?+(q6Q%SAMt9);tsHYPlF4ba;<W?Ny{)*E96p!U#05_YW5D'
    'cBi|e4d}`8L)hF}mf9U(N}dPHqo-58i1(E5CDt`QB(>IrzhB^r`vdC1_Zw*_;Ph&6;NCWr943QeH`Y^f@**mS=Ljj`Q5XA48gu_6'
    '+Hzqftyvh0q;B^C*=-8w(m);fef2Z^na~EF#mYkE&*kKP)&<aN_!>@8Fc+Os>KDgccmdqDXFws_gi>n`(MT17#$=YG=?#P6ha{jk'
    '#%9}UG~Fk@+Ov@XTtu&k%z<jZ1c{KTCP#Z?VQ;KFwCyv2u33)c&Z3FnhS(X7Xgmg+@0;*U<?48J>2rL!SCh(2PKB~=s&r~aJ`DHU'
    'ijLcFqL(eBkZz$SU6IeN*r2nKPB^Gd`}Y;#^OeK+jZzz~sL#dT58r{^DN`u(I|7woGN*^{&m@oLv@^CF?aH+eDT>c5krnUPodLJR'
    'CSrqIQ*F1`NYOU>0!`jiM&INH5N7!ys5Z}>T$YMMH6f-n#nqe|7c4=C*BylKR5sF1|EY}WUJLeeiwrHZG9)*LGI2m}Ajo^$&xv@Q'
    '#m}(l5brH{0UmfbV%;C@DB5fi%6E%I)!EO{cYAf}W0OEea)v>iaEK0P#8S`4S<s>T9SB(?L$@rbMcYGzfDG`3UL*H0v2%udXN%!G'
    'ZU>eJJvPFl68zY$eq!tPNpRKaY7i6c$_gqH(V^wzXq0^fHg0!Df%?Bd0Y3^GJ-khwoiD)eX7@q3Mh%KL{EB{zc#x}}|Ddn>eX`D6'
    'Nc(Nw>Cs*%BzT+0`&Tzye$jN3NI5Bqd+l*N6Bu9#D$;F<<j@BAxK)d21&5KYzm{k;HG|xW3#I~-HgGs)23AT8h0*2(_>uky9z5@e'
    'fs-OVx-=4{cip8<HnO%(>;=N9okh1QP2{u-s<~xLTWqEgPxfTVS%&;6hVzxKL!h3EOm0j>6?)r{P8?zO2PU%TKD0vF+;6BktQF1P'
    'WdT1wdy5$t7c#wJAN-Q6OI13|QF(|7IuU#r4Mv}&{o69j7VV1`S#m~ri~P=D=UPQ}_rc}x@F#{`smVqEUPAQd)=UJ~r$g;oq3px6'
    'yWstUfhe$d6Z)rALvxza(S?C6u&&R5PO=9mxU+*CFm|Nhf+A>lVJfO0tl<p4oW<K4y^VL=D}$x`a>d0*f8xdeeFUGjY0xHE&Gx$5'
    'UogR95P$`pB!P1r8xJ0WSM?6i+?w5}In#sM_>5ArxRmZxjV2w|6PW25!=yZVC*8NjpQIjd6qH2Bh@@5WM4#34z^R>I#lcGFq4Rhj'
    'Xtj7VEaF{6XIB?OxJ?y&TD6*Vb9X{#dKo@mEmaZke1#eZc%vKdhl%Bq=SV8*6KU@j!Bo8f6m)}yr-JH<_H}XDF&Q0U{DR8zK!q6b'
    'l<RrCV9!S8NxdO#%DBeP657Lkf+@B=Ulzk-+n1r+r_!LmDvxHJzd(-69)s()9-#TlhT;A2M5OpD5`KF#hcxfnjk`@^sq)9ANbZf;'
    'delvm+Y+qE4Tvk`-IRUBUpa9RPIY<(E=|0KVc|-+FH_2P(ANw)jMqo!8l91MNfdQn+d*VbuEttxE8(@;ORx;zp_b2Iz$`sGA$Q+l'
    'P-T1t1w1MxQMnmbDQ@95ea)%dT`NoYxsLhlrhy{y@OBkO5r?wz!zp0QupZZy??Q*Ahv47q*KmB*Qh47!4jRWKAcNW05lI^%z6ND*'
    '^W}W(vfu@*j_-x{)=Z#=n{{!>+8d?sQ#O}(1r`d;X5@)w?B_B6rWCQ&c^%A)<tbo;(KB(3+$0znP|Zwqzed1Q6$a{e^Ly59hRY_+'
    '1veGk;qxGA5<8rTvoBY`)$!NJk?-q~L1hU^SR_H_P4c#ycyENGw1u@<;;@6y9*h%*dQN9&d1deoE*{2y?{6|GTU%h=r&*+U_6Y1f'
    'b{h;O{Un!jP2pNSXL=(-gBB%C2mLV^hJ{U{w~V>Kg)XKRu#%O%g~`Xu8%m#g$(O%etR$@Q(iNXw9K<FnEE0cjbHJe&Bk@?>DaKYZ'
    '03O?83zz1(pj%${Oi)rkX?&~=FZ4^{lbPe;mb^TYs%(dAks=+MasZ99u%kl>5=iFJYpCh?wPc=rwcr9Tt9<6v#r#UCL%cM(yKHn|'
    'Hr9Nr1*aK*2j?!hLp9CgVAgy~5|R{+{*`P;D~D$Q_Sa;zxpyo5mSuq?ulB)g^*XZrdj<G8coMI=>xz!t)r1R{ms@_1=i2Nzyo2+r'
    'c@FQXw=wtHf>`$TcwHR0Cmtw_wt_vL<6zh7bD)iL21|{%MKa(YJbC&qdE2iE_nyB6i`OBv)Z2?_W-8MjiN)k$e>@e>Y-TPlY$0l{'
    'lS|JP%ob=E&bM*f6e8-(d@4HHai00ro(Mp2H`AG>3-*1g#(J}6kw7X<1HQSEwca<-m8!k;ivk}_GvZMBNKLfX+ZU8>PenLG7kBQ^'
    'CSq+_^mU<v?U`FjR?Bl^IQ+N^<x{?Q^7@P>i><%u;5TM>ShJgoOje5{=*LN9et#TWxvGiC?2$vAP4Vbntsh<W^a^X$<_db^Tv1@i'
    'd3bixIp}lpG+kS;nvO`^C3+6>6fI{;m#C%-=6638JkMRsdpa6q!{(k8FX%B8`>fT$0ZH?KcfAqe>|BdKD{Ur!GtWc8pn{F=)<i1('
    'Bo{BgFdON*sG)#&!Sp~u8VL<?hCTo7S*g4QdZiIcmLGAnT9eFh7AGyTxnciWbSz|=C^UO5fBJ|5I6PAxXZ>je0<T2I{pm~AdebBl'
    'J=Gp4Yt4g`tWxOPSEaa7eky#SIvu@k6)_h}TZrBlXFMaz5x$<I4#h2F_}lpwOREhwoR!6Z<Jx&tST~kwvoI=*A8z(qye-Ox4-IwL'
    'l4bxJRd#~v;HkLvL@GRBa|yl*3uBaWyU>n7IciX%g+k^xgJG4)BwlQby6P+7@}!-lf0{H2<UA;;=B*L<nU|E^ZQfCC-4Y<Y(3-;w'
    'jniNpfA_GBUNdm8zb3=IrOWoc)5dx-cR@wOJFw1Liqwehk?2e!St|5IC-gs&tMO9_ekf!=2JHu#y-Kv=m=%o)RVm4yf4pqU+>|nh'
    'xAx`2Fcq$i@g9+<b~4|hyNNyiMT)tyHH+Qbvjk||G6y~rHDI_l!lLKR<UvLn*f}o~C0dKoIrk}~|3?PM^1X_FxW9wNLm||^a2uJE'
    'qG;(76>F_?e4q7an+%)$TBR~+C0G8+T{`UhzPn7xkrsB+SzWMZ-%>{1+JVjY3xz99UjPd`Ss=~9(7LY_-t~z_udl76M!S89k&7>U'
    'wJVIMh90FJ8*)hFiDQ<xlPj%VM;=+NHDH9Hvd!H1EhYT0v&QVWLcktdR>Y61*2R4ro&w#h)nL&2FW$2(4{Lv#f%~*S!4F!S(05yX'
    'npb?3{1<`JjN(v&`2x5ge*&2u>4KDZ9xrKXA!TxJMoLTk9JyUu3Bu{URQz}9N3OvB9RJO50dq2PCU~%iW!9Uvi^akg@wB#Nez|qH'
    '*e#(6%j=wg+MGM&u1+-=0aEC@;d=OJdn|-o&*GBab#Qy|xssF4l7h`g76{JYSKyYU`g2v3&v5^E<nyLwe-<y=;Rw`vRx@vxBmkjC'
    '8pxFf_;)`S9CMih!v;>mtxe;JtkfD3ncR!oMPX3nzm2a!nt)_(Ae|`}MQYESw=6XKVEvKf&q+FYM5wa#Sh-%k9M>Y-Mr7`uAx`{y'
    'j?GDn$F9-?qFtYz+2EWOoH$y*RC;Q__#`LrWep<7$AuC0^*B@v%HXr=airP(H85zZ!&=*FNXY{)^Vl;LmJXajOZ0AG`T9!AsZG4f'
    '+teD#<;~wGJ{Y%?Z}mP|ysve<SZAgl(AoM7M2xe?!sO+!BJT!1dQOt4Oy$7r2e-(#B+UxvuI==d*MH2uL6gopFa;Uzb}l-qJyNpo'
    '`#MXTXnpILmrrcY(IcXl>sN|+mNUfz88aC@zk&a_mBZh#j%D7`wSXV0j$a+Q2mUTOjoqE{!3)kfct+ELtlj;TmVWRi88;3hYuAlL'
    '78amLqp9XShLM(9KIxV{=^mUV`@UK8zC{QdhcAfympF_3A3qft{`O%03>EP!te3H;H(z66c{)4$&n9r(cR6wR%>j!IZ}Y4KQQ+2P'
    'WxCnqI32W&A<jkh#BI`f=w_>5<kEht<YJdjX<vD(wOqQJaH&kbu*YBzU&*A3uj$+-HdUF)-`bbOsu>-{UJhq@rkd-4Nt!meVE7Lk'
    '9Bjug;RvIpb{s<~hV+YPQ`zuLSf22Q$yihf2R`n%U{>9;68R=r4IaHAu)6Eb`H_Km7K2LS$}cy>>2vi&9b<(IV-YO&K5WcnC*ELZ'
    'H(X>Qb{FAwpH7kSm-mvQ|8hNO*#}fpdVz$I70veur@L*F@z=}Rbi&r%#Xq+`DZTcpyJS{vs-VC?nfu(li2F(Mi>PrP6+NkP;P3i~'
    'SU)n4Kha89{x*&>vDzHquX_h4aWwI-eMfKte9!!|r~plG6kuo3e8M@SN6*fXfnWV)>4%EQ!a8lql5)qLCDRs%TDzI8vSzrW!eQAM'
    'u4wZg-pTD3#33eDOm*2WeuQNqb2F=z_5F{LK2}Sy&CMgg+(Q9|&z6PzqJH!DzBqyR=}17I*Vn+|+6J2PpD)QQI%?+BXKrcR>TEG~'
    'S%;G(I4Y1fHQ=7LtK;T=l;u8qdVxP`7tHz?8}o;)yTx-GH?ac?!kAqpGw~7sDzIv|9T-yl2dpnEikl3h`Ri+^LHmgH;Nx^7sy()c'
    'z_@*PCMu7a<*OaEH2J(q;L@*H>L;UDK7EBOZ==3g)OOxP{C>Hgs7jE=n>1{}zqn&F*q<NE55OD2cbU)PgUjlfMFW>{=2t~nT)qsR'
    'oVyCEhK{H8_M3?7>)llT&f56}ftE$jRZf?@#9o{Mm?f}nJXdZV@`!ujZy#^UpdSC+tNCKPQ!7Pvdp?O8QN8$=SRh_5xrxck<nb1K'
    'DrVX&6R`T6a?s^k01a6M_-I}Ri49RBd&ZQh`eS=r*^3SI-?~baSm#Jr^_@Vs<8Q&1j;F+6dkpERe*}spIzYjx^H{pglkH(r@$$*1'
    '!HA&^xVz95JWAw%Emo(QcT>hQI%OM}+M~7X>GyzN{^TWdg6qZ_Kb&FfrSutny){T9ABLiidEqp}sF6hetcDlma^d#-Pq68Mdi>4('
    'Ea(wPF}tj`fu}!j;-%X+<NAx{IO5zwyo&G7ZqNHHju)D+zm)GVmcAE7UjB`&{-IfnT2CIn#WlB`S`~?AwFt3Yxt?v}$2Pd2WPmJ7'
    '4<dI@_OZ=LFJK~TKx1ecQS1*R@#|K@B`<UEKba=xo%&@kb=GCft~`V%``7T7+>ZrHW`7u6yF&a{u7>phtzhXtAp*PVklj(u3ZF}('
    'v`B}-83n7+$<k4>OzJvF@Ry>)74uMOAAz3Eui=vIiLCLYHE^r*3vBd33pdnRg3;ej;FljCJGp4!j#CTq6cvA9x^@ZZ4444MELeQ#'
    '(m2}}ejia{xFucwXB^$4AZZKl%tq6^Y^c@He|`G8m%0{f(-$W)uw1$WjGNg>P-+&@wz`AW8ZHxq^0g#BJ_jEUyA1~)K_I2uKyq0D'
    'bL5s4c8~f7S4uxbwjXLx)A$3lZiNf|a#6P;B}NHV)T<-G=M7{|&mMH}q%jiddXkySYE*0TCRmyE5?-s=!jNM^c#j-|>$l8<Zu^SK'
    'B0Fom|4I-1Z0?1{G84u6h8e8LItq9!jzJ0EO-bdZ*GT%SfbG81L}R|sqO*(IfnU}i)KQuabB%7&xp@%9R^*WFD2l2@?jb4Oo5+>%'
    'UF68BIFR;06+OEn1D)GX5mz}c^584vpT{ov?1m;#cjgLm+%o}sMjt{hCAuj3V+)nva1=?(l;Hb&UFq=pdh{~t3(E1#!5-o(D0*56'
    'Jf@WmowjU&_a}8gx1@*cpV~f<b4EliJd}VAN%e4Hi-U+&x-R}W+6Qz^qhRUSLv-@(5&HGB5dG6((6qJdnB=ynbXBaX?T!`Sq3iKQ'
    '=<gvVdMNc0NL-OgW=o2QaS8`k#nl7<<agLV-+`oDNM*H#87S0_1d@_=yos~+i2JG^;t5sq)QN;al`KuVIXDq68Rw3)Mi$cpRTXIM'
    'tTn)4lC^Db?*i)L0_YRBjiA<S7TMPu!pd%o<$t+70BWLVpc{u1QQY$eB5UqNS}#|D3w!pKS8dS{OG<AMWk1k^(@f*>E2*ir{H%Hs'
    'Sot1Z8(&TfJ&uwCxeXw4Xd_Ilx`Mj)tI(T+`jpqY3e8z|1)NoOriymT?9$F-fEL$~fP;a=_M;_{Tz_7iK7EqSoduWqqNoP(yqldM'
    'df9Y5>i7U%EVMxqe-9(m`ax8+vWxT%eJ8fp8gchVmcD#dLkClZaHJ=YL_S+WE&5B)!|`1F%i=edFI6ErJSDg=xdQ%myags@|Fr4v'
    'RppnBt`HZ8YQpx7Ex_@V4v>GDfNJ|&$<jx4;<k;Z$nV$~{F2GV!Iz4taMB9!Fx?iefC{z=T9?sfX$e4UwcxcvcNBd;i_UHhq)l(E'
    '(YyRz<osl5;i{0cA|=Oo?(*Xg7{M+xpyEG-e`)WB#qk1sL|U2z{8)zOk9}a;N4KGhsu<>7Kp-fPHH9@hl*o&q+id-AebQGZCR1mN'
    'X_Ucx`m+21QvSV&91omBPZ)Mt>)yZ0U2;;%hLPs83%~Ff-F1&(Wz7}1A@4TYwY3(S4NXVx{1gbCcjEmfsd&aMCEJ_p^3nP@1IGK8'
    '3^C};<?F|ug|^9qFsx(-V)-Zk<K44}UBIFJLBi4$$0H()dw6y@4sXnkWKA8GK*v;jvON9<I`m=%I&(b~`ob<KQ#Fa*e$NJbem#R^'
    'x$$Vb?m=qyJ_ptP3Wnd{O#1rw0_s^(PP)1-(Ql3i>9b&4^yNz;C;Fo_uXMsxUT1thn``+{Y!J@k(qRo4vUoO}E>gE;Vs^oG-a*iI'
    '9DxhEVt|7GDtLVDKAJyjf|8?r>GS1^6=|yy>Cq=%@a@-1xF*hxT=^G3uU@=IVv;WjmL7dA^m1?!Efs!dM%o(02mbRwo1RTD$vh4&'
    'cz+eG9C`r%96tf&y*>hcSO6cZE5Z9~K2l4L9i7_Of}#(f$E}rJ=uH)c<+|(O4<|<??{)+}3pz>i(rDQZ?<vAXH+##SU2??kOJn#+'
    'gX4h3KQlOlbg`_KH7xLzx7}_OhF;WerGj&l(A@|P+VCt7pR<|^rvHtj(FgxQ-l8+eU|KNoZM;s5M5^T81b@0ZV-Z>}ao0LSS&e($'
    'jK}3o(BdYHJ?H1|0$9PM2bgXf#4p0vz?z^=wCdRgq}pvwO_a}~^A0X_x#J_e!@rZQ-tY)&(-i1Gp@atSoj@gf9PsbRH2lRU4w<*M'
    'uubRdt)#YP+5|c#a;JNV_~p}XvfXnu#LdzjjCtk>_J~d|*kqAK`ji6D>wn{Er+)#y&@v77E=z|m|23fnr{^I36D&S+=oP%#aRq-Y'
    'BCs&4A2PFzsQa!&SnAeNI<?_kdAI9zq3^mpvDRuc=1Z&+UOK7>9PT>->5EZJ)cADx+n5J!43EJvelJk8e<9AF%Y$JC>Tt>mXUJ_o'
    'gFRQOlkcAmX~o4c!u7U9cQuv~kMnW(>VXwjTRS9dc$P&r`de1>?F6U9S^p-m60fc@Q5W;@y1mkj&Kfzi$Hxpf^^T`+pX`B~T87En'
    'l|C@=_<Ab2;u4uGe#_8VW$@Q2Gc;er3Wod5r`;Ok$kgm9^y4w_Qm1U~^4c@s%VYeCMU8<Q*@v?;#7d)v_*r^3einU*nc^@T0&XOn'
    '^K1pZpSJ<NIsTG-d>jdXJktaouI5l|<3nn@6i8vHJX$&wjh0DCQ`?~@a79o8%<HHxiSEf4Xa=4tU$tim|4&mYFW34dJGQO>+a3A<'
    '(p`+9<<by1p=A|(Y^y5%K@TJA^LA*9&NDE$@H^9><x9Il#^AlDnXqulI`mUvfC-WQ2A0k>LRr~;Bs4I|@^PPrO>*m94qB5S9658H'
    'tETu+?7?ehXH{+kU6W;?-ua#Iinl%N%Y2Bb*(5ZY6a<Uoj7YcjZ*V{=9&RX+N7MHIAfutS=>3gz@Uff;HE)xFPEQN*_-%zHYR9_E'
    '96wQxea%<lw4+BwZ3m5+wXzGqhSGT87PSiG&q@L5Ial%A6+Q5rX*TKma|0Ethto~$FbscoogSkq$h$EMx{ljSW$s7f56@;(?$M|4'
    '=wmrs_kkcwC5JT5pI;}+?b0Ulzj_NrmreCC56{Bpj<TRpc?P(qcz`?|Yr|ER&CqrOf#zk&XxrUQl-$+>puvvcs<;;M-dQpEWeCPf'
    'Z=qr0i}Z&19ICVLGVyph!>S@af-~Cb&56EYE#euL*%Wv=@hdJxh=Yup8UHpu{`&nN&_AgGb#~k)7Spy9L%uQTs>w$8UX3HarW6yk'
    'Xf>K|a0->)6M^;z?l@yn6?wPh4E;XoD9D{|UK+C6L?HX7PcYgb<~^-l#mn2fjF%BCf%jgJ2W2|Vxbmt5llN*4cqP4-xbvKF!;j_U'
    '-Q;4l;a?MYbK8b+j2F_erApv*;B}I_JOY-c9mmU`ZYK@=x8Qs6Q%j!)OOD5`a%;=9Y@usF824FdC;!ZtH9Ld-$h+Fs%rlH!!@dc7'
    '0WL=@W!i42K<`88aBlc~w$J`PB3}>Cd6gyb!9-J-@*huR?>&gd97bS&uLY6#<wW9=+e)^6auakfDkzQpUTCw6y)K;mO+x(B;x9j3'
    '?h!kyKpEdtO=8v$K!ywsF^i>sGewy#;L<*Ivh?CG)C6OsV6iN+*;PY^F03V2->hbBKF@%1yf$*qZ3$&AOUyrUU~%cY4RK|vyn%AP'
    '4<fE_+e!Y%CtJj+q6*f@<~s9s+kG6O84DWfQgE8fe7wA6Gg&-3j;Jnq4UfnR5kLJ6Y;1js-+2MLSv?E=I9m#xcdVn^iU8W05K{Qy'
    'bfVRL`_0xGFVwmJ>Xr%Tk4B19Hs^@dJ)@X&`S%(9+g};aFXrIEz+Apha~*i^um?0ey~~LC2SA|vJGkb%2HbCGM5d_a5S8+HxLoTY'
    '*!=k?37UEdb}v&ek+a)UR(XY#`jpDrTv;Ajo}W5hEXQx=7aj3rFMm1D`?<f4|FMMSJ7lUcV>fq0fA9`ec_$E+g!Pa{NWijt{b=v%'
    'dE|Dt93+<|5VKAJZT;my9|i|d*+m+b61O*4S42x$&(6&&kNx_?<{2*J&*0n;`w!1&KATO$ZZ$I)MaN8@`}0I5O#tA#plR@}<P$b|'
    ';Vn32{sHp$_C;j&GLC*VZHMMBKY*`&uW%0DO}QCL6f6uWiFSNi_OzhCtj%X4H}i=!_xRoEqCJOg_zO)U#s4S+Zkao?&B{x_c(Y?T'
    ';=);sUYY~XdD?K}zCQ3yDVcc9Y{1Xs2a$Q21=;8rOf)u^;M_tJx+UQynI3t_QnR_y+W*ryPGQ1&;nOX?<ymVqcwh8PMOWnyiH$o?'
    'v%7Q-;e@~;wqUG}uPY%%G&@(bdp8V$6)B10o8utSRk=h=TIZn!9@mId{!}traUSn<N(bs$pU7Fa?4q@W%B3FVbtP%rjBIT0uMm`p'
    '@<me$?YYqf3H%Gca>a*_Jt%*@a)cjL_JXnU`HmN^PGi3}dlNg0jqrDo3G6D61uJF@!JnJtE5h#_M&bUDjx$0?`iK@CI+$X<ZvxjU'
    '`AShqM)(DemtuAKseVgd)IS|w->?&Z?dpl_-_0Y;x?jG`Fa4Q}=9ZmU|5Ossq~R%kxb_C9Tb+h?>CeXdf1iNSdvDUE?TN5HDUqHI'
    '&4CsTx9HF+yCR$R^pa~ER+K~<P7+Ak=?ZH2?KYLquk-u{dwBD<9Ofm@^I)Y0?but#1mcSul9?o<L`GwD4|ekPhE*MXxFdUzX}=nQ'
    'x9ruWH&b??*R^#p)SwUAq{I`?dOPz6Q>!hXx|CUdeqk%9T|9+5^6xXZ=(D5v8Eg=1Rmn5?(T;3fekcR>@4*l2w=*$M!tjdlNcN45'
    'GJK<O10<+4Fc$m*aAE#+>@asWGG8E1x;s}g8X*yc<FK~a5EYefEt*~`w#eX^*$<T+Iprr3bjk9s-nz#B=oKciKT*Us6<-r4%NsJE'
    'EG7OwH?e`&bU3H&EG&L416S7@fq9a}_+a}OP{}EUR`GF2C>2O<99BY8{k$xUd$CoAN3jKaw~7;cTt=8QUQ$$iU6S9wyNCDJXP!8*'
    'axQZ|Y8LN`bhFJW_a^b9O&Yk<Mh4<2HPBY(4DNT<u#g?WvD%-2cz-rCVrh@&UGgAPN;OejHplGf&vJ{GB1_A#bLnNd-~7s6+YfR7'
    'H9MBulspw_WnALFmm0@v4_mQ66In)nSsCN|<t3xds}?tZxQ}JdAIE#VmlBeF3g~vP#chwDv75U*iBry9WIRIwwb@%0+C6D54vUd1'
    'aVx1WRgxXF4lJ`5&RG3kIO}l<_v?>z@vQzM%({$S{If?@+2C#O_#I16u?wF$13ytBelqGVUb@wk6sEd?4^I;Dq|9WTZ#tj+FxEi('
    'jx2z~&^zC7?X@D!E2<?ek0*2P=`6MK>RoNq_v5tCG2sT!Q`(2$=iSSNs+OW`m2RG9!yLR|JYm;(^YHtrx$MG2!A!=AF-AYen!ISp'
    '1^#a<#Nze(DE#diI8qmn-VOlM${{s#`<J$s0r3k3X+I1&7vDG7Y#U!JT$B4sbnM4+al-wXeEl&O-b}Y8T=h#qjD^}GeuPf1xZ+4Z'
    'tLXEIA6K9SwBz(h@y-nB`f3(=8!!YdaXo0{d7`aL7TM|r-bFEnRWxmxAFXy>htkyuR57V1)_SMNX0=v)tL`o+u=8iqeYDuOpbQ^e'
    'q67l&alz}WtH6N5ALejG9CJz_$8%a4!aAD_GZvbSVwwG;%+aqV?A(WjwygALy7=3B6l0fwCb|03&fq>W5PJ(gtho+9UFiT@r0(FF'
    'NL4oT=5gNI&`i)e8iK!^48W(jT)gwHBGw+<!@8}G7hU_!W$w5?VD*}u`0G91u`9nQF@KCi_}a+)iqM!y+OnsNykzujM||JGt9M02'
    'vvM2Rw%dtuUucVNx&{!h@H}E-c7yb86#%Ba9T!C~%p~g^@Zxwn&h*p6D^A>F`b&y&T=i%67JP&!R;RNz!eMYrv6{*lRnkNHG8N+%'
    't5lqIiiQ6Mm!sIwA!7d4058p1O$*Pv!ugY)!{|LNFm2f!D9idlU3ZEbTW#@}a3y$aVgUwL+A%F07a-WX1DF>VfalT5VBAbgFzZ?g'
    'kPI7FVG}%p4r{4W)5nlb$sa@2q0`akvYCi~`#-nHm7yovwdvMI9TM@U8oWI+K!#H95Yu)$(T~tL@_>|Ko%NI8zjjPO;A%F&xsk-T'
    'Uu3k^{juFyNvh)ZfOeWaL%L&J+UTfEIrpYkxU|Y3pJYY)=Ykz|95q62yQZLjm-d5js6x*soriC%-a^T^6WH#}b*Rx_0-{eJBn@G;'
    '(1p!n55#oB8GVXak<k}dWt1@PUTd-E=}06a$tMc2-_i9tTkvhoeY!zg4>f&=rn@dYKs8B8;@k*A&;3$?Hy=sSw#VmaO>_o3mDxqk'
    'N~e+&rz3#LUlr<k-IV;fnM$N4FDKFSmh+EqUId0GKgP9FGtiuS=isc4aCFQbAp5nQG$vvN4SZh-rAMr2&A(<;9efXkPhEpd4Rg?T'
    'j|Xsm%qw8$b{eXID^TUfd%SGpCfs=VD(tA)3M<oY!}&)xhz74Y@QwBlU@AWy`i?z9r#((m+o^>p++_y3b50S~SzA;%R4}OcojlTB'
    'zZ%{Aj>z{%hG0)b6B+rJLx!Sd;qDf5VDvd22xUy*j?EK+i^vqpJXHmLhx~bVi{~)>j0%u9{TtcU<OZYab!g$zAULbl7`?aTqhlX3'
    'QP{$ARC0QbZOQM4M4@pD{jSGA`S+gWVuCfZ>g`hyH)%Ss&;ayGbv$j9ZU+a#f{4UY8F-MNTweKO8ei_NlW^B<bvS9(DLkV>&vs^)'
    '7bzP56W!Wgg}zl8kSpQ6c(2j{nDeI$J(83m;X?{Eq!ppwQ<s>pYn`a%vUCvCn!#RoSp{DzorkO6hZBhsD;&bO+9-`CiM#7D|A%HH'
    '*u{U(1|Jop1)1JRR(>xU^nFL0Jr(e*kGk|&y9a*DOr!E^Whxvu=0e$&eBwto&{^~bnvxMmk~#rS`6vaqHd&B1=VEAFbPVc#kmOp}'
    'OcZZ_zL;;(sRVCI_5;nl4xr|D0j=L1MZTLG@%|=EgH^iTXr2^9LU!lS51R(ay`Ver&wfo?&a=HJ=$$8dlCp<5I7QP{E0U0<pCc;X'
    'H5X-eSCMU13PRs6$-Gl9!-Qqc<G}o>)}WyK5zAkF9=gt+h82TPvr022quUcFBZ&zf==P2(JkoKV(cQcbsB9ch<dw&X4OXcUZJX=-'
    'iSA=4DB~+Suf3P5XB(4O3lWVrZ?_)Tl_4Da{7x`qyE<#S_9|brehB6iU5CR{gs8Y9ntZ&z2KtVEhWpmt#@BKqY1{L0wiSNis9H&l'
    'OzRlIZgn#7)rt+UeMThdt&pZ$WOL~PaX6~n{+g8BkSJ{&*vT{fBN7E0MB{sbJ?xD?9`Mp%Kt|{1BI)e?R5IC)NZFr-y{q?w*LOAO'
    'z}+asw51}`>8q&yqewKnOBY@=)uF594Ux^6Z7`<10bRVvp)Y?{!!?K8InyrI2-PlC3xRJ2+li&wQH#s?{Z9p0ztI3*TA^0)c3uML'
    'JNF5W_qqnVGdS@5iFHt&9HH&-Cmg@gomP&YRPiQt26g-Lnu(caLLaRy0;?Bqq)Mkgk-VB!f}26*+%xneccN_r)Ajk3_>SNt>>Un*'
    'PgW(tak)1rpH+m)suIXz+60h(_d9$au>}4MXs5OZF;S2IhW1_Qh6U3)(SbW($eAIEeV@*xVU3T$V(dZK=E}0C&p6yDRR`{h90~U0'
    'uSJZ*urhGdH-gLOd|`DrV(b{3h-iHW3O>DpCabPQI_(pP3`xV82MlQU*?9WPR0VYo%t7uVEiiYM22!3-0nZp!k<CG~QJ#8(wYij`'
    'Fm1;<;iU}@ypNkL_^Z=uShYiipzg#EtXT)h&b`Vg=>2s>lsssFQzCLKw<7s>i-2_TX>5CqK&!Ed(A44zJvQ|--1)(Xa39A(PZW$M'
    '<V=EVR~T5lnmN0?w0o_vAT5fYcq)qZ;7wsp7B_(TbHuEwn;qd!?j!f*;*qi1PP))#A}qaD4zwdWVffK|$b3l&zFC?KpL?%D^-UY0'
    '<r{TU9Fjn!9oNx+|LoC3;r`-y-|059&iZi2|0@@_B{?#C+O}aYiL=0GVHUf)Q-pU!iJ;q?Afy-AhCkbBA#u(qQ-73!@T~#-8*~#^'
    '<`yv1zDrVp&3V*ZE{_ZwPLWGX0^s<wmzi-MGfQ`V_{^!&x?~d^>mY8H_vfoeNilU&dU$SoFF5ohgPn1;gG^}sL^=lNptE=1l6L)M'
    'C>s|=exLM2s}@B<H#CbV{0btuM;%dhw>g~sO^Fu%S^!@utw)<a&9)k7(<<MtT32q+N6Wq(S<3X9$}+xbpBR(WhoDKZo`3i3X-4!Y'
    'lN^lMfQn!IAX)Ke;qjAC$fpl+tlEzG<X^5S?D9x~iTQFU{c0rIyniE^!g)!qNX*ABDjg-yl&*0Sw0Jh}(f~jIbtbPh{TbW7=^8eb'
    'NCSTdyvWBjdqK(|3**|g$mBt9q*~;OCQb8%UU8m8bW!2ITYVeWN(`_cf5uRgr1=msMl|)#FL-2V16{S9we*O3DG=jM!Nw!kL?J%W'
    'f{%tS{EF;aaXd!@On78M-2bcNuw)CI@ZlT@8r4S8D`&tf0pZ|yVhLC}qY-}i77ojnS<}><*|g9@f=(rJP(J>@pSLv_h_B2kIp33J'
    '-7+v)5SGH0H;jKS?C@X6@4wK@yw0fx%aw0qxj&;I@qslwaqKi4JElV$OyZF}|2Vx9kqcRsI+~ebi29xlLj`0F6a6CC_X&aM%#92v'
    '^YA?~_ZFDzOur;pI?KVvG0uSh>YSoT)T4>>oc(eCID62T%fk*Y>hNC$MWX()7;Z|v!R(1iKnc_N)I-u34mOzqzfmqy-ZMf@ChE~O'
    'C#IosZOKU4ZyoK{_<&cw8@1%QI0}l)&Xkq(YKg{qzO*TVo_v!FvMgsghuQi+hRegP#y5=P?XA5j6_TPo&N=V<JV~-iDJeusBr`?I'
    'XlW<ysYTJCUFV$ld7e}f8PSrgghC;dk@frCf5Cm-*L{6IpKl3^Zda^hF3OpM%(f?3I?EN=va+!%M9|+N4mYXYM7>(q@x_EV7_hq)'
    't6e?Ec;8O~245@5;wS2OcZq1jw7rz|xl4A|#WxPHQ}nm9KZs{?UKihGba;=ce~}Cw%U{F98-&rpaf$e(Yd&Sx8H7uGZ^1{W0P`jJ'
    '3?4bXo=nHZfF#3uQ0O*=w@Y@Q3!lC5YVl*Vx;Ec}A<9i_n=KkLRNJ`npo~?guSAKOtze2II(fdWag6e|U&zHYnwEM*_(8QRnP06t'
    '!5*7Sl;G$Ms3HQ$?+@Kzer^!BkfjB84HS}~gOX%RL@`zqyo=;^H`KpgWN3YQgKFc)CyuP3%-h`U{U!VX^ZOiwAB0gmm`}|d2<KS;'
    'vZP~ec2K9a(>NOT*J))76RZ&44608S<AzNL^zBK-A6<um$pt<1lhuaOl{)bCN=*{?`bwP**U~B|V4Ky&*PTsGdakTXG5Q>Z%0e5B'
    'gN4l2``4JOGo{Fs?}#2JxgnoV^XQi<*YMnvCbUYk0sUEP07gV_28A<m=xewV{Gqyz{86)D5?-w!yJcgb+s6X)T~{|X{w`2zoCqwj'
    'iMTq^d|_7tf76OwJ|{7nx*+X}vX(#Lmn_qveZPnEBbS_`ooH3M(w(9=>^_0a{ux54*9l0fIuyiSvjQGf33!wL0BT#c4gdXP53j~g'
    ')JdkVwh{`sW!a?q$y#<#zja~nHJ*I?d5)Zx595$Hk6H9b7@gmzM5z|0a7^y#|KIyrVCMR9-124uWZdYakDi!>yv7vVqy#{8wgSm?'
    '{DNif9wWYriNxOIlR5jNU1P(2k;b!s8k^_-(6U(>AI`bpn#>pKlB4pxXVE#IYS^3fO{n6vdDQnUm}X{e04bunsKGi7+*ORk+EPA{'
    'KdYSRmbaoi<;pnop$ublG@N873X_DjM)i@JxmGgzK32+-KW%beb=edRg!0~pm~xVL8S`MI5o&&>h}z1dDLLb9=-%j4^mI!Ob8Gf2'
    'U}_2Ik4a@XdL2#sWsX6ucO6vF%9DUmxei<lOR#*bB$?;6#KNN}t?`p$RO9!{THGnu(&kbBFqRC`<$7~=^XFbzPRZMMGl!OJK@*RD'
    'v%91PvHkN7^z2XrjkB#$O5<F-|8N9O89D}0n>XNZYoR0mXF|)vBH-?)NIHF=n9a*!HON;v*U#X;P2Ja@TkS~cWP75OJZG`ne36~n'
    'Omc<{mEbJS`mOr^FPYZT6TR2zvP4C2F|-`Fys*YVz6$RM79k#0Pe`C;A=I*1O9HOAl2c~)faS)n+K3f?mNGX58ZPhBZm!>5ZL_c;'
    'hkI@w#XEGwlHdF9Hb3p7J=5}a7CO33nu^~dN5_pUq$LXzXt%LpG+UHSOWpl|YBy!${N-zj_s9%bFBn6NIM=YGTOhnNCTmLGN7l*w'
    'ET|0)TG^DUtkv`=){mvpZ^z#FCX(G1CC+=RaGsrd|2T7U??YCFhXxffx17>d>qg)7mBH9QJ)AB)MyVTGqEo`cP&jJ?ncvld3ZxYv'
    'pDM%0zD!p?_PA#@&)uNjc)`sk*OL+~S1%TO*|-@W4fgPV8rw0~4_7k+TTJ;r10JYd*^qWPYKxxPcQJY&#_51H<#Z`kL4RHMk-jmN'
    'i&#P0q-CudI3-d?e+`Pj;hVMUaxR^*gt<Nz{p`ioZ(0{Oesu!8@yQQt^Oy0Q==_K5f*xxIk2Et!YnD*ql7Ke*IfwpsARNT=*MV_G'
    'LOpbLL4ON3Vy^&M{8b<tNzJJyW6vZ=-mf=6u~Nf4vLm|T;z*FW)uwCK;n4}rSDfT{gT@!wu-b?<-T$RIw@98d^iPiS<hD5@oy<^9'
    'Jr5bm*A9qOv`{a{BI$h+*O1FG1?=Rt1Iah(&|;s%$oiggyzY|;6u7v+R6eP=?$`0LI<IR%jsF518-HrwVSUV3wCPnT<^4W$jsHBH'
    '&AyejnhEZ1r<R|};)KQzQ`?8dQR&@Ow86p!RZ7!Xb*C<<32b9d)<&cGdv!rUS<C-D@IG*4nbzzSiZ$P=CU4<4IoGP7q{u2x(UL3Z'
    'D$85h|DEL&b&a#HScBSL?M8i;_F$TSALXE;BIa24a=K#oX{0ad$mk9jVgY+$u<g<j`m3oQ@8J6caBjak<S3k=C$zMyzZE<%W7N-^'
    'tLB$l4R6l3^nJJ4`g;A6<}E!1?7l%)zGhqmH;^&r=2jstrJ2MiZ;?m-slOOs!8GRUL;>CB&qmvYmGNio_w=OUY<ioy3i<YIBN((z'
    'gV85kOxy!CYS$!B*0plwo8rBltTrTBvzRSaTy52lyunB>PIkf<_8H3rc6t06&Xi*jWl(mWy7i@+zsG-)$$RHP*UCvC+fPfeZH5M3'
    'U$`Dfw@u@Ky_cy)+Iyfay~_4TFAvr%Ziih4QE=>>Dm-e|1B{I-@UPWDc;o(F)DW?Y{<G>e<6!5*W(8ExJ~D><jE-3JaDFE9tEqyz'
    '6S0pnIPs4odPS9a*C0V3*;Gq;Dt0g_#j#AQ>Rj7HdY{O;TR(~Ku_{tkAxe6*XRv8QBnZ+k22<YswCE9Y#5m_r-dVoP9GhyiC|rs@'
    'D3V6Us$_ExwG!r_!g@xAH1b<UZgB#PJ~Gx;iHwAMH&r!slv=FSPG24~wte4ymb^6HLo!|~w%l6y7sDUH;Af=|*dA|2i`lFo|4bI*'
    'DyL?U^tBEfIIE*sn?9hNRy&%X%tbMj4=sCUBR^!r7?aWWp7zsxMP2N?i>8Y|GS@f!L3<u`!y08S8E@i}SCpZxzli~6&MhaMYwm(b'
    'B#Rn}7o4N{k6t4C9rxTX0nM5z;Qik@U|87@?<q*41&Apc_)<=N8NSY`Y0W|127R2+;TQC;nlsdi&~51b`drk0S)?T-|1Vtpb}85_'
    'bQTVt{Xo)q8pNtsl<dNRB<6o#ecqq~1?vD#UALW@vrU=U4rQR3Bu}I{vlMg*&ZYx0o*`avH%L54gC+a|JYA=NS9PS&$M;FXYL5=G'
    'Z}Kx7jCKPd4_AYWfqJ&DQ-9;`*U!M8U}w1UyEgpQEJd8#(m{>mTWq5z25oXq08_!c^f>Uu*$=bO!3#@4$g&ss<Cz1vRV)*HnVt)r'
    'XX)~{1b0(r{pz$wYBW*N6~~7oMQryZ>4UPbog`mK685`96V0oYWXJ5ASX90d1}k@f$@p|Azd#4>y789YHMkHn`U`-jVH3TnU6J^|'
    'sbNxU>wxr5OH_VmE5}O1oX#|PL5n11lAvih7|w}<eFg{MNr54fTwq2fS2lox1`{Z=<pCUjc7mMtt0(MdSBTBQ5>P*wgxDfG!RNVi'
    '@aH`X@a@(cbid_qWFFs#`Ibw8d0!mQ<$XTe_3|59a(*ved-WdlFF8e`b1%Zb$3&sz?uUS;>6QyGMakz0VffMvkV5Zvbj3dx9JOcz'
    'v%)fPh-@Go^!FLR@>~I3;Qx}I_hyt5^mu}n{PjlyrCIFzA(yD*r!S$dHSHi}uQbTal_e{*9Dq*DUGQSFEi|5!0W+LLTaKh_+D2Y;'
    '=B!9}hi#M;{&=|yycDcvmV4;|>zf<FBc3;z);mDn$_e6~BXYo#6%J+vahv^~nsJuz%x6DNmcb~Ojl4BfZEZ{9DfZw$c--?L<gR!@'
    'br-vXUiBTIcR54mk8!cQ+B3RGjwWMc?zD`%Ia$#fimT=((i`j(C|CI&tcIe1!wJmvPo1@io=)X|o~q-wzh_W!x)S5XDTdVVP`K`_'
    'KV0AYfkd%~`0Jy7fSZahcvcU(u*x+V+tF15%<*OY;AUtPajA=gss`$?Q~D5ID%wfU&tialNGYDJ%m=-SKWwa8RQSKOZ20SvCeia$'
    'QLrp)1NbnI3a{C%LGCui^j!P3{HGo6q%{8;{&PM84s>saMJxMA>C@+gK6ngPyD5<VX=T`#yOb;vFNVT1-FU!Tl-wA#B^UOHbN?A6'
    'vt?(`V=bPqidxHE=viA+=(EGu!JoN&>S5VRoRcdIYX+ASTxJR%wieN<nucI{S`mn$2I}Y7NmMk}PoFLU<Y<zDtxy($yF|^PezOQX'
    'f6tnv%zbC2GgHYe8=7UaKc|3Ge^-!Sx9l58h`SDa@J+ZdU?VQM)Ipzauf^r}*@!te4sX0@C*Ae}L@IO+Oyd)zznTVL6aJyv`_cHu'
    's5p6`)(2<Twc(G;Ze#wHH4XesPqu1b3VROAi(XS~f#&7z0qmqjSj+G#d}Vo_44o^)zaU26U^GZ!hrob77HL8nL|3T}u4Y?9a{L=@'
    's67EZ@;ERz^bAP!eofr)H}vw<S?~Z!G}UiNWF1Z0!tJsSVXD}s)SP4S^qeizh}EKkZ~95v7T+zTQok;MW(|?p&npMa%qs^;eTJk}'
    'eJ3ovB?U>Zwr$uE#O6Bc;P|{F@U6{Vuw{BXIVfHXesE`5PiRGRp9Dm+e!r=ter(QcUVqLV_h$s-yV^NeU-&Xy5Ua;Hos@t_cfO$7'
    'L}lS6<=4PBsfd(l%!fD5|0cg>BZ&*Cf_NeX{>q)lXhn?TB(Fled$bf_-<(FLoir=V<0N<9A_wYENgCy~u9w<lbDG{qC-JqxUApdQ'
    'G)$~DBpT}$;)W)9k}WqM*IULxm(oZ$RijJ5$X)vS*dm~iKTLfeSqRzZl5mn@BaWDV76nWfTRq*oh^t{)%sPB9iof19pPwoGiaPt~'
    '33d6(CgeDH4J8Tn(oMdxIOwQ6Y0&+Gb6U0|M}tNx$!Q~~zt=(YcUzzx{T#SbDhw-*wc(Mm9AsvyNY0vMQn3M6jRBFNHiFOfZNjE*'
    'u-oVizV?C})P4a7RMn-JWnF8qU6~NQr2PRooKsJN&rac%jBb1?VKZ61MVge~_9EwE=D^NPp@f-OPgg8y1S*mXu=BSJ;G*#W9vxX~'
    '^~P>(Ge2d6wYSk7&R~fl^~c}{idfZ4N1Jew9^U|?m`0$RSxYPyTaebTp+uei9rvwF!r_m+>G{3_@R;Indc46L8VYv9i#O!KA3BrX'
    'cHN!C<S#~sZ6)<<GI-YicK9{#{bJ3TwAbatj7d}NqM_&=mIhiPN$BWOjNj9maB%b>yzpKPUYi%iAF!)NVAP!?9&ZAj$Nli~+H2_g'
    'Tzg1Ie?k?L^WebS8jKWEVZcO@#erx4n#?C-Z7$7`;zYR2qt18uP#znisprc?!1(GS=ExB-8ve)tb@d@IVw(=Et_i1X=8HkDP(3cn'
    'S&X?Cmw_ktlH|+rO5l1S0LtCQoKGhTz)8c+z;;ew{iSsY)~CdJn=Usf^SkEp*sMDZ3@k`QWe?X-zxHg$LlTC}?G;H_*)kG)CvPPZ'
    'zwOA`fmQgykRtrzZwRLP5Xz#(;fj+EWb=(jpqt5ucYoM|_*Ge?#OI9#DGG1ec;<t3S(rTM+-xV_UDM-~b;Nh-tHA}%?VD_D`!kt-'
    'x9dF~WrWBa$0ej%&4#g~&S0VB4WKw$7*-rhWj5WFgFew`ahJe6qViA?O7^WGg=c4>j#V4$&;As*PJV3KxI#gXCuS1LQv3Uo|MIyF'
    '|J{ZmT56jG7P70RuVoG6<MRcXD?t*_KQ4nz4#+_1B6X5=te;HmRe;A|3*k8rml22PbZ{6*lO--1B*BD+s`~=WcUYA*t$XmaNwa#8'
    'SLB#!BXa5~<H0_RD&{)U#oGqasl9H<_+A-mRn!K~j}vGYmv~~pECtph{rK{fFW~w-2HMKmP%TS>Z1n5}F^=bmwU`L}P<0%HFeMg>'
    'VZu!^DarL^8%J3}&d;rDiZeMTzf_s|`Ucz++M2XiQWSc+?j`zW`3;Y}|A%yY(!qL|M;3ofgFjwV^b46`B;poEY-nZjlQ+RSGb%<x'
    'm2SX2FMANDuCji#uFFcv-LkRq>V0m!s}<W$?+#~2$T{YCTNL%_L?%78Et@Is+l#JkEX9|tdr->O!=Nd-oZLt~1-E3xVw=k*B*s&T'
    'I5eIBCTbSs?OQRB^`i{n$aA>OBhlj5$5)M>cW*TWzP`)S`RT^eNz|vDI2O#-&6BJ-P9K>Lvsu{3P!HJ}mr&vtyJ)>7=J>eY2GTEb'
    'k<jgS<awejR2T}!Ut0!2Tz?bEHqHl+V=KX(B}!ngWpw@KB2jDIw`Z)1aT+&mm~d||ALeUJKjR25f5OD>kfz*(WcV5XyGGFSB#uUk'
    'E;T*<6g6-6r$3jz#ob~4*!?E~>7RCi*1#{ovFjz8%nwJ<QW)CzwP4ohxjI*8Rjbg3_67?XUu!Gl4>qoMzq9jYpR;Y>#4|rDY8YP4'
    'G8CqnM}ORv&nz-C#71%#z?obx<TY&v<_`?PsZ)jEx>o~r$gCZtOX?HtfP1*trv^OLD~I-`G3JI}3>v$Er{(bwyXKQ}sm;!7L;3gW'
    'Lipm+KGdOAQK(hHlJRX9K}z@PIUB?iQH5J9S``=1@$}=;4b2?*;ZPdgcz}o11PhU9<Y|nD8tA_%qs#|~P^c9$RCmp2wbe4gq=u%w'
    'R?U%ifi~-2+~AdbNZ{;WxrAxYN@lJPvC#J6J2vyN8dXx_fvVEh;e=Vz_;;o>S^Pm0_gPNE`Xz~g^=TV;GdhdhxHN+%&!)nINjW6='
    ';!|@O%jJ!i4%AsXOd*?$h#yTm@|-!_&$#m+Hz3Y;&lzf7LIwZ+PG5douoI<UJ;SzT&Bw}Xx>0$=A*@k*4*OV2!>Tvw@H6-SyZJB2'
    'Pvlc^x=}Q2=`6u<`#b6^r70^du`3NXq_Ub*CokH#8I<$dD`hy`^kbY4mZHcvYm5nB!Qr@`wnirEJ+%D`ArQs-iBeZ}(b02KutU)m'
    'dc=8{bQxD*u}Kc73|A&k^$KuLUp=<Ed((WIm`$UFVUy*tqG%f$-fCX-y@AU*xrBY0y_=t`p2$hsd61Ebg|xo#X8zH!T-yE*2Uy>K'
    '$*jKcnw~g%9rb+fMh=6er16t6KChci?Z4fCjZf>4kS!)eC9a@$;**HwBda8HjoHafy8WvfKbzj+%{c?vZ>C;x!s^abZBe)Q%V`}-'
    '^~_c3r%@MmS?DW0_m44dTyYLFt07pqToMXt58;hEu`ugT4bfyJ;ROZy#NH?qgR=={K?Wubhkxoe*tDE#4t71(Jp9C;dr~EmUAo$e'
    'BW7sL(F}ag>9Ej17qmN=j72B;@e`W#^`tmdnU{eMd+IS9hwb3O9T$A8@eXK@|B2r$6DHOHt8hm8JG{R0eNF#z4-0*9|GI67a!q!E'
    'YphQI2kw@=H@W%CPxFG@7xE$|%J~{PmdpVk8AjBlkmurYpW`hYhidn`0o%i>Aacb8RDH{mJ`;Nb`&oxV=ih$xzXA@dxM>eVsA1FP'
    'e_?&GRA}A1MM}-rjhmX4WW0G+mxMT8S8i~;>kd;@?=MlihgF&J`)r!o?oKNhcQVEOanvE}VcLG(9pw1f3=3>T^slwCAV^#uew?!l'
    'OnfHvQNK*EM(nKF>SNFAy(DF7_q;8${B7lD`75r5b>?p}PeV(SzjaL(OLAfZ=U7)0<FzP``QiJTdS=l~CnuZ-?dR?zo~9kW(4rjJ'
    'd1d3K?YdyU#4`Na;S#Cb9!jP!$&x#}B5Kn{Ut8?2$S_~6NLdfvI%mEA$sN}Dpe`<q@nipWOl2o{Zf4z+Pvp<oxl!wHO4Ccdg4iyY'
    '2Kn1&;ac+)#IAJ)BD;ie$aX#CQ$8Q*E{G)R0U~7Us(Iwsn2M<$=X{;(`+erZD}}8DrED6NP8G8POHSLYFFC>+J<-W;?GxdIp7_UE'
    'cJn4xR{e@|EuO_>k6fi4qf@!pC_~h&F^%BMJ=ph{IaW#-N9u|+_%7Q@lKrAkp_P73#)pmOUW@P7^~^VDRJ6Zh^+obQvvjR0@4>d$'
    'tnGQtoO^MD9M2Xf23{^=X3sv%Ulue>iHyqd?Dga5t@Edu6V+pAoNU1Sm|sl3;&<jp?Qz_a=s=i*5dXRM@><jPNHZm=iP{r^ZyVNS'
    'U$z9F>zh&(4%r0wXR(!!t>J$jQQ>u`q_MGt68}eO4&UsXBt3khlUg}HgA?>s6i5l3LL1yf>A5oNz^>ni(eh)G(4*W2+uYg*y(MOw'
    'uq8@siY|GZ|835-vbk&2@cF<&mg~vO+=ty`Jh4OmoJp|-oCQ`lc`IlC<b2YPWVYRX%j~Kyr5-)vP@=l+w9%ZaXzhpzXgHZmeUB0W'
    'neDw`PfaGeR%Zvt+Sc0M(5-?ye{@3GjPsCe(Lr;*jbL&j8n8}p1#1#&&`gOX{i#zA4SY&uF6@a!q3uFUG&=;vFrswT(-o9li!rn7'
    '&1_2Wh&GdwD@Si-YoSfx10(SN+z-^W?duyOyZ?!{xHmPE?Q51}x9g&??3F(D&(Fde8Vl*$!uycXnfKKGS+nVJZaV!&vy<7X?M<_s'
    'mLpKMol$mIpoGKj@$CnVs9jH|7|so4dbL(JWoa?QZnnQkn?EwPWj=?KG>0+rZ|5MqGxY;x<hCG{8@urNBw6@rP!4*CQCND0ho#Q)'
    '!8x6DIydDLdJ;5E2mZ#W=~qAhbdD31xlt5_I!J=FlBa0N2OT{9BZfozMe&jAFQM3@N^(VGJ*qgov_(xUmX6I^0uNi1;r&*+#6rb@'
    '%pcMLkp&`fPk$~RA5X+h?&s+2_q#DgU8QfvQ~aT|<(!G8e^mOa4y1RcjW*O22ZzkNIsXP?=*6!r>2FtrY%SD(kfZlB3DtWIvcLC}'
    'kz@(t!8(t{&xMi;Bh%muB?p_mc4PT$BZ_@P1RiQF#0M@F(e1y|=vPn9Bc4(RU8;Wzhc)uS{-AbH>TAYqd&@`fGL?vLC<EK-#>iOm'
    '8uH-8F1+utp6wz04QIK<0(-Hw@XX02q~`Zy+<v_iv{ZEAc{fyupSKo>86HCK4subIsSsdwY(nw}UW0uqt+?}4FAi*MrS|-k<<!c5'
    'W4^ssVQjyhhqWWe8BHH0+m>`kz-sR#8q$iS>ezn#%q0qbSGOZfTMaz-?L8>nbCGm+-3Ab?!HKK&_!X|b==MJ;Jb<O(r?w1SdO8xD'
    'a(^-XHBNkRVTK8GnL-~LJz#oC803<3@aw5m=#<@0l0NA}=VKRfj`k_S4R3<>b_>Xk7kn~)au?(XMG=Pvb6~z`F}3%oCa}wSLhslg'
    'hnGJ%2YS&#+UsN?-OIG|ZjVp1Uz69ghk*p-Wi^lvTNCI#l1Fauj==J<nznCU#cUG}8<6)EX?U^JB$%*xN!Nr~LBUg=2z2bg`5Z!J'
    '9#-M52)>M@dX^#6w}|OJ9)hLgDcWTHXSR~0EUj$rgo3uN1Fz;oeE$mq+s+nZ-JS>Z-h1KnjYX}b>!4;!%Zzl(fz65FSH1{2bngbO'
    't*8gRuW92Y!!2lCnILR=9S)tAUB$8&tiW|4dFWy}3#XU&Hjh4Z;G_u1aGpLF!QLkEoY6JXEwQpYvEX-s7OBS<;otr|g8e^&?Q3<h'
    ';C%!I&nUy4FIMAkF2Y1rZGiT@`x}VdyoIyhl=D|)?ZQU}<>7H@B~T6LGm>c~Hc{T^_&E|)eDgh7=;qoortxwZ*(o1OP9EAtwi<AW'
    'g=7pAwvGk?7D{wkM=-p0U99Ey+DpK5r6vf!SVX?h(Iju`4npCpJaGG5Ft}qkjGe6u0dHv?I`Hkj&7vd1eABbqd>`c~^!VF+tV>m4'
    'W!r3Wx9kLdCmI4a2rJ-}X$SJ=<UbIq;7NRi<H-#RwU#0sQ7j;r2Osa#hb<T8!LSS7_!i2783UVW1-DpIJS!T%!|$69xOlSHCG(r!'
    '3*2JftUQluXSDESs5nVFbrThzmM1T3*?7?dAM&qOn0Vb00Ciir*uh|$*7v%C<@AHF_}wp9`~e|p?_^pWXIFp+3&hF8s(GYC>H+xh'
    '<cC$uU&M{Z-PUsrz4%uux;V?teqr64Z}HaHK@uXm2AgkQLPz?i;?+Huk>LuF7NfKbn5+kY^`JJKfKDhd!U!vCR8s;=7sBzCH}T9r'
    'h8W(}AbIjvfzXG}hA*GivR&r7v*!&wq$GBop_ewEz{Yk`V0&&InP25e9<t-0MXV||*sV!Extt(#W&43wmoR)b%7Y;lB|zxNYb3VU'
    '28`nrvfn5Ht@slML*7`xvhVVwZeelbwi^`d_7dD2vQ?DH&UR;lmjxht(L=gDT@v7^4mde=p4fcf1=p=!44VGT;P*d2;z>s>Mk6v6'
    'PD>7<x`Ej(PD`5rNV|%a+tT2`X)hAo#)e(z0`c#?6;}QJmfQytVyv513Dl(83(hAyBS7(jfy?(?;39P#F1)jhJf0;7U-FKiXa9TU'
    'oC-s7Hq#$3{COIF1OsGF^h2nrwFr*e*OFMC8d05Vi9>iV>Dn(BkmatJMki(kOVoZPch}k^>UF*&Bb7f36$j{}?v#1_lPO%>uM<e7'
    'if-WgE$8UdPd|XrjzX|_Ne5hUFpwE~QiYRq_R<R<WrK6-!sJ)21RQq?MTvi!$*|jDFmOM`%F)A;TVx%<nm^jWKjxar;jCGVTni(a'
    'l-<7UoTJI8xDiso`4BCiaSuGmJ`Hr*A2Hk6OTit1lVBlRmY3;$6xhjepiNIc2pgmS&+MJJ)AT)k+~hERF|A<bemcB)?4@iIU1-dA'
    'u6N)o%jZyadsYECrS-Jqs4{r>@)r70aS8hBHj~6J5%{pEHYv^wgzbOK@TS}_IB_Ba4CS7Mnv^T8O})g4-F|quPq-z-crLklMyJsm'
    'y4%?HE^OXXEXV9xHN+WM0?>k;Lv;DgP}HUt1s;uvgXn81P_WRRjO|=X<fBZ;HW><tpE1YsoN4@bS0?~o1<0`U4)pVsh8_>Jpvf5@'
    '&WlkuC|SDH++E1QdLmk-dF|0ToE15typUF!$;{=^Vj1(WerX`REUOiSjH^KD(Na<ptW2zo0<qEbC@wz($aUFS@RrmcdYOGW9vVH2'
    '=Y9T&w>?%P1)*1ANSq*ua;&Udka4wX_frL%e>rD4Ony86mTd!*;GJn>yJ|kxZwg0y6h&#~+<stkKbf@b&?VcKFTuL1HegM$3z_e<'
    '0KeGijF<6s2+>u<$2|R@ec=sY+EPHdPig+o(^8AT+?7ohmGi9sF3DqW;@)F_NIA=N{&GT3R%;{HAxTh@A&Py^7Sk`iH(<T`gXC=O'
    '3w+!#4WD%~B|B#akiWiB_<QmHdE%VMQNACCr|Ywz+u(9wHo6J_H0!NDb@jDXvSdS(+29ABvCuzW_`eJ)c}pbS67Ir;=Pm&0P!)a9'
    'Xab97>ye6bO9K1Y;O^^U#AXmqt`#TyKjhPm%0Xzs@>aaBQv}-IX@DMi)p!}}9j^3`xA2fKZL&|?WcBobF*{h#hn@M_iFt6~IP<xp'
    'hSql51FksUMOAZE;KY$aT%f)U%<JM2x4;@c5f}lH34GYGTZnnIOPnN(nG((3bkbTKM#tLA1G`=$bl@So-eqrswF4ho2WYFZq0b(x'
    '?e~r_mOTqm#9B2vZuJ=LTOfc<+vC8<D{;(zqktoRN0ExrMBwIN&1sex$Ibz#fK>GjGQDw<7M|=uDOUF6Pt9JO(7OwY6b044v3qEx'
    'o4D9&?A8-*_nOPi3Zn}sr`n~A^llZtMPw$reCH#&Feie3e(*lFqhruaxEA=A?FuQoGV<->AHaW=4K$D1K>6Jc<iIR-_;ghUSz@aJ'
    ')s$c1ZLNV8XE#1*{C5O4I)wYMI$a}J2hEFF626!CPY&BMgZu5!Mx$Aj&FgS_a776o2pU9oEE&MPS_U$wlL=N$2BmH1aUJy@ocbz@'
    '+{)eHo6_6pYW!EQRaF2C-Abw}=KZjYib=H0F4p75t+clZif!R6cR$ZB!Q#~Fp;G?F{93fpy_L#4TL98d`hvjaDOhh|8vMP!625!l'
    '0dF>30TUOiaa+Vzs?4JTx(R#1G@mi#WXfX<FYY$?7hT(!|IWT~X-pBTeg7S9>7BXEg2|QCicepd2U{8_2hsg}1eVat$}K^4WitId'
    'B_1F5?4h|SrLbp57u_>D4+`9qCA~s|u-?}U2eZR)kc0(3^+pgL2py}P`4?;HsnAmYYxSh{SLv0_Va9KH3neCal6(B9K-pIQmsB}g'
    'I53~C3_i^4E?Enl&YZ_v#8v^#!gLVtb{B42Awaey`BP)25$NPLF_N>)6n=^L1}=Jj2Pb~@n{`NMHv~OzHUIPkG@GrPwifn0#96!6'
    'hSTR}$=DaTA=T|`==MEYsJo$riEPiO|N1lZ_r)3X8M{QfxX1=N+os?>%9pT|+7K94ujW*Y96_tMs^I<Z{!q^Aa@|p>#a1=?_4TXr'
    'N}8ySs^&Wq0v!GS?;mE`$MHyCN-gGk(xazWQRRIM^ZS1vtIAUZ-+%~-J7$mbRi%ir)>kqRzZXm_6Q`T}RuD3^7P{oLkbXA@ct_%j'
    'xl5j5<E?i?78{-`+Wgk6x4FY8@HM_Daq_<$<1eaiqE??v<nNgZ<IL2*<?FTdFwY$jy})=Qo>Y%Ryyj#)qI4UVC0ax4*9@*|`GUs}'
    'YeV(p158)rN^BUi*nG#Kx`qcwHdx#@E3rNnz0;=Z7Q<U%UB*5!GsziQo60%4rJm7*xs05M5NcFOrNv(OgBl|xw8QHV&NJ?#Q&wj)'
    '9L+m0Gi){)c%_Jwgbk6&tV5vVaSr7A8P*kCY_R;`!K-`NkF5{6$2H$B2<Ax%m9r%?Rrz0wr+7s8JKsS@5@n4@Fo7>+XqQkApwLo|'
    'qGJ^BYJWxgQ~NynV`@1p`#+zYR&U1p4;}(QLJE4x$H1)UH8uPG1e#~KNL%=9J<wPZgRHtm!`X^oYOHrB<@4=*Dk$M4`<dGT%c#iU'
    'i_E(V3Y3B5b);k;j6b{XrYAONfc;Kl<ZIs|BoUT}4JN9{l*K~4A$}bqT7kgFx60(HnQlEDIbL7)F1Xoi=C0MpPvY$87rS`!!>9SS'
    'al^cm*B3GZI`ffE!W6ac+YV~)DHp2yX9bFPi=$nx)iWKb%DAO1jec7di(QTh62bBqx?)lfdkFudV$)M=xO4R^UL`K7+Ysm3Al|>e'
    'sZuei>Ep66ma6k8`@Cv8OH%L`hiIEK6&K2=T+VhDrFDm6S1k^<2yF*$yC2cnjuK#j(*gRejuiggcL_%E)nFp$4u}Z340vD9n@a5z'
    'ueUc&GAsTo+U)yE-KICff}L&?!<*JA;14Dzat_0rOtINGzsko5{Z{iqU#dQHyfhnW{jO;$MyMI}EIbRkA2%^`a(-ebk52GwRvYs*'
    '>^;?!$AEwP{cE6PxA|%z1#`LCl%<F*w)~qQW>YjE#5=;@$Xgy9!OzoO%sE)=Ny!#HW}N=&P_>oS^z4n>(T6+1piLr|syiwNR~4QB'
    'lXITan^SwiJN0qw(dtPFs9%L8bG%GdqMp_<y}os#cd{D$l;2nwsGG4^a}8O4ebm`YU4_|3;1vJn+86BGvdNU-U^itXp~+ASocRhP'
    'N5Kn|9NK=g5G;sKrq*i*qc=utsF|GuIO4uA^<DNNG%a~pt<~jdJ~eMyZJYYSdc*h|4aVu_ENST%){@cpxen!Z9Faxpd^yKPp15WV'
    'H5wYhY4>?W?O7dwJ`Jjac*B#-aqB|*>%w@D8(N8V^4;iDW#RDQ&SJDD^(tKB_})ayOSA6peFO7Vm9s3<#5}Dye~#M-vBY>CNm4e>'
    '*5kY$-x<!?s`*sa@<L{+#Fc08<RKNk$OF0meM!BvDyPCc<};VfmV(Sr<4B?^0|_PW1^>R5(I@f(p|J6a>eAIiX4y-^YUdnLu-tp)'
    'd_zd_W1Co`d(FSLUFM}xN!-jcBWz8jeVic+F-jmPhB};mfthY|row)3sqbHx0L}TWl-1E&oKsWk`2K+xXmLOxbD$;*4D5G?!s<Is'
    'x;3uUUO4g8Y+jpu-3c<^YTMjMuKT==EV%`**<Y?$u&)fW_^p@3`1Z2COjd3vCHPgB7BRlX(K8T3hcCzg_3=Y=>N0CEC*uj4VGL=3'
    'ps#4_Ks=vi<^oTAbZki<OCg{2ddcwZFfwC%89Xm~i@!K*0B0Z@s0jc{B(nhB_!x{Na)r_PXIki3eLCaVc?kVF^Oh2E;!+9nv#Gv4'
    '3mFM(ZCXyFj<Tw;pr-`iGwRm_Xv2EtmR$qgQ2&yOt)0k4_)piI^d6UhUj*}z?Wb5grX`Hd=v32<@f&IRu+wz-VF$WjVh59^yq%sy'
    '8zR5A-<V@t{_(wPidau>iJ+y)FPZ(HEYP=kAE~2`FBz4u463<l)^hxa4=lYXV=MM55&kH>1)4s@(niY;;Se2XXzb-e3%_25o7Oeq'
    '{k%4CI;n>GSmuG#!=%95F2E=W^ij7oSF-gMNrIlLE_z~}Iq1+g#h>0S06K=Ez((RP`LQ+)>Q<g4kJ`;!RtYH52calj5U~aKUJ4|!'
    '`_#~--nF1JS_~>^RN_K83#@Kn2`WFi;NcHF%xS}$3~=;9ul4)Tj`W{s?42<#!=`|*BaiP3TtUgZm1$u4hXkyA3zaS7$SkcMIPAwK'
    '6=(>nb?qd6(HB8$nF#z5HUq8)hhf8@AM}bgNtp014)^@IjQ)CNqmPbJG-q}_R{XIE8-KWutF~PRdf`{G!O1Ul-=H4M4Js#5kDFji'
    'V>?N)P$yGSb8X)y3Xqn1b7=WP9{1EPCNzoqpH&Zmkl{O=5TQzBB(=cfV|i@v<L_x@V-=h*)(1ZO$bqbFw}9G#Vtjy$z<rg=Jfl`+'
    'dS9&qdLvLp4A4Ft^<K-?KimzKKfO-eFVXNp`8{f|Kn-s2@FNd)l)^uq&Y&_Tiqw*JaBt5_=0=1Ps(4&N7wA@j7E=Zswd(;Zy_<1O'
    'ZZX)0XK`F@DZaAMPdXt%oV*87@VHSDbo`zL?>;LddM|Dx-<fha*!Yqh6!e2H3iENjZ93^vi-ME18kr{@i!Dd<LH;*&+__E*=S~?A'
    'zMcp<7di}%^k2X-c9Q(23^}T|<u+ZgxDlAjXTTp~Q6Md^2+rz1gm=zyZ23Mn9H&MshhgW!u|xYM8-=_2I9lX9IqDVyf(wp=x<zr+'
    't9jjY<C;UDIej~b8Gb<L)TYt1ObbxZb6d`oJ)koLB`L9rPR_&$9e6-LgWesu5jJ%DlVBegc+&YAdHG$)cC)91?OaKD0<aOizhntG'
    'X@8uY%8<b~l6A=Py=KJYuM<uVdQDq-Uje(4k6^h!>45pu-+bL?J?Gn%6`X|^-=ejf3@O)bKcEa#2(EhnglKyUecf)9v`3sIW<jPv'
    '*q0%d&ZfkLB@7O3=mXn5A+Wgk0NmiTW6K$7=(8|}R_tvAUdzg`XXFpCs;%7S>h%bIe_SO$e#aJc3bjzLU6(=wb`)%%a)z&~xj^Gx'
    '8;sX4X0W6iws5&boC9ZIu-{v}#zKoU8s<Um!x_Z#$7!&o(1r9~3jmq5EcmcE5anDHA#UpDY-F=rc;z2vcu;DJc~@x&p1|*5V@@$V'
    '{6G$lhGn5~MuqI}l!v#v7L$Ud2cVfRg4AIl+lmwGp@L8vX)+WbOES&^Gs(ZG{0PRD+mDe90c{v0z5vLVS2n+@6lKR<apYduXv5rz'
    'siY?_t^%vYEn(YNP0%_b4K3D2fL-QMP;7TFP~Z3iI}SVn^&$J1882(lZK?tt_#fd1<7@D!w>6lTNRdPIMbfo&1zwmjj&uG_Ska|j'
    '+_LwiDV<)&7!;K7*BQ)!jx;H_Aa5M1+_VGh{@<hI&;uZn;sv$_3)$Km#gOvM7OXb(2|FmI;Qq1~SnG!*xlrUlR*3h3n>}A~Lhc11'
    'Z5mHj7|A!D2sdRnT+v}CC3Ums{s==78ezcYUN<Vd&V}X{XLue5+994+g<;c2;Fiscq5L5=yi0U38NZf5<V&aVUY9)ZGp!61Kh1@5'
    'd1r`kc^@_8l7eG=QsLiU+by=IS6MHsac)+O^rSA$$>GQUe8p!swbS%S4=wBH08K}n;6qjz^mU!hj3s)Jt=A~Be)~F7u&xiP6tsYb'
    '!&~v6<tb#%oeR)bS``pabMjzj1eUJzBbsgd>I0UAG%a-AZL`qf0COt0h|`xV1D^G*1Zi8+z`DCCK;W7`tlHKA+7~UwTCz(ByH1Ln'
    '3YX(+m4tvV-f`r(KOad5)qssJ+=+r(D~!2!3@Fb3jPI;9gc7S_8^fFTuqI6&HJ2}Pqwf9NN^OitrAK1Z`0rnBK)aPDKtNhKnK$_h'
    'r;I0~RRIe0<&JeYaBmi|Z-^xyyGy8n1=94nko(ZeaSyqEzYNcjW??j|6t*Q)l5gtSRycn%x69syHF=fI$%#~Fcx{4c)!w&A<<}qd'
    '<ojWi=ORd6?U=$&@wPblKpIGqQ-UfF`8av_HeUV77CNy#$yXH<^0iwV<}STN+|qM!nDa9rI8Pn^9?5P<^E0w}KGkQXFw200^@8|*'
    '+$d_>-u2*biV_eA@8BPK;{kqoorM1?i-}H#IeMC@NgOUFLYKNHSa4toRQ+85aflvCU;h!$zn)CQ=iG)zzdr-GA_q9!sIe@&qS-8<'
    '^vL>khdAX@9K|UZyvqnQeWl|LT2cwoTfm;zskE-mK4>~KpG*~LkySR!NK8N#Kvl}<lZ65~nf?I~*|V^*vJ*Vbev4I&3c(^%RpOCq'
    'PR`11wzx3qY;{*Vx5>4pj{T%7pH=_s5LFuT18x4k1b8U;;5arHjGnK=f#4q0yE_BMdvAe*H-kaYi5M7lJ^@n+G(i4UC_`Qv|Ms1Q'
    '>t>&VS!YeKcS0Ny(T=O%tYq9|IBSLVN%dtMq07rT=NiVSb6PcwYyk(TJvmE-kBWhZ?osHTS|N;>s|W)`WB?ui2!Ro6_&{U^B=~DU'
    'S=<Be4Lgw23z7iGt`aN=c@LIc34<|GJ1rs~OE<0k(Q2u7QIYMHQo~!dHjFY}qer*dxzOiR>lr^S7wlVnj6dgb51sWq7)DZu!Go)<'
    'VC{h|c*>$0{wr34QFX)gk3BDdS9J|gkFJ87f6L>=HIvvrIIDgQufWP%b#c?aO(%E>VIrJDwE#xs-({q&ox@qat_~e|@*Xi+NAcfI'
    'BUtf2kF)0+;A)x;_%9l1zbON_cuWcxxVHlw0HD#W1gz;B58_QvVRx@O{8MzRMehZfrrhz;hMiM6Ec2F)yt(HBsMNRh9EszR$bGCF'
    'iJt*@(FG0CKSvxclwMEuEb4{zE26Rb+^xV@C4;b|Hp36g6VcwWB6#ejKDbkT9!MY?O1xkOfATP^7f~{^HZLBvQlE%pnNE1JhE)})'
    'N7B92x_?8=e%lP*RuLVn{vaC%x+H_!elfu5*kO3R;u+RWlK~=mR#5qTGtAXCBvtFjaMR`jaFaKW9QZgFDpoWADYYl&Vs}?IHo47h'
    '%=;e3x_tg-Gc47nZauMLbVHU>*J%Nq`t&-T7y5#JpZyxmF)#*wMl>4VbQRt{1<0+bO>lZ>E8-kiB`X)m!CUw+eC(SG<Sz-qLmeB)'
    '?9khFeLjb+tk>+d;!GED7hjcX)>Hk#pHceDS<xbmPTjC)9w^OaZamGWWlCt=f8a2B`9dG}3pIeHuCuVo25nIL^bWELxCFfK&Vhdx'
    'p9NRm7BHRtf@JmSd~)#X-P*45xt0lqdX}m8JexOkTG)s#dC04aZelwgSx7Av*Q3Lam@|C*lQM4<gXN2l0%?^pY;Pg~O-I||lGre~'
    '=Z^p}`5*_yT({vjC;B+0;5b+mR)p_7RAcN{y*Be$cDX)5D!<-QZM@k@dNx<PsFMH6U69K8JkA%c9HW9Y&U2KTiz%;B2K3m7g2%CU'
    'u$r<oSlw0(XU|oFwYN6mk@bzxQ?3_JG%sa`EouT9WqLqO>?z1wl~VIt>!o><{blo}>FA~ji(IR{_eA)O7P7o@!l8QjS$w|UB(vhy'
    'G5SP{CW@=y3eu%B@Q(eD!O}p4dv)%>s8Bwti#~zQTPh&M#Uk*N@MF?FatkllS_Ku=s!U~CtLuguuhejA2drnQuWTZMyE&ded)R&@'
    'a*Wa*HWT8PfLhKULB4g*n2NkXy5z`P`j7WT+CD}Rn_9D>mRdTFIx7L%x+$3F_W-rd^&}VnCXoj>I<fSKVI4pHzU4bLKZ`G^Emq`o'
    'yv>buuX)M46FIS6QG6!Z0G*&^>9Ro)bpJyd?O!TN;RD`CPF(_uz1m40O0TDt)~bM*FF7#2;50-L-(VQ62E;|W;A0^x*gM<MT=vNQ'
    'hA*1O>pw?^HZ8uB)~v~~XYYz2ypO?WIQq)^%y$WQmgrwyzM5SRrDD`Y-2u_4D%cEU>~z6)0-NdVN0E3)=@xKZrvaxn`+(KQ2l@Lq'
    'UB&59?bu_9bL|7pj79jR8uPc+yXr%0h_#5tIi7e*H)~JA9}Y54;2ZzXoo1qlJ_j+(Xwf3te7XRf1-4k{zy^HZ+8;YiUxEk2-N}*g'
    '2wW9Y3;sytfOk86=?!A)WaAD8Gc_fVhO?`j>zDf}Hm6>VY%0%7;MtumW}9?;ZhrnsoPBj>F6V`OH6yon1#|6a0@bdw0sP%7hy7ky'
    ';@jEj=v#L*yy|X178uEpM<15Jr;UyH_^Z7fM_p0cY$VX699h=w56d(A8lP+-|8iBM5$iZNL2{6rX(!G8p@#U-tdM!7p3Ywsp3J`('
    '9?w{Pn@u~_x6$dlPUG7@y>S=YA6J1tpsPa*3Pl9qjG1@9P__s>KXs8FH0-G!Jy2^VU--GMedF^c;V8!HrT=U0(d?hBh0Yf^@n6-b'
    'l_qJ7vx5@-=h{U^U%sE?f6p8>ml@L7d?|8wwV=}$X5y`f&jF8pVlYqOC$3QYMRSfnMl41KJ35P+zF5q!Ym8c81~xxz$nY0#nl_os'
    '%^Is{etvp_eKKSb=f=*xj7IWChO(NbEF*a=wQH@^>cd`Ojl3gTAajl<G`avwy;y<Y9XkZoKP`vW6_s>w;R5{XOAeNbP^#%LN-@{@'
    'Ft5()&o?WxWBaX-Y}~=hU}<wDY9H}dM!w?X&a>41C*zza!L~>^c{MuW)4?3*n4lMVDPyf|>R9@~Vw`K8hD=_^ftZ)=V4L{`%Hquc'
    'e)q2d!w+)C2a;54SHv5djl12hE8TFffg7J|bMAvJYe!?F&Bz4B8G1g-$xRsN^~n6CNKyk|X;6(ZmU+RpdEY_n<c=|KH=o7|bT@we'
    'Xen8+y%3jmF2K(Y4&Wp4>xqs?{<R;ol1-d`{;GXc<k!G|zS7EqwcN_(#V~j4c3o~4w&$cqedm|%Xk{DAs-k0S&M@0$oN4zvhtUyB'
    'Su`oFjGjE+LnTj~z^lSI_*Rz@&ReUB2JlO|>9#VJd4G;^faYY)#oNnG^Y8C$sJvZb@oL^ao1=&Fn#*}dct<yj^Yjzv^DQOJsJgqD'
    'bHY=XTIe;y319ezy8iJNVtw$Sn>ih{SD6GhxG#s39~=ck#&uXGHwlM)8b)p^^4GkvuvsUrUGnp5wxwr(di{*XB5u-L$QoaJiQQzo'
    'o_GJg73XZ(SAI;}34T(m8TEN=J$+A5k~y$n250_W!I^4Z4E*v;v49kpnyftn!npak>s>D{xRHel9CeL5-`=bdyZ5T<#mO`EK3<Ns'
    '?Ss-b`&N!O4d-@p9lkGNXKssOSx$^_>C)5egr>bznS?F>nt>0q;$I4XB)5oOCi)KCX}pYh=3Pk5b~f})D8UO)){zfamB@Ceb}g&5'
    '+q5S`%2az^q-EpHQS*VNLd_<on{C>2>R9iGT6x1=1FRIT9Ou>l)%NR$^HlH47{>2m4@XX41%+9U(eErSfkDwz6l-cDecJsm&|Li$'
    '*9#sbn>Dnk0OHc}_|ZJFa_c+t?4t+Fc6g7AgI@tJaYMZ7t~mC16iM6cc0-oM1xPPIk^hcTV{Up3ah_E389Vo_l<B2eEg~Z!aEqLo'
    '?S<%MawYu$EaHd}-`FIoNz5DY*R~?_j0F0dNg@4@lf`@&ETcAc1Tv>guTX0aU@G=`1{zYJS{?`ufo<B-EkSGj$-o*le61t|Yp=)z'
    'cen0<^DRYzVc{}t_VNX2-$0Pd`x<(d_fjkyqXJ5rUef9u)t2tzIdG}_b*LGrX*;-E1iw9c7$bctY6TNPOkPP~ZPf_S#1kVwBqwR_'
    'x6`P7wk7zJIn4Yjcz}$wPl5}qaq{r$FS5oq1F9;&CxIV}pi+D|sNL;K(%qy$(#9X4uQwVuDt6HOSY@d1-4Rf@WGlAFnG5!GTf@rr'
    'QDmuaG&zteY`X}%!}i}AEt<({FnLr7mWkb?FK!hkFMuTQJs3mPB$iN#3li}*o-C|CBg|`G>PUY*Zj0tk*1(#CPLQ!!tp)gI1OL2M'
    '_*4Em)GI#)POrEPJY934&e29JUArATcKw4JyVJlVH=8{aO{1&0m3}kC2g5fukw<AE<k<TpB9utO*frAl@hmahja%N4VVU>XA#Oih'
    'mp+E*FD<~}f)=dO7UC2sKjtf6Ek&Qt*waTpor0|cN8#dMrO@?!9=>n4)HY_01dtRGAS%}0_~eEQz%6tU20Hq%Rl5#9=~=~}N|r)8'
    't?SU~IjxMrjy-TeX9dWg&W9$R4di`>02vHwfb$)mkapAS@TF)xb+_6a&h_lWGfnAOf~vJ?2+`wPp-6sR;BB<N`zc50*dR=rUk*^&'
    '2)w+x4?C`Y1i3rfp#E+GPrub9#_Lbe9gDcQ+NYAf){@ZtWt7GFufg(gsA+!yIIp6jq%zv16s2*y^PKZNAq_Jko)nUVr%4)*-)qp&'
    '&@M%3QyTYn_c`Bhp{P{Ph_aqnXpmBQGNPY9;xi@(WmwN6L)rxx;a09{<R*20@@X88e81v39B$7+AG}@=w^fYEt!o>|v$`py<JB7Y'
    '7ykkIF?^B4IvDVByrsOksyC=gxd{mSzKFyUt4N0qN3#4in^q0jPZl{cV9ESRr2IGxOr@3}y<%fjIGRLO^gD9WU6Q3O4T0RK=p4C<'
    'i-efGz5y`)-AS4>j}VEOs%W3ab$a7}k!U9REl~R{7MLzM3!04@fZL~J5=~1*XNQ}(+cWjJ4f@5DZ!Ax4Ixz)|pfM@d{z`6&y$4S^'
    'bkpr_PDrpO4aN5!hvT(D#HtUCVCk$^XhKn!)%#?&Y~U{y+2V)us2p8Cy3Q&bT+oW3h0&1o>i?BNPdO^|tU>A-v&h}HBjApQ8cD7R'
    'C8ejG;N*cP%;9QXY4E!w_U4BP_|fWW?1*P6p*+=16bmznqK#WoQ|Azf3_b{LM-Gr(s!sIKl_zj*i7x5;a0l{rn=P6e(%^2=ijri{'
    ')ufK3rpar{ArUuNNGvS~2awT24@bU)e|t^H@{CS_wyZ^9N_>xA<+uz4>B;faFIt7S-EVQ`O<Z87o2tl%&Kpt_x%=oZCKRrqWlVet'
    'S`2@-#ULHGlSs#3jm-1PhbrP+)V@H5gg4#+*W@WCQHmrJj(6FdgGLlpV~Mxu))M}icHl7;0mLcq>CtZ(nz2woex_<<Vx|syW_JJ`'
    '>O2QleAo$<%rfoLjr_#PxKNZL8s+6&Op%L@w&JVj?FF+-FMy+^2dPsBuR@~;ca&1H5*0j_AVr=lu&ZrE35#fOMql1AopGM6WYaAg'
    'MOBzbYzTH|P>S8Xtp+5lAB6u=8yHoz0;W1_K@~MM;G{}2dXr;_ww(uLd(c%deR@VPU!pCvJ~hnB8=K(j8N_fiL!9xJ^~>N5PhGIK'
    'N);IXDTa<MPSD-rGq~4NOrB^TfmySCQ41Y{CX6iXBreBT14RYG<TZsnEn5+9>B2X-!FyMFi8=$k2+yNNBR|qMZ!bcJF$3@)?oDp&'
    'X#uaD&meo>aztJp5op&Huo|NntVGjv?%ZeLveL?Iyu$t^-nN}d8~|I1Ipr~6=Jr1MzdjLYy`mzBUok{(Q_F{I%Hm)ntz$Qw{g+5^'
    'G?Q6V^<6rLA>>t`cBhzsH_^t~rId?T9dT2j1X2c068?`f;FM+r2>P*)>^$TL->lyQZCoA-%7&6yd&k{aaM9nKp{w7emx52@FI9F?'
    'o8Gz74Qmq#!^&D>(%=<%o}EO!mHk8R*4=_OeR~AlHk*?n93kVA{v}a-&oxm{uO>I)h7<Sbl6p+F^a?)mae}I`&X<QR|45|gdjTVB'
    '8)zdrPfn-20HO0&Ay2~~xUxEq&lT^tTe|)j^Nd{^NB5o%%da{XTb^e@bzS+0ANcnU5xZIeE;aXp!||=~{i!Ha8kj}?^jL`cimSm$'
    'f{X3H<fn#ij20GXdr5z8xGY(5O__4Ic>>>8p-8)FnBYR5GgTAjLysGo(GwwB=$=`dJo#=n_}{<}@I7oD-}0dj6XvAZc_(^^qg_-b'
    'N1jo<7PX7=9n%F8f9)N#kCa2aiz%lEo<1Z#7rp~+MLtL*5~KCWFJM-|T3g@kM#4Ow>;?suo#OTTC)w7QZRDv6t1xP;g}2*ohPtdb'
    'j77X@rQ`G{;)tpqFpo)sk<I4FtSb^-n)}i!uNm4h#qao6umxgoxdLlw@fBIn_BvUvhbb;8u9nyGgNS3Xm+8B)K~N>g3uaj6kW2C`'
    'k+(oXJbkdbu19^GUm6&1TmH`>mc^L?(fYEvnD2s4p52ytltkG~;;<u;7}#k}^zEJvU$J=Lr|&|N=$NFRmhgf57dIO-w<Qf{y5)k`'
    'EM-=GfH_;qPgfS{vyPjwrW896b{d;qqJzEo5K7E4>Zc6XGy=!ZhS11!g5YU<r*0YX>UZqdx8s#-+6}2EiDNT{g~X(#>^{lkv1I@9'
    'ZvK-hZ*T3#_Lv>R!>44_n)%y+pY!j;1{+IwbelGOaP_UV0xA>iQQjiRP0nQQvA)mR?9nOl-K5H^sK({0IeYOzgD6Z-&6oPr6HH|}'
    'Sx}LmXkhLiP43)30Na%M>au4SFy;sCVx*-hiGQLw;-aE{N#LJplB}xpm_TD%ezsnSx2<B(2G54%CIS}q%}5)(&shmRY_X&JU{h^#'
    'VzTYUidD7|8u1O+@J8Wfzts{S4ZhS+JC!R;9^|EMiNX)x+K5-D&!LY{+4SVbr9|j2hYxN`2L-UhswgvtUl8%MUf2%=Or{m9Npo6~'
    'r=iZv7pL-m+Y^TUFIb)87b{TaF$3}kiZk>%!)v&XeKBwzO9O8^a;-vw-T1alCH~?+5*nNunwTrKR)}qS6FL6v^JM3vg}l1#Hr_c!'
    'H)>xRm%jC;i?C{r0t1#|K&!VLvfQg`w;$VV8{O(-bJthKEKpDtNlgqn{>jebLk^gD`cVq+n)iSlM(>hErAEqo`XNzX-b9?(5>0cb'
    'cu@I4^_n{8l=|kl+`8)3w-^B$`F6wKj3nR2T{(fvTez~>kXtssO`1|!jCD_Eawqq${M9}lohT0m*?U6ZD&hN@gRb5-%RJQT$-mw0'
    'dj852-Yc--u4}cD_UTs2ZZkDx<{ejM`ph$wwelTY65B(i&8wl!l-cx`-}2yxyK~m)RL#^CQX{nik4@~hpLj1&j|vl)-W9M9ac*;>'
    'ZTURq#|yENkN?TSLX&Xa>;P)@fPnrd>o>UMf(Epl{B+~Hl7fw=?=fqa+Pns5Zy`f>moJ+<q$+7z(JBdzzb{*MWmGm8att#zjK(!I'
    '3-BxFuhU-~%4ogktKiqZs2c5}wKhWsJFT6#8w3$KP7MtuGprqBrQ)T&a#7>u7gF8sK55Ec3ye*vQJETpRK(A@;D~7yxOOlV1_j2g'
    '=?dl6yW14jeZ5=BXe-XJTOK|v>JWv9)4K}9;(m@y)>kh*bet)5*?JF~Dk;P_wrru`DFym>%mUt=>(TflE)>WEhEYDBN&fzI7UJ&h'
    '1vwS>iF!FDx8JDL_@~Y-sOYuUe&37#A?=O?Qj$Fz%^FdFAvg6vEQ_WR{p=gBuWN&Yevc6z7>_0`-T*}^7Z&IU;6I)^#Q0g0#;nj+'
    'Fs5jXJbt*7L?-VbY{&(V+*Qa4>MMQPBobVI^$5ATEo&Ujh$3(8`GC@{--dabsxai>R$yh;3l`oW5I^rB+{w1K-x}yoM!gmipF@gC'
    'g~#7G1@Q^=#Lg1D=Trr1EqV;!+H2ZJ#!Qk$6Uk(}wXN(`Rxx2v%KY_U$#AsXn#^zUCflB{X{V>^Fo`FV`Hn20J|D{?5>6Bn?|!*;'
    ';ki=enq@(%IdbjoR~ulMQyu1dI)=FV2%~bOVaWSrC){A1j?Vfvl0)D3N%X$*c*4;<Z2y1PiQsn+<c2d8(oGVRn*vARmyG3{=~-H`'
    'p1KzK-jQLv-1!zZuk|6E@8Cp=LoYzfOHS<IoC(Rv$z3uFG6A1d(}(s~mLpfaT=IiJpPVSj5I<8e<hEG0ORmRx$ok4ebl7JzIKMX#'
    '*l$<@V(&P!tjdl{IckN{fxkQOp0y6x$@ybYFY*Vuiq=5v<1d9nWv97?DYJMkA_qLH)0tQo;|(i4u9J=Q5p-N>HuIiIwq!>wF4=Wq'
    '1J1uQiCrRefV!$Zj8p0YPk!19E7s+5+VZs6n;rD2>j!?yJuZDDKFE7uMp*?Y`0>1<r{o*^kI*@s@L5k~!9#t&+7?gCmOmgmMAm>`'
    'WzLLwwpik8^GswM{ZhV^#_+_0yNS22Oku;<al$lpnm?FbAT;itU}kIX;CXEPLrxIu2=U@RXmw+pNb=WYj9FN-G!GjJxA)D$jvn*J'
    's8LPA_Dlk-=9+=D`=9uuq9o>zJbhM_LI<b6b(yTLrW8-QtUynVErlt;Beqt``NGpLd7=m1iPFm5AGsOLRn+smXN1q=cG{~W**3eG'
    'BScFm;iM&x-NB6IZgyBiG0xV|=QI)iaCsm<TxP=DKWB)^T%{td3w$H-H(yNc5AmV;gA#F~vZyX1^#CIbwK5vWzl5gk-r_|%2|VU2'
    'Ra|Sj3!keZv_4eoCwS>lAuyEI3qRU4uvJ}j<=8Kp_oOx9`m(6ndva6TII|nJi&JtNdg*zh#(+OL`s?CkKCk0&oeL+du0mt}v9pNp'
    'rNv<S8#Xab^|x?w_e+>==n7e^Fx;|nfKiw6q^u6h&9jvT<TI+Yj)(&;ZIo{6YM1S8-f_d=E@u7yRKIniLo(xgd#~X8z;RBiXFSjU'
    'a1++K{y^h+0GphwZbNVD)zO`kU(oQ%tH^VPZO_<vm^`ExMV!&LYn%|*z>y#^s9o7lJFL}iOkDdr68`xS{YdYjr3Th0TyY3#eAr-*'
    '&s`7FduE}FAO-EVTaLPKDoT|_QS|gWKY7H`400zMNj)ozhzH>Y@`(3)!58UjndUh|D#qptk<g|9PXt}%b@lP(N1dXG<^U(+L_)Dx'
    'nqMg~zH$*;5PE@*8UyS-=kmDsZ&UK%v1`;+{aNAt*QK1)dOo+)<r7|&7stGHLM9<&YNUR1)$p0FB?9hvB5RE8%Ffb?#g1NTVg!6~'
    '6DgD)W`8$5LcP%TX=J|(Aw7zRfBpPh6!~PF7_>KPjEVJw8aAWo+yYN}&y50<`=poXui1}G*1L1HnGQrptUcG?|2+Mit>g4Ir^IpD'
    '{D-$Mj5%)jKiIIo#{'
)


def main():
    assert np.finfo(np.float64).nmant == 52
    assert DEPTH <= 18
    assert P.denominator <= 1 << 24 and P.denominator.bit_count() == 1
    cores = load_cores()
    check_factor_norms(cores)
    residual = profile_residual_bounds(cores, P, DEPTH)
    projection = PrefixProjection(P, PREFIX_BITS)
    for step in range(MAX_CORRECTION_STEPS+1):
        upper = int(residual.max())
        print(f"Projected step {step}: maximum drift at most {upper}/{DRIFT_SCALE}", flush=True)
        if upper < 0:
            print(json.dumps({"interval": [str(P), "2/3"]}))
            return
        residual = projection.step(residual)
    raise ArithmeticError("The iterated drift bound is not strictly negative")


if __name__ == "__main__":
    main()
