"""A rigorous lower bound for the critical infection rate of the
one-dimensional contact process (nearest neighbour, recovery rate 1).

The program prints, on its last line, {"interval": ["1.566", "1.942"]}: the
critical rate lambda_c lies in that closed interval.  The lower end is certified
here; the upper end 1.942 is Liggett's bound (Ann. Probab. 23, 1995), cited in
the problem's brief.  README.md carries the whole argument.

The certificate in brief.  Let A be the process obtained from the contact
process by (i) suppressing every recovery mark at a site further than W steps
behind the rightmost infected site, and (ii) filling in a site as soon as it
leaves that window (so the W sites tracked by the word, together with the
pinned occupied tail behind them, always determine the next transition).  Both
changes only add occupied sites, so A dominates the contact process started
from {0}; it is a Markov chain on pairs (R, s), R the rightmost infected site
and s in {0,1}^W the occupancy of the W sites behind R (bit i-1 = site R-i),
with the sites further left occupied.  Nothing to the right of R is occupied.
Writing M = 2^W - 1 and f(s) = ((s << 1) | 1) & M, the transitions are

    f(s)                                          rate lambda   (R+1 infected)
    d(s) = (s >> g) | (M ^ (M >> g))              rate 1        (R recovers; g is
                                                                 the distance from R
                                                                 to the next occupied
                                                                 site, W+1 if s = 0)
    s ^ (1 << (i-1))                              rate 1        if x_i = 1 (recovery)
                                                  rate lambda*(x_{i-1}+x_{i+1})
                                                                if x_i = 0 (infection)

with x_0 = x_{W+1} = 1 (R and the occupied tail).  Suppose a bounded
H : {0,1}^W -> R satisfies, with g = g(s) and eps > 0,

    (lambda - g(s)) + lambda*(H(f(s)) - H(s)) + (H(d(s)) - H(s))
        + sum_{i=1}^{W} rate_i(s) * (H(s ^ bit_i) - H(s))  <=  -eps

for every word s.  Then R_t + H(s_t) is a supermartingale whose compensator
decreases at rate eps and whose jumps are bounded, so R_t -> -infinity in
probability; the reflected process, which has the same law, gives the same for
the leftmost infected site.  Since a non-empty configuration has a site >= 0 or
<= 0, the contact process is empty at time t with probability tending to 1: it
dies out, and lambda_c >= lambda.

This program proposes one H (the Poisson solution of the word chain, rounded to
the grid 2^-SCALE Z) and then verifies the displayed inequality for all 2^W
words in exact integer arithmetic.  The float part only proposes H: any H that
passes the integer check proves the bound, so the rounding of the proposal is
harmless.  Environment variables OMA_W, OMA_LO, OMA_HI, OMA_SCALE, OMA_LAM0
override the defaults, for experiments.
"""
import json
import math
import os
import sys

import numpy as np

W = int(os.environ.get("OMA_W", "20"))
LO = os.environ.get("OMA_LO", "1.566")
UPPER = os.environ.get("OMA_HI", "1.942")
SCALE_BITS = int(os.environ.get("OMA_SCALE", "22"))
LAM0 = float(os.environ.get("OMA_LAM0", LO))
STEPS_PI = int(os.environ.get("OMA_STEPS_PI", "2500"))
STEPS_H = int(os.environ.get("OMA_STEPS_H", "700"))


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def build(w):
    size = 1 << w
    mask = size - 1
    s = np.arange(size, dtype=np.int64)
    low = (s | size) & (-(s | size))
    gap = np.bitwise_count(low - 1).astype(np.int64) + 1
    return dict(w=w, size=size, mask=mask, s=s, gap=gap,
                fwd=((s << 1) | 1) & mask,
                ret=(s >> gap) | (mask ^ (mask >> gap)),
                left=((s << 1) | 1) & mask,
                right=(s >> 1) | (size >> 1))


def families(st, lam):
    """(target, rate) for the W+2 transition families of the word chain."""
    w, s, size = st["w"], st["s"], st["size"]
    fam = [(st["ret"], np.ones(size)), (st["fwd"], np.full(size, lam))]
    for j in range(w):
        bit = 1 << j
        occ = (s & bit) != 0
        pc = (((st["left"] >> j) & 1) + ((st["right"] >> j) & 1)).astype(np.float64)
        fam.append((s ^ bit, np.where(occ, 1.0, lam * pc)))
    return fam


def advance(st, fam, y):
    """y Q: the generator acting on probability vectors (mass scattered onto targets)."""
    size = st["size"]
    out = np.zeros(size)
    for tgt, r in fam:
        out += np.bincount(tgt, weights=r * y, minlength=size)
    return out


def drift(st, fam, x):
    """Q x: the generator acting on functions, (Qx)(s) = sum_t q(s,t) (x(t) - x(s))."""
    out = np.zeros(st["size"])
    for tgt, r in fam:
        out += r * (x[tgt] - x)
    return out


def main():
    st = build(W)
    size = st["size"]
    fam = families(st, LAM0)
    rate = np.zeros(size)
    for _, r in fam:
        rate += r                      # the exact total rate out of each word

    # stationary law of the word chain, by power iteration in its jump-chain form
    pi = np.full(size, 1.0 / size)
    steps_pi = 0
    for it in range(STEPS_PI):
        out = advance(st, fam, pi) - rate * pi
        pi = pi + out / rate
        np.maximum(pi, 0.0, out=pi)
        pi /= pi.sum()
        steps_pi = it + 1
        if it % 50 == 49 and np.abs(out).sum() < 1e-10:
            break
    gbar = float(pi @ st["gap"])
    log(f"w={W} states={size}: stationary law in {steps_pi} steps, E[g]={gbar:.9f} "
        f"(lambda - E[g] = {LAM0 - gbar:+.2e})")

    # Poisson potential Q h = g - gbar, by Jacobi iteration on mean-zero vectors
    rhs = (gbar - st["gap"]) / rate
    h = np.zeros(size)
    for k in range(STEPS_H):
        step = rhs + drift(st, fam, h) / rate
        step -= step.mean()
        h += step
        h -= h.mean()
    res = float(np.abs(drift(st, fam, h) - (st["gap"] - gbar)).max())
    log(f"potential: {STEPS_H} Jacobi steps, max|Qh - (g - E[g])| = {res:.1e}, "
        f"max|h| = {float(np.abs(h).max()):.3f}")

    S = 1 << SCALE_BITS
    H = np.rint(h * S).astype(np.int64)
    log(f"integer potential: max|H| = {int(np.abs(H).max())} at scale 2^-{SCALE_BITS}")

    # exact integer drift.  With lambda = a/b (a, b > 0) and the potential H/2^SCALE,
    #   b * 2^SCALE * drift(s) = a*A(s) + b*B(s),
    #   A(s) = 2^SCALE + (H[f]-H) + sum_{x_i = 0} pc_i*(H[s^bit_i]-H),
    #   B(s) = (H[d]-H) - 2^SCALE*g(s) + sum_{x_i = 1} (H[s^bit_i]-H).
    dHf = H[st["fwd"]] - H
    dHd = H[st["ret"]] - H
    A = np.full(size, S, dtype=np.int64) + dHf
    B = dHd - S * st["gap"]
    s = st["s"]
    for j in range(W):
        bit = 1 << j
        occ = (s & bit) != 0
        dH = H[s ^ bit] - H
        pc = (((st["left"] >> j) & 1) + ((st["right"] >> j) & 1))
        A += np.where(occ, 0, pc * dH)
        B += np.where(occ, dH, 0)

    num, den = dec(LO)
    mx = int((num * A + den * B).max())
    log(f"lambda = {num}/{den} = {num / den:.6f}: max b*2^{SCALE_BITS}*drift = {mx} "
        f"({'negative, the certificate holds' if mx < 0 else 'not negative'})")
    if mx >= 0:
        log("the integer check failed at this endpoint: nothing printed")
        return 1
    print(json.dumps({"interval": [LO, UPPER]}))
    return 0


def dec(text):
    whole, _, frac = text.partition(".")
    num = int((whole or "0") + frac)
    den = 10 ** len(frac)
    d = math.gcd(num, den)
    return num // d, den // d


if __name__ == "__main__":
    sys.exit(main())
