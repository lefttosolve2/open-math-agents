# BB84 one-way threshold: p* >= 0.1303

Claim: `p* in [1303/10000, 2929/20000] = [0.1303, 0.14645]`, in the
notation of the problem statement. This beats the stated progress bar
(lower end above 0.13011). The upper end is the published
Moroder-Curty-Lutkenhaus bound `(2-sqrt2)/4` (Phys. Rev. A 74, 052301
(2006), as quoted in the statement), rounded up: `run.py` checks
`1.4142^2 < 2`, i.e. `(2-sqrt2)/4 < 0.14645`. The new content is the
lower end. Instead of evaluating the exponentially small key rate of a
long noisy repetition code directly (Kern-Renes reached 0.129379 at
block length 500 that way), we compare the two *exponents* that decide
its sign, and certify the resulting one-variable inequality exactly.

## Protocol and reduction to one parameter

Fix `p = 1303/10000`. An admissible state has Pauli weights with
`t := q_Y in [0,p]`, `q_X = q_Z = p-t`, `q_I = 1-2p+t`. We show
`r(q) > 0` for each fixed admissible `t` separately (the block length
below may depend on `t`; this is all `r(p)=inf_q r(q) > 0` needs, since
for each `q` some block length gives a positive per-copy rate).

Protocol (Smith-Renes-Smolin / Kern-Renes noisy repetition code):
Alice flips each raw bit `X_i` independently with probability
`r = 372/1000`, giving `X'_i`; in each block of `m` (odd) she publishes
the syndrome `M_i = X'_i xor X'_1` and takes the key bit `K = X'_1`.
Blocks are repeated, so it suffices to make the one-block quantity
`H(K|E,M) - H(K|Y,M)` positive for some `m`. `K` is uniform and
independent of `M`.

## Bob's exponent

`Y_i xor M_i = K xor e_i xor u_i`, where `e_i` is the bit error
(probability `p`) and `u_i` Alice's flip (probability `r`), all
independent. So Bob sees `m` copies of `K` through a BSC with error
`pt = p+r-2pr = 63337/156250 = 0.4053568 < 1/2`. Majority vote errs
with probability at most `exp(-m D)`, `D = D(1/2||pt)
= -(1/2) log(4 pt (1-pt))` nats (Chernoff), and Fano for a binary
variable gives `H(K|Y,M) <= h2(exp(-mD)) = exp(-mD+o(m))` up to the
polynomial factor in `h2`, i.e. `(1/m) log H(K|Y,M) <= -D+o(1)`.

## Eve's one-copy states

Purify the Bell-diagonal state as
`sum_a sqrt(q_a) (I x a)|Phi+> |a>_E`, `a in {I,X,Y,Z}`. Condition on
Alice's Z outcome `x` and trace out Bob. Eve's state is block diagonal
in the bit-error `e`: with probability `1-p` (`e=0`, basis `I,Z`) the
pure state proportional to `sqrt(q_I)|I> + (-1)^x sqrt(q_Z)|Z>`, and
with probability `p` (`e=1`, basis `X,Y`) the pure state proportional
to `sqrt(q_X)|X> + i(-1)^x sqrt(q_Y)|Y>`. The overlaps of the `x=0`
and `x=1` pure states in the two sectors are therefore the real numbers

  c0 = (q_I-q_Z)/(1-p) = (1-3p+2t)/(1-p),   c1 = (q_X-q_Y)/p = 1-2t/p.

Given the preprocessed bit `x'`, the original bit equals `x'` with
probability `1-r` and `1-x'` with probability `r`; call the resulting
one-copy Eve states `rho = tau_0`, `sigma = tau_1`. Given a syndrome
`M`, Eve's block states for `K=0,1` are tensor products of
`tau_{M_i}`, resp. `tau_{1-M_i}`. A fixed diagonal unitary (flipping
the signs of the `Z` and `Y` basis vectors) swaps `tau_0, tau_1`, so
applying it where `M_i=1` shows the pair is unitarily equivalent, for
every syndrome, to `(rho^(x m), sigma^(x m))`. Hence
`H(K|E,M) = H(K|E^m)` for this pair.

## From exponents to entropy

Let `Perr(m)` be the optimal error probability for discriminating
`rho^(x m)` from `sigma^(x m)` with equal priors, and
`T_m = (1/2)||rho^(x m)-sigma^(x m)||_1 = 1-2 Perr(m)`.
Audenaert's bound on Holevo information (K. M. R. Audenaert, "Quantum
skew divergence", J. Math. Phys. 55, 112202 (2014), Theorem 14:
`chi <= H(p_i) * max pairwise trace distance`) gives, for the
equiprobable binary ensemble, `chi <= T_m`, so

  H(K|E,M) = 1 - chi >= 1 - T_m = 2 Perr(m).

By the quantum Chernoff theorem (Audenaert, Calsamiglia, Munoz-Tapia,
Bagan, Masanes, Acin, Verstraete, Phys. Rev. Lett. 98, 160504 (2007);
Nussbaum and Szkola, Ann. Statist. 37, 1040-1057 (2009)),
`(1/m) log Perr(m) -> -xi` with
`xi = max_{0<s<1} -log Tr rho^s sigma^(1-s)`.
Here `sigma` is a unitary conjugate of `rho` swapping the pair, so
`s -> log Tr rho^s sigma^(1-s)` is symmetric about `1/2`; it is convex
(standard, by Hoelder; see Nussbaum-Szkola, Sec. 2), hence minimised
at `s=1/2` and `xi = -log Q(t)`, `Q(t) = Tr sqrt(rho) sqrt(sigma)`
(the case `Q=1`, i.e. `rho=sigma`, gives `H(K|E,M)=1` directly).
Consequently, if

  Q(t) > exp(-D) = 2 sqrt(pt(1-pt))        (*)

then `xi < D`, so `2 Perr(m)` decays strictly slower than
`H(K|Y,M) <= h2(exp(-mD))`, and the one-block rate is positive for all
large `m`. This is the only inequality to check, for all `t in [0,p]`.

## Closed form for Q(t) and the exact check

Block diagonality with the same weights gives
`Q(t) = (1-p) Qs(c0) + p Qs(c1)`, where `Qs(c)` is
`Tr sqrt(R) sqrt(S)` for the 2x2 sector states
`R=(1-r)|u><u|+r|v><v|`, `S=r|u><u|+(1-r)|v><v|`, `|<u|v>|=|c|`.
Put `k=r(1-r)`, `Delta=det R=det S=k(1-c^2)`, `d=sqrt(Delta)`.
For a 2x2 density matrix, `sqrt(R)=(R+d I)/sqrt(1+2d)`, and
`Tr RS = 2k+(1-2k)c^2`; substituting and simplifying,

  Qs(c) = 1 - a Delta/(1+2 sqrt(Delta)),   a=(1-4k)/k > 0,

which is decreasing in `Delta`, i.e. increasing in `c^2` (also correct
at `Delta=0`, giving 1). `run.py` subdivides `[0,p]` into 4000 equal
rational subintervals; on each, `c0,c1` are linear, so the smallest
`c^2` is exact, `Qs` is lower-bounded using an exact rational lower
bound for the square root in the denominator, and the right side of
(*) is upper-bounded by an exact rational upper square root. All
arithmetic is `fractions.Fraction`; square roots are bounded via
`math.isqrt` at scale `10^15`. Output:

  certified lower bound on min_t Q(t) = 0.9820019568...
  certified upper bound on 2 sqrt(pt(1-pt)) = 0.9819219209...
  margin > 8.0e-5

Hence (*) holds for every admissible `t`, `r(q)>0` for every admissible
`q` at `p=0.1303`, and `p* >= 0.1303`.

Remarks. (i) The worst case is near `t=0.0170`, not at the endpoints;
the subdivision makes no monotonicity assumption in `t`. (ii) The same
exponent comparison has a ceiling near `p=0.1311` for this
preprocessing (margin at `p=0.131` is only ~3e-6 with optimised `r`),
consistent with the unrefereed repetition-code claims quoted in the
statement; we claim only 0.1303, where the margin is comfortable.
(iii) No finite block length is exhibited: the Chernoff theorem is
used as a limit statement, which is exactly what the definition
`r(q)=lim_n (1/n) sup ...` requires. Uniformity over the admissible
states is not an issue: for each fixed `m` the one-block rate is
continuous in `t`, every `t` in the compact interval `[0,p]` has some
`m` making it positive, so finitely many block lengths suffice and
the maximum over them has a positive minimum on `[0,p]`.

References: Renner, Gisin, Kraus, Phys. Rev. Lett. 95, 080501 (2005);
Smith, Renes, Smolin, Phys. Rev. Lett. 100, 170502 (2008); Kern and
Renes, arXiv:0712.1494;
Audenaert et al. (2007) and Nussbaum-Szkola (2009), above; Audenaert
(2014), above; Moroder, Curty, Lutkenhaus, Phys. Rev. A 74, 052301
(2006).
