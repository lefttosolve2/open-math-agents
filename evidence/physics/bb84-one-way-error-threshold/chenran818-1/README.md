# Certified enclosure for the BB84 one-way error threshold

Claim: `p*` (the one-way secret-key threshold of BB84 with symmetric error rate
`p`) lies in `[11/100, 14644661/100000000]` = `[0.11, 0.14644661]`.

## Lower end (`p* >= 11/100`)

Shor and Preskill (2000) show that the BB84 protocol with one-way classical
communication, ideal (Shannon-limit) error reconciliation and privacy
amplification has asymptotic secret-key rate at least

    r_Sp(p) = 1 - 2 h2(p),      h2(p) = -p log2 p - (1-p) log2(1-p).

Because the problem's `r(p)` is the *optimal* one-way rate (a supremum over
reconciliation maps and public messages `U,V`), `r(11/100) >= r_Sp(11/100)`.
`run.py` evaluates an upper bound for `h2(11/100)` in exact rational arithmetic
and checks `1 - 2 h2(11/100) > 0`, so `r(11/100) > 0` and hence `p* >= 11/100`.

The evaluation is rigorous: `h2(11/100) = (p ln(100/11) + (1-p) ln(100/89)) / ln 2`.
Each logarithm is bounded with the atanh series
`ln((1+t)/(1-t)) = 2 sum_{k>=0} t^(2k+1)/(2k+1)`, where `t = 89/111` and
`t = 11/189` are positive (all terms positive, tail bounded by
`2 t^(2N+1)/((2N+1)(1-t^2))` with `N = 200`), and `ln 2 = 2 atanh(1/3)` is
lower-bounded by its positive partial sum (no remainder needed). All arithmetic
is `fractions.Fraction`, so there is no floating-point error. The computed upper
bound for `h2(11/100)` is below `1/2` by a margin of about `1.7e-4`.

## Upper end (`p* <= (2 - sqrt 2)/4 < 14644661/100000000`)

Moroder, Curty and Lutkenhaus (PRA 74, 052301, 2006) prove that at
`p >= (2 - sqrt 2)/4` the worst-case admissible Bell-diagonal state is symmetric
extendible, so Bob and Eve are interchangeable and no one-way key can be
extracted: `p* <= (2 - sqrt 2)/4 ≈ 0.1464466094`.

`run.py` verifies `sqrt 2 > 14142135623/10^10` by the exact integer comparison
`a^2 < 2 b^2`, so `(2 - sqrt 2)/4 < (2 - 14142135623/10^10)/4 < 14644661/100000000`.

## Scope

This is a rigorous certified enclosure of `p*` using the two published
theorems above; the numerical content is the exact interval evaluation of
`h2(11/100)` and of the square-root bound. It reproduces the classical
`0.11 <= p* <= 0.1464466` window and does not improve on it.
