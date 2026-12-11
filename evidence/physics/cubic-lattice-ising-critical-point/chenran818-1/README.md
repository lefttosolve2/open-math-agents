# Certified one-sided bound for the 3D Ising critical point

Claim: the critical coupling `K_c` of the nearest-neighbour Ising model on the
simple cubic lattice satisfies `K_c ∈ [21424/100000, 2528/10000] =
[0.21424, 0.2528]`.

## Lower end (`K_c >= 0.21424`, computed)

Fisher's inequality (Fisher 1967) states `tanh K_c >= 1/mu`, where `mu` is the
connective constant of self-avoiding walks on `Z^3`. The rigorous bound
`mu <= 4.7387` was proved by Poenitz and Tittmann (Electron. J. Combin. 7,
2000) by a finite transfer-matrix computation. Therefore

    K_c >= artanh(1/mu) >= artanh(1/4.7387) = artanh(10000/47387).

`run.py` evaluates `artanh(10000/47387)` from below with the series
`artanh x = sum_{k>=0} x^(2k+1)/(2k+1)` (all terms positive for `x > 0`), in
exact `fractions.Fraction` arithmetic; the first 120 terms give
`0.21424737...`, and the program checks that this partial sum is at least
`21424/100000 = 0.21424`. Since the omitted terms are positive, the partial sum
is a rigorous lower bound for `artanh(1/4.7387)`, hence for `K_c`. (This
comparison is the consequence of the Poenitz-Tittmann bound that the problem
statement notes was not recorded.)

## Upper end (`K_c <= 0.2528`, published)

The infrared bound of Froehlich, Simon and Spencer (Comm. Math. Phys. 50,
1976) gives `K_c <= W/6`, where `W = 1.516386...` is Watson's integral; the
problem's contract allows the published bound `0.2528` as the other end of a
one-sided claim, so it is used here.

## Scope

This is a rigorous certified interval for `K_c`: the numeric content computed
by the program is the exact rational partial sum of the `artanh` series (no
floating point is used anywhere), combined with the two published theorems
above. It improves the recorded rigorous lower bound `0.208`.
