# certified enclosure of `p_c^bond(Z^3)`

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

This contribution is a **two-sided rigorous enclosure**, not a new record: it certifies

    0.2110283411... = 10000/47387 <= p_c^bond(Z^3) <= 173648177667/500000000000 = 0.347296355334

and claims nothing stronger. Both ends are exact rationals; `claim.json` holds the same interval
that `run.py` prints, so the sandboxed re-run lies inside the claim by construction.

## Where the two ends come from

**Lower end.** `p_c^bond >= 1/mu_3`, where `mu_3` is the connective constant of `Z^3` (an open path
to infinity contains an open self-avoiding walk, and `P_p(|W_n| >= 1) <= (p mu_3)^n -> 0` when
`p < 1/mu_3`). Poenitz and Tittmann, *Improved upper bounds for self-avoiding walks in Z^d*,
Electron. J. Combin. 7 (2000) R21, prove `mu_3 <= 4.7387`, so `p_c >= 1/4.7387 = 10000/47387`,
which the program forms exactly as a `Fraction`.

**Upper end.** `p_c^bond(Z^3) <= p_c^bond(triangular) = 2 sin(pi/18)`, by the growth-process
comparison of Yu and Wierman, J. Appl. Probab. 58 (2021). The value `2 sin(pi/18)` is not quoted
as a decimal; the program computes a rational bracket for it from scratch and rounds outward.

## Error analysis (no floating point is used anywhere)

1. `pi` from Machin's formula `pi = 16 atan(1/5) - 4 atan(1/239)`. Each `atan(1/n)` is the
   alternating series `sum_k (-1)^k / ((2k+1) n^(2k+1))`, whose terms decrease to `0`, so two
   consecutive partial sums bracket the sum. The program takes them at `k <= 60`, giving a bracket
   of width `1.4e-87`; it asserts `3.14 < pi_lo < pi_hi < 3.15` as a guard.
2. `sin` on `[0, 1]` from its alternating Taylor series, again bracketed by consecutive partial sums
   (`k <= 40`, terms decreasing because the argument is `pi/18 < 0.175`).
3. `sin` is increasing on `[0, pi/2]`, so `sin(pi/18) <= sin_upper(pi_hi/18)`, and the upper end is
   `2 sin_upper(pi_hi/18)` rounded **up** to a multiple of `10^-12` (`ceil_at`), i.e. outward.
4. The lower end is exact rational arithmetic on the published constant `4.7387`.

`run.py` runs in well under a second and prints `{"interval": ["10000/47387",
"173648177667/500000000000"]}` on its last line.

## What this does and does not settle

It does not improve on the published rigorous bracket: the brief's progress marks are a lower end
above `0.2113` (which needs a better bound on `mu_3`) and an upper end below `2 sin(pi/18)` (which
needs a growth-process comparison sharper than the triangular lattice). It certifies the quantity
to the best published rigorous accuracy, with every step of the arithmetic reproducible exactly.
Run `python3 run.py` to see the interval; the numbers are deterministic, so no run-to-run slack is
needed in `claim.json`.
