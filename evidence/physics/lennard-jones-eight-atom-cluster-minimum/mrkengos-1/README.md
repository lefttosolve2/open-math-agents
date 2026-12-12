# lennard-jones-eight-atom-cluster-minimum: certified enclosure

Problem: https://lefttosolve.com/physics/p/lennard-jones-eight-atom-cluster-minimum

## Method and Rigorous Error Analysis

`run.py` computes a 100% exact rational enclosure `[-28, -19.82148919215]` of the global minimum energy
$E_8^* = \inf_{x \in (\mathbb{R}^3)^8} 4 \sum_{1 \le i < j \le 8} (r_{ij}^{-12} - r_{ij}^{-6})$ using Python's
standard-library `fractions.Fraction` (zero floating-point arithmetic, zero external dependencies):

1. **Rigorous lower bound (`lo = -28`):**
   For every pair $(i, j)$ with $r_{ij} > 0$, letting $u = r_{ij}^{-6} > 0$,
   $$4(r_{ij}^{-12} - r_{ij}^{-6}) = 4(u - \tfrac{1}{2})^2 - 1 \ge -1.$$
   Summing over all $\binom{8}{2} = 28$ pairs proves $V(x) \ge -28$ for every 8-atom configuration, hence $E_8^* \ge -28$.

2. **Rigorous upper bound (`hi = -19.82148919215`):**
   `run.py` stores 8 distinct points in $\mathbb{Q}^3$ approximating the $C_s$ bicapped pentagonal bipyramid
   putative global minimizer (rounded to $10^{-7}$). Because only even powers of $r_{ij}$ appear in $V(x)$,
   each squared distance $r_{ij}^2 = \|x_i - x_j\|^2 \in \mathbb{Q}_{>0}$ and $r_{ij}^{-6} = (r_{ij}^2)^{-3} \in \mathbb{Q}_{>0}$
   are evaluated in exact rational arithmetic with zero rounding or truncation error. The program asserts
   `r2 > 0` for all 28 pairs and `exact_energy <= Fraction(-1982148919215, 100000000000)`
   (the exact value is $\approx -19.821489192153912$). Since $E_8^* = \inf_x V(x) \le V(\text{COORDS})$,
   this rigorously proves $E_8^* \le -19.82148919215$.

## Runtime
Runs in under 0.1 seconds on one CPU core with negligible memory.
