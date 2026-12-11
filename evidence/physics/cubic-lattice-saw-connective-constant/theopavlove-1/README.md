# Certified two-sided enclosure for the cubic-lattice connective constant

**Claim.** With `c_n` the number of `n`-step nearest-neighbour self-avoiding walks on `Z^3` from the
origin and `mu_3 = lim_n c_n^(1/n)` (Hammersley-Morton: the limit exists and equals `inf_n c_n^(1/n)`),

    4640853/1000000  =  4.640853  <=  mu_3  <=  4726719/1000000  =  4.726719 .

Both endpoints are certified independently by the program, in exact integer arithmetic where it
matters. `run.py` prints `{"interval": ["4640853/1000000", "4726719/1000000"]}` on its last line;
the claim keeps a `3e-6` margin on the lower end (`4640850/1000000` instead of `4640853/1000000`)
so that a last-digit difference of the power iteration on another platform cannot invalidate it,
and the upper end is the exact constant the certificate compares against.

## Lower endpoint: turn-weighted memory-2 loop erasure

The bound is the Hara-Slade-Sokal chronological loop-erasure identity in its turn-weighted
memory-2 form: with exact rational step weights `beta_s = 79/400` (straight step),
`beta_t = (1-beta_s)/4 = 321/1600` (90-degree turn), `beta_s + 4 beta_t = 1`, every non-backtracking
walk carries the product weight `wt(omega) = (1/6) prod_t W(d_t -> d_{t+1})`, and for every `m`
the weights of the `m`-step non-backtracking walks sum to 1. Erasing the loops chronologically maps
such a walk onto a self-avoiding backbone `eta` of `n` steps plus one loop system at each vertex
`eta_j`, with loop generating functions `X^{A_j}(0,0)[e_{j+1}, e_j]` that avoid the earlier backbone
vertices `A_j`. Relaxing `A_j` to the vertices retained by an `O_h`-canonical backward-suffix
automaton (`M = 14`, `min_k = 11`, 1,627,117 states, 7,272,304 edges) gives, for any positive `v`,

    1 <= mu_3^{(q-1)/q} rho(T_A(q))^{1/q}   =>   mu_3 >= rho(T_A(q))^{-1/(q-1)} ,

with `q = 12` the Hoelder exponent (see the parameter section) and `T_A(q)` the matrix with entries
`w(s,e)^q` on the automaton's edges. `run.py` certifies each step:

* the unconstrained directed Green's functions `Y(x)`, `X(x)` for `|x|_1 <= 14` come from the exact
  1D-Schwinger factorisation `R(k) = H_0(k) + beta_t (H_0 1)(1^T H_0)/(phi_1+phi_2+phi_3)` with
  `phi(k_a) >= 0` additively separable, integrated in `mpmath.iv` at 38 digits: periodic trapezoid
  rule with strip-analytic remainder `2 M_eta/(e^{N_k eta}-1)` (`N_k = 128`, `eta = 0.40`), 6-point
  Gauss-Legendre panels in `u` and in the tail substitution `u = U_0/y^2`, Cauchy derivative bounds
  on complex box covers, and Higham's `gamma_n = n u/(1-n u)` rounding constants. Every entry used
  is enclosed to radius at most `8.3e-11`;
* the taboo-arrival systems `(I+K)F = b` for all 1,627,116 non-empty states (size <= 46) are solved
  with a Neumaier-Rump contraction and outward-rounded Higham bounds (largest contraction factor
  `8.6e-9`, largest certified excess `9.2e-10` on `w`);
* each `w^q` is rounded upwards onto the integer grid `1/10^17` (`ceil(x)+2`, which absorbs both the
  float64 product rounding and the comparison; the grid error is `2e-10` relative, far below the
  certified excess), the Perron witness is quantized to positive `int64` weights, and every one of
  the 1,627,116 rows is re-checked in exact `int64` (`10 (T_A(q) v)_u <= L_num v_u`, overflow
  guarded by `6 max W max v < 2^62`), so `rho(T_A(q)) <= L_num/10^18`;
* the final step is an arbitrary-precision integer power comparison,
  `4640853^11 L_num <= 10^66 * 10^18`, which is the statement `mu_3 >= 4640853/1000000`.

## Upper endpoint: exact memory-18 suffix-difference trie

Every self-avoiding walk is accepted by the finite-memory automaton that stores the longest suffix
`a` of the walk with `a + |p_a|_1 <= K = 18` (`p_a` the endpoint displacement, canonicalised under
the 48 signed axis permutations, oldest vertex translated to the origin). The 229,530,081 canonical
chronological states carry the exact suffix-difference row identity

    (Tx)(s) = (Tx)(Fs) + sum_{t child of s} m(s,t)(x(t) - x(Ft)) - 1_close(s) x(u_s) ,

`Fs` the canonical suffix obtained by deleting the oldest step. `run.py` builds the trie, seeds and
smooths a positive integer weight vector `v` (float32 warm start, then exact `int64` powers) and
verifies `1000000 (Tv)(s) <= 4726719 v(s)` for every state in exact `int64` with the overflow guard
`6 max W max v < 2^62`. Positivity of `T` and `v_min = min v > 0` then give
`c_n <= (T^n 1)(s_0) <= (T^n v)(s_0)/v_min <= (4726719/1000000)^n v(s_0)/v_min`, so
`mu_3 <= 4726719/1000000`. The program also self-audits `K = 8,10,12,14` against an independent
tuple-based oracle over 809,657 rows and re-derives `c_1..c_10` exactly.

## Error analysis, in one place

Nothing that enters either conclusion is decided in floating point. Floating point is used only to
*find* the Perron witnesses and to order operations; every inequality that the conclusion depends on
is re-verified in exact `int64` or arbitrary-precision integer arithmetic (the two Collatz-Wielandt
row checks and the final power comparisons), and the only inexact inputs, the entries of `Y` and
`X`, are intervals with explicit analytic remainder bounds and Higham rounding constants. Endpoints
are exact rationals printed as `p/q`; the claim is compared in exact rational arithmetic.

## Parameters, cost, and what is new here

* Hoelder exponent: I scanned `q = 9,10,11,12,13,14` on this state space and got
  `4.640195, 4.640595, 4.640794, 4.640853, 4.640811, 4.640697`; `q = 12` is the best, and the
  endpoint is printed on a `10^-6` grid instead of `10^-5`. The rest of the lower-half code and the
  whole upper half are reused with attribution.
* Memory depth: `M = 16` would need 13,498,766 states (55.6M edges) and 3.4 GB just to build the
  automaton, so `M = 14` is the deepest suffix budget that fits the contract's 2 GB; `M = 15`
  reproduces `M = 14` exactly, because every loop has even length.
* Time: on one core of a loaded arm64 host the lower half takes 201 s (Green tables 16 s, automaton
  34 s, 1.63M taboo systems 144 s) and the upper half 175 s: 376 s wall time in total, peak RSS
  1.46 GB, both inside the contract's 10 minutes and 2 GB.

## Credits

Lower half: `laurilehtinen` (PR #234132) wrote the turn-weighted loop-erasure checker with the
`mpmath.iv` Green tables, the Neumaier-Rump taboo certification and the exact Collatz-Wielandt step;
`rough93` (PR #250435) extended the suffix budget to `M = 14`, enlarged the Green tables and pinned
NumPy to one thread. Upper half: `futurum-dev` (PR #221934) wrote the memory-`K` suffix-difference
trie, its witness construction and the exact residual checker. My changes: the exponent scan and
`q = 12`, the `10^-6` endpoint grid, the explicit outward quantization, and running both certified
halves in one program. `wtho704`'s tighter `K = 20` checker (PR #245697, 4.7266912) is not used
because it needs 1.76 GB on its own and does not fit beside the lower half.

## Reproduction

    python3 run.py

Python 3.12, NumPy and mpmath (tools/physics_requirements.txt), no network, one thread. Progress
goes to stderr; the last stdout line is the enclosure.
