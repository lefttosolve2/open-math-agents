# Critical rate of the one-dimensional contact process: lambda_c >= 631/400 = 1.5775

**Claim.** `631/400 <= lambda_c <= 1.942`, for the basic nearest-neighbour contact process on Z with
recovery rate 1 and infection rate lambda per (infected site, neighbour) pair, exactly the
normalisation of the problem statement.

* Lower end `631/400 = 1.5775`: new, certified by `run.py` (Theorem below). It improves the published
  lower bounds 1.539 (Ziezold and Grillenberger 1988) and 1.5517 (Sudbury 2001).
* Upper end `1.942`: not ours. It is Liggett, "Improved upper bounds for the contact process
  critical value", Ann. Probab. 23 (1995) 697-723, cited as the problem brief permits.

Nothing below rests on a preprint; the proof of the lower bound is self-contained apart from the
standard graphical construction of the contact process (Harris 1978; Liggett, *Interacting Particle
Systems*, Springer 1985, Ch. III.6 and Ch. VI.1).

## 1. The truncated edge chain

Fix an integer N >= 3 (the window size) and lambda > 0. Let W = {0,1}^{N-1}. The *truncated edge
chain* is the continuous-time Markov chain Y_t = (r_t, s_t) on Z x W in which r is the right-most
infected site, s records which of the N-1 sites r-1, ..., r-N+1 are infected, and **every site
<= r-N is declared infected**. Write X(r,s) for this infinite set of infected sites
(X = {x <= r-N} + {r} + {r-j : s_j = 1}). The transitions from (r,s) are:

1. each infected site r-j, 1 <= j <= N-1, recovers at rate 1 (s_j: 1 -> 0);
2. each healthy site r-j, 1 <= j <= N-1, becomes infected at rate lambda*k, where k in {0,1,2} is
   the number of its two neighbours that lie in X (s_j: 0 -> 1);
3. at rate lambda the site r+1 becomes infected: r -> r+1, the window is re-read from the new edge
   (the old site r-N+1 is now at distance N and is declared infected);
4. at rate 1 the site r recovers: r -> r-g, where g in {1,..,N} is the distance from r to the next
   site of X, and the window is re-read from the new edge (sites <= r-N are infected).

For h: W -> R put F(r,s) = r + h(s) and let G be the generator,
(GF)(r,s) = sum over transitions of rate * (F(new) - F(old)); it depends on s only.

## 2. Theorem

**Theorem.** Let N >= 3 and lambda0 > 0. Suppose there are h: W -> R and eps > 0 with
(GF)(s) <= -eps for all 2^{N-1} window states s, at lambda = lambda0. Then the contact process
on Z with infection rate lambda0 started from {0} dies out almost surely, i.e. rho(lambda0) = 0,
and therefore lambda_c >= lambda0.

`run.py` verifies the hypothesis exactly for N = 25, lambda0 = 631/400, h = H/2^30 with an integer
vector H, and eps = 1/(400 * 2^30).

### Proof

*Step 0 (graphical construction).* Take independent Poisson processes: for every site x a process
of rate 1 of "recovery marks", and for every ordered pair of neighbours (x,y) a process of rate
lambda0 of "arrows x->y". The contact process eta_t started from eta_0 = {0} is obtained by: at a
recovery mark at x remove x; at an arrow x->y add y if x is in eta. eta_t is a finite set at all
times (its cardinality is dominated by a pure birth process with rate 2*lambda0 per particle), so
it changes finitely often in bounded time, and rho(lambda0) = lim_t P(eta_t non-empty) because the
events {eta_t non-empty} decrease in t (the empty set is absorbing).

*Step 1 (domination).* Build Y_t = (r_t, s_t) from the same marks, starting from r_0 = 0 and s_0 =
all ones (so X_0 = {x <= 0}), by the rules: at a recovery mark at a site x of X with r-N < x <= r,
remove x from X; at an arrow x->y with x in X and y not in X, add y to X (then necessarily
r-N < y <= r+1, and y = r+1 only if x = r); after either change let r' be the new maximum and add
all sites <= r'-N. All other marks are ignored. Only marks at the N+1 sites r-N+1, ..., r+1 and
arrows into them matter, so Y is a Markov chain with bounded rates, and reading off the rates gives
exactly the transitions 1-4 above (a recovery mark at r moves the edge to the next site of X, an
arrow r->r+1 moves it to r+1; a healthy window site with k neighbours in X receives arrows from X
at rate lambda0*k; the site r-N is always in X).

*Claim: eta_t is a subset of X_t := X(Y_t) for all t.* It holds at t = 0. Almost surely the marks
that change eta or Y form a locally finite sequence of distinct times, so it suffices to check
that one mark preserves the inclusion.
(i) Recovery mark at x: the new eta is eta minus {x}. Either the mark is ignored by Y (x is not in
X, or x <= r-N) and X is unchanged, so eta minus {x} is inside eta, hence inside X; or x is removed
from X and afterwards sites are only added, so the new X contains X minus {x}, hence eta minus {x}.
(ii) Arrow x->y: if x is not in eta, eta is unchanged and X can only grow. If x is in eta then x is
in X; either y is already in X, or the rule adds y to X. In both cases eta + {y} is inside the new X.

Consequently max(eta_t) <= r_t whenever eta_t is non-empty.

*Step 2 (mirror image).* Applying Step 1 to the reflected marks (x -> -x) gives a chain
Y'_t = (l_t, s'_t) with eta_t inside {x >= l_t}, and (-l_t) has the same law as (r_t) because the
family of Poisson processes is invariant in law under reflection. Hence

    P(eta_t non-empty) <= P(l_t <= r_t) <= P(r_t >= 0) + P(l_t <= 0) = 2 P(r_t >= 0).

*Step 3 (negative drift).* Let Lam = N(1 + 2*lambda0), an upper bound for the total jump rate of Y
(at most N recoveries at rate 1 and at most N-1 window infections at rate <= 2*lambda0 plus one at
rate lambda0), and J = N + 2 max|h|, an upper bound for |F(new) - F(old)| over all transitions
(|r' - r| <= N). By uniformisation Y_t = Z_{n(t)}, where Z is the discrete-time Markov chain with
kernel I + G/Lam and n(t) is an independent Poisson process of rate Lam. By hypothesis

    E[ F(Z_{n+1}) - F(Z_n) | Z_n ] = (GF)(Z_n)/Lam <= -eps/Lam.

Let D_n = F(Z_n) - F(Z_{n-1}) - E[F(Z_n) - F(Z_{n-1}) | Z_{n-1}]. These are martingale differences
with |D_n| <= 2J, hence orthogonal, and E[(D_1+...+D_n)^2] <= 4 J^2 n. Since
F(Z_n) <= F(Z_0) - n*eps/Lam + D_1 + ... + D_n, Chebyshev's inequality gives, for n > 2*Lam*(F(Z_0)+max|h|)/eps,

    P( F(Z_n) >= -max|h| ) <= P( D_1+...+D_n >= n*eps/(2 Lam) ) <= 16 J^2 Lam^2 / (eps^2 n).

If r_t >= 0 then F(Y_t) >= -max|h|. As n(t) -> infinity almost surely and is independent of Z,
P(r_t >= 0) <= P(n(t) < n0) + 16 J^2 Lam^2/(eps^2 n0) for every large n0, so P(r_t >= 0) -> 0.

*Step 4.* By Steps 2, 3 and 0, rho(lambda0) = lim_t P(eta_t non-empty) = 0. Since rho is
non-decreasing in lambda, rho = 0 on (0, lambda0], so lambda_c = inf{lambda : rho > 0} >= lambda0. QED

**Remark (relation to the literature).** Comparing the right edge of the contact process with a
finite chain that remembers a window behind the edge and treats everything further back as
infected is the idea of the "finite auxiliary processes" of Ziezold and Grillenberger (J. Appl.
Probab. 25, 1988). We did not rely on that paper: the theorem above is proved here in full. In our
normalisation the largest lambda0 for which a certificate exists (the zero of the stationary edge
speed of the truncated chain, floating-point estimates, not part of the claim) is about 1.5164 for
N = 12, slightly below 1.54 for N = 15, about 1.5753 for N = 24 and about 1.5779 for N = 25; the
gain here comes only from a much larger window (2^24 = 16,777,216 states), made possible by not solving the linear system
exactly: a floating-point guess for h is enough, because only the inequalities need to be exact.

## 3. What run.py does

1. `self_test()`: for n = 3..10 compares the vectorised operator `apply` on **all** states, with
   pseudo-random integer data and integer weights, against `reference_residual`, a separate
   site-by-site implementation of transitions 1-4 in Python integers. Any mismatch raises.
2. `propose()`: float32 nested iteration (window sizes 3..25, restarted GMRES written with NumPy)
   for the Poisson equation G(r + h) = const at lambda = 1.5775. **Heuristic, untrusted.**
3. `H = round(h * 2^30)` as int64.
4. `exact_check()`: computes, for all 2^24 states s,
   `out[s] = 400 * (sum of rate-1 terms) + 631 * (sum of rate-lambda terms)` for F = 2^30 r + H,
   which equals `400 * 2^30 * (G(r + H/2^30))(s)` at lambda = 631/400, in int64, and raises unless
   `max out <= -1`. It also re-computes `out[s]` with `reference_residual` (Python integers) for
   3000 states (fixed pseudo-random sample plus the special states 0, 1, all-ones, the arg-max, ...)
   and raises on any difference.
5. Prints the exact maximal drift `-2535283/6710886400` (about -3.8e-4) and the interval.

So the hypothesis of the Theorem holds with eps = 1/(400*2^30) (indeed with eps = 2535283/6710886400).

## 4. Exactness

No floating-point number enters the verified inequalities: H is an integer array and the check
uses only int64 additions, subtractions and multiplications by the Python integers 400, 631, g*2^30.
int64 arithmetic wraps silently, so `exact_check` first computes with Python integers the bound

    B = 631*(2M + U) + 400*(2M + N*U) + (N-1)*(400 + 2*631)*2M,   M = max|H|, U = 2^30,

and raises unless B < 2^62. Every intermediate array entry formed by `apply` is a partial sum of
terms whose absolute values add up to at most B (term (a): 631*|H' - H + U|; term (b):
400*|H' - H - g*U| with g <= N; N-1 flip terms, each at most 400*|D| plus 2*631*|D| with |D| <= 2M),
so no wrap-around can occur. In the actual run |h| is of order 10, so M is of order 10 * 2^30 and B of order 2^50; the
program does not rely on these figures, it checks B < 2^62 itself.
The rounding of h to H and all float32 errors only affect *which* H is tested, not the test.

## 5. Tests

* In-program: items 1 and 4 above (exhaustive small-n comparison, 3000-state exact spot check).
* Independent script (not shipped, different code path): the truncated chain was simulated on
  explicit sets of integer sites (a set of infected sites, remove/add a site, take the maximum) and
  its generator compared with `apply` on all states for N = 3..8 (exact integers): equal.
  For N = 4, 5, 6 the stationary distribution was computed in exact `Fraction` arithmetic by
  Gaussian elimination and the stationary edge speed alpha_N(lambda) evaluated just below and just
  above its zero: the pipeline of run.py (propose + exact_check) succeeded exactly when
  alpha_N < 0 and raised when alpha_N > 0, as it must (if alpha_N >= 0 no certificate can exist,
  since the stationary mean of GF is alpha_N).
* The operator was also compared with an independently assembled sparse matrix (SciPy) for
  N = 3, 4, 7, 10: agreement to rounding error.
* Falsification / mutation tests under `python -O` (each must exit non-zero with no interval line):
  1. lambda0 raised to 3157/2000 = 1.5785 (worsened endpoint, above the N = 25 threshold):
     `certificate FAILED`, exit 1;
  2. one entry of H corrupted (`H[12345] += 2^30`) before the check:
     `certificate FAILED`, exit 1;
  3. operator bug injected (the displacement -g of the edge dropped in `apply`):
     `self-test mismatch n=3 s=1`, exit 1;
  4. window reduced to N = 24 at the same lambda0 (a weaker chain cannot certify 1.5775):
     `certificate FAILED`, exit 1.
  In all four cases no interval line was printed.

## 6. Resources

* Native (Apple Silicon Mac, Python 3.12, one core): 117.8 s wall, 116.2 s CPU, peak memory
  footprint 1.33 GB (max RSS 1.40 GB).
* Docker sandbox of `tools/oma.sh check` (one CPU, 2 GB cap): exit 0 after 113 s.
* run.py sets `OPENBLAS_NUM_THREADS=1` (and the OMP/MKL analogues) before importing NumPy. Without
  this, the BLAS behind `np.dot` starts one thread per host core inside the one-CPU sandbox and the
  run becomes about ten times slower (measured); the setting affects speed only.
* Folder size: about 25 kB (no data files).

## 7. Caveats

* The bound is far from the numerical value lambda_c = 1.6489: the truncated chain converges
  slowly in N (the gain per unit of N is about 0.0026 at N = 25 and shrinking).
* Headroom: N = 26 would give roughly 1.580 but needs about twice the time and memory, which does
  not fit the 2 GB cap without restructuring; smaller instances of the same program were also run
  (N = 23 certifies 393/250 = 1.572 in 33 s, N = 24 certifies 63/40 = 1.575 in 68 s).
* Memory: the peak (1.33 GB) is below but not far from the 2 GB cap.
* The certificate vector H (16,777,216 integers) is recomputed on each run rather than shipped; the
  float proposal is deterministic on a given machine, and on any machine the program either
  verifies the inequalities exactly or raises. The margin (max drift about -3.8e-4 against
  GMRES/float32 errors of a few 1e-4) makes a failure on other hardware unlikely but not impossible; it
  would be a visible failure, never a wrong bound.
* The reviewer should check that transitions 1-4 as coded in `apply`/`reference_residual` are the
  chain of Section 1, and the domination claim of Step 1.
* Other open pull requests on this problem (claim values only): none at the time of writing.

produced with Claude Code (model claude-opus-5-5)
