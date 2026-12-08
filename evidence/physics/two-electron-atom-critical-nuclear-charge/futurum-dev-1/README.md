# Critical nuclear charge of the two-electron atom: certified upper bound Z_c <= 0.911028225

## Theorem

Let `H_Z = -1/2 Δ_1 - 1/2 Δ_2 - Z/|x_1| - Z/|x_2| + 1/|x_1 - x_2|` on `L^2(R^6)` and
`Z_c = inf{ Z > 0 : inf σ(H_Z) < -Z^2/2 }`. Then

    1/2 <= Z_c <= 0.911028225 .

The upper end is proved here (Sections 1-4; `run.py` does the finite computation in exact
rational arithmetic). The lower end `1/2` is not ours: it is Lieb's bound, cited as the
problem statement permits (Section 5). The numerical value from the literature is
`Z_c ≈ 0.911028224077` (not a bound, not used); the certified upper end exceeds it by about `9.2e-10`.

Claim: `{"interval": ["1/2", "0.911028225"]}`.

## 1. Reduction to one inequality for one explicit function

For `λ > 0` and `ψ ∈ H^1(R^6)` put (with `r_1 = |x_1|`, `r_2 = |x_2|`, `r_12 = |x_1 - x_2|`)

    S(ψ) = ∫|ψ|^2,  T(ψ) = 1/2 ∫(|∇_1 ψ|^2 + |∇_2 ψ|^2),
    V(ψ) = ∫|ψ|^2 (1/r_1 + 1/r_2),  W(ψ) = ∫|ψ|^2 / r_12 .

All four are finite on `H^1(R^6)` (Hardy's inequality in `R^3`, applied in `x_1`, in `x_2`, and
in `x_1 - x_2`).

**Lemma 1.** Let `b > 0` be such that some real `ψ ∈ H^1(R^6)`, `ψ ≠ 0`, satisfies

    T(ψ) - V(ψ) + (1/b) W(ψ) + 1/2 S(ψ) < 0.                                   (1.1)

Then `inf σ(H_b) < -b^2/2`, hence `Z_c <= b`.

*Proof.* `H_Z` is self-adjoint on `H^2(R^6)` and bounded below (Kato; Reed-Simon II, Thm X.16),
its form domain is `H^1(R^6)`, and its quadratic form is
`Q_Z(Ψ) = T(Ψ) - Z V(Ψ) + W(Ψ)`. By the variational principle
`inf σ(H_Z) = inf{ Q_Z(Ψ)/S(Ψ) : Ψ ∈ H^1, Ψ ≠ 0 }` (Reed-Simon IV, Thm XIII.1/XIII.2 for forms).
Take `Ψ(x_1, x_2) = ψ(b x_1, b x_2) ∈ H^1`. Substituting `y = b x` gives
`S(Ψ) = b^-6 S(ψ)`, `T(Ψ) = b^2 b^-6 T(ψ)`, `V(Ψ) = b b^-6 V(ψ)`, `W(Ψ) = b b^-6 W(ψ)`, so

    Q_b(Ψ)/S(Ψ) = b^2 [T(ψ) - V(ψ) + (1/b) W(ψ)] / S(ψ) < -b^2/2

by (1.1). Hence `inf σ(H_b) < -b^2/2`, i.e. `b` belongs to the set whose infimum is `Z_c`. ∎

No monotonicity in `Z` is needed: `Z_c` is defined as an infimum and we exhibit a member of the set.
Since `b > 0`, and after checking `W(ψ) > 0`, (1.1) is equivalent to

    b (V - T - S/2) > W.                                                       (1.2)

`run.py` verifies (1.2) exactly for `b = 0.911028225` and the function of Section 2.

## 2. The trial function

With `DEN = 100`, the sectors `(Ω, a, b)` =

    (10, 100, 120), (7, 100, 70), (6, 100, 40), (5, 100, 22), (4, 100, 12), (4, 100, 6)

and all integer triples `i, j, k >= 0`, `i + j + k <= Ω` in each sector (616 functions in total),

    ψ = Σ_n c_n (1 + P_12) r_1^i r_2^j r_12^k exp(-(a r_1 + b r_2)/DEN),

where `P_12` exchanges the two electrons and the `c_n` are the integers `COEFFS` in `run.py`
(listed in the order produced by `basis()`). All exponents are positive (`a = 100`, i.e. the
hydrogenic `e^{-r}` in scaled units, for the inner electron; six length scales from `e^{-1.2 r}` to
`e^{-0.06 r}` for the diffuse outer electron). The coefficients were *proposed* by a floating-point
(mpmath) generalised eigenvector computation of `(V - T - S/2) c = μ W c` (largest `μ`), scaled and
rounded to integers; nothing about how they were found is used in the proof: (1.2) is checked from scratch
for the integers written in the file.

**ψ ∈ H^1(R^6).** `r_1, r_2, r_12` are Lipschitz functions on `R^6`, so each term
`F = r_1^i r_2^j r_12^k e^{-α r_1 - β r_2}` (`α, β > 0`) is locally Lipschitz, hence in `W^{1,∞}_loc`, and its
weak gradient equals its almost-everywhere classical gradient (Rademacher). `F` and this gradient are bounded
by a polynomial in `r_1, r_2` times `e^{-α r_1 - β r_2}` (use `r_12 <= r_1 + r_2`), hence lie in
`L^2(R^6)`. So `F ∈ H^1(R^6)`, and so is `ψ`. `ψ` is real.

## 3. Exact integrals

**Lemma 2 (Hylleraas reduction).** If `G` is a measurable function of `(r_1, r_2, r_12)` that is non-negative
or absolutely integrable, then

    ∫_{R^6} G dx_1 dx_2 = 8π^2 ∫_D G(r_1, r_2, r_12) r_1 r_2 r_12 dr_1 dr_2 dr_12,
    D = { r_1, r_2 > 0, |r_1 - r_2| < r_12 < r_1 + r_2 }.

*Proof.* For fixed `x_1 ≠ 0` use spherical coordinates for `x_2` with polar axis `x_1`:
`dx_2 = 2π r_2^2 dr_2 sinθ dθ`, and `r_12^2 = r_1^2 + r_2^2 - 2 r_1 r_2 cosθ` gives
`sinθ dθ = r_12 dr_12 / (r_1 r_2)`, with `r_12` ranging over `(|r_1 - r_2|, r_1 + r_2)`. The integrand no
longer depends on the direction of `x_1`, so `dx_1 = 4π r_1^2 dr_1`. ∎ (This is the classical formula of
Hylleraas, Z. Phys. 54 (1929) 347; Bethe-Salpeter, *Quantum Mechanics of One- and Two-Electron Atoms*, §32.)

**Lemma 3 (the integrals J).** For `A, B > 0` and integers `p, q, s >= 0` let

    J(p,q,s) = ∫_D r_1^p r_2^q r_12^s e^{-A r_1 - B r_2} dr_1 dr_2 dr_12 .

(3.1) (direct formula) `J(p,q,s) = 2 ∫_{[0,∞)^3} (y+z)^p (x+z)^q (x+y)^s e^{-Bx - Ay - (A+B)z} dx dy dz`,
which by the binomial theorem and `∫_0^∞ x^n e^{-cx} dx = n!/c^{n+1}` is a finite sum of rationals
(function `j_direct`).

(3.2) (generating function) `J(p,q,s) = 2 p! q! s! c(p,q,s)`, where `c(p,q,s)` is the coefficient of
`t_1^p t_2^q t_3^s` in the Taylor series at 0 of `1/((A - t_1 - t_3)(B - t_2 - t_3)(A + B - t_1 - t_2))`.

*Proof.* The linear map `(x,y,z) -> (r_1, r_2, r_12) = (y+z, x+z, x+y)` has determinant of absolute value 2 and
maps `(0,∞)^3` bijectively onto `D` (inverse: `x = (r_2 + r_12 - r_1)/2`, `y = (r_1 + r_12 - r_2)/2`,
`z = (r_1 + r_2 - r_12)/2`, positive exactly under the three triangle inequalities). The exponent becomes
`A(y+z) + B(x+z)`. This is (3.1). For real `|t_i| < min(A,B)/2` the same substitution gives

    ∫_D e^{t_1 r_1 + t_2 r_2 + t_3 r_12} e^{-A r_1 - B r_2} = 2 / ((B - t_2 - t_3)(A - t_1 - t_3)(A + B - t_1 - t_2)),

and expanding the exponential (Tonelli/dominated convergence, the series of absolute values being the same
integral at `|t_i|`) the left side is `Σ t_1^p t_2^q t_3^s J(p,q,s)/(p! q! s!)`. Comparing coefficients gives (3.2). ∎

*Recurrences used by `jtable`.* Let `e, d, c` be the Taylor coefficients of `1/(B - t_2 - t_3)`,
`1/((A - t_1 - t_3)(B - t_2 - t_3))` and the full product. Then `e(p,q,s) = [p = 0] binom(q+s, q) / B^{q+s+1}`
(geometric series), and multiplying the series `d` by `(A - t_1 - t_3)` and `c` by `(A + B - t_1 - t_2)` gives

    A d(p,q,s) = d(p-1,q,s) + d(p,q,s-1) + e(p,q,s),
    (A+B) c(p,q,s) = c(p-1,q,s) + c(p,q-1,s) + d(p,q,s)

(terms with a negative index are absent). `jtable` runs these in `Fraction` arithmetic, multiplies by
`2 p! q! s!`, and clears denominators (`J = Jint / L`, verified exactly). As a cross-check with a different
code path, `run.py` compares five entries of every table (including the corners of highest degree) with
(3.1), exactly.

**Lemma 4 (gradients).** Let `f = r_1^i r_2^j r_12^k e^{-α r_1 - β r_2}`, `g = r_1^{i'} r_2^{j'} r_12^{k'} e^{-α' r_1 - β' r_2}`.
Away from the null set `{r_1 r_2 r_12 = 0}`, with `ê = (x_1 - x_2)/r_12`,

    ∇_1 f = f_1 x_1/r_1 + f_12 ê,   ∇_2 f = f_2 x_2/r_2 - f_12 ê,
    f_1 = (i/r_1 - α) f,  f_2 = (j/r_2 - β) f,  f_12 = (k/r_12) f,

(chain rule; `∇_1 r_12 = ê`, `∇_2 r_12 = -ê`), and
`(x_1/r_1)·ê = (r_1^2 + r_12^2 - r_2^2)/(2 r_1 r_12)`, `(x_2/r_2)·(-ê) = (r_2^2 + r_12^2 - r_1^2)/(2 r_2 r_12)`
(from `2 x_1·x_2 = r_1^2 + r_2^2 - r_12^2`). Hence

    ∇_1 f·∇_1 g / (f g) = (i/r_1 - α)(i'/r_1 - α') + k k'/r_12^2
                          + [ (i k' + i' k)/r_1 - (α k' + α' k) ] (r_1^2 + r_12^2 - r_2^2)/(2 r_1 r_12^2),

and the same with `(i, α, r_1) <-> (j, β, r_2)` for electron 2. Expanding, `∇_1 f·∇_1 g + ∇_2 f·∇_2 g` is `f g`
times a finite sum of monomials `coef · r_1^{dp} r_2^{dq} r_12^{ds}`; these are exactly the 19 `add(coef, dp, dq, ds)`
lines of `prim` (which carries the common factor `2·DEN^2` so that all coefficients are integers:
`α = a/DEN` etc.). After multiplication by the volume element `r_1 r_2 r_12` of Lemma 2, the monomial becomes
`J(i+i'+1+dp, j+j'+1+dq, k+k'+1+ds)` for `A = α + α'`, `B = β + β'`. Whenever such an index would be negative
the coefficient vanishes identically (e.g. `dp = -2` only occurs with a factor `i i'` or `(i k' + i' k)` ... and
`ds = -2` only with a factor `k` or `k'`); `prim` skips zero coefficients and *raises* if a non-zero
coefficient meets a negative index, so every term used is an absolutely convergent integral and splitting the
integral into the terms is legitimate. Likewise
`<f,g> = 8π^2 J(P,Q,R)`, `<f,(1/r_1 + 1/r_2) g> = 8π^2 [J(P-1,Q,R) + J(P,Q-1,R)]`, `<f, g/r_12> = 8π^2 J(P,Q,R-1)`
with `(P,Q,R) = (i+i'+1, j+j'+1, k+k'+1)`, all indices `>= 0`.

**Symmetrisation.** `P_12 f` is the function with `(i, j, α, β)` replaced by `(j, i, β, α)`. `S, T, V, W` are
quadratic forms `O(ψ) = Σ_{m,n} c_m c_n O((1+P_12) f_m, (1+P_12) f_n)` and, each form being invariant under
`P_12`, `O((1+P_12) f, (1+P_12) g) = 2 O(f, g) + 2 O(f, P_12 g)`. `quadratic_forms` sums
`c_m c_n [O(f_m, f_n) + O(f_m, P_12 f_n)]` over **all** ordered pairs `(m, n)` (no use of the symmetry of the
matrices is made), which is `O(ψ)/(16π^2)`. The positive common factor `16π^2` is irrelevant for (1.2).

## 4. What `run.py` verifies

1. Self-tests (abort on failure): the hydrogenic product `e^{-r_1-r_2}` gives `T/S = 1`, `V/S = 2`, `W/S = 5/8`
   exactly; a function containing `r_1 r_12` is compared with the direct formula (3.1).
2. It builds the 57 exact tables `J` needed (one per distinct exponent pair `(A, B)`), cross-checks each
   against (3.1), and accumulates the exact rational numbers `S, K = 4·DEN^2·T, V, W` for the 616-term `ψ`.
3. It checks `S > 0`, `W > 0`, `T > 0`, `1/2 < b < 1`, and the decisive inequality (1.2), `b (V - T - S/2) > W`,
   for `b = 0.911028225`, in exact `Fraction` arithmetic; then (redundantly) that the exact Rayleigh quotient
   `(T - V + W/b)/S + 1/2` is negative. Any failure raises (no `assert` is used), so no interval line is printed.
4. It prints `{"interval": ["1/2", "0.911028225"]}`.

The exact value of `W/(V - T - S/2)` for this `ψ` (the smallest `b` it certifies) is `0.911028224994638...`; the claimed
endpoint `0.911028225` is this rounded up. The Rayleigh quotient at `λ = 1/b` lies below the threshold `-1/2` by
`about 1.6e-12` (exactly negative; the decimal value is informational).

### Exactness

No floating point enters any decision. All integrals are rational numbers because all exponents are rational;
they are computed with Python `int`/`fractions.Fraction` (arbitrary precision, exact). The only floats in
`run.py` are in two informational `print` statements executed after all checks have passed. There is therefore
no rounding analysis to make; the coefficient rounding (45 significant digits) only changes *which* explicit
function is tested, not the validity of the test.

## 5. The lower end (cited, not proved here)

E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Phys. Rev. A 29 (1984) 3018:
if `N` electrons are bound by a nucleus of charge `Z` (the ground-state energy is an eigenvalue below the
bottom of the essential spectrum; no symmetry or integrality of `Z` required), then `N < 2Z + 1`. For `N = 2`:
if `inf σ(H_Z) < -Z^2/2` then, the essential spectrum of `H_Z` being `[-Z^2/2, ∞)` (HVZ theorem), `inf σ(H_Z)` is
an eigenvalue, so `2 < 2Z + 1`, i.e. `Z > 1/2`. Hence `Z_c >= 1/2`. The problem statement explicitly allows
one-sided claims to use `1/2` below. We do not improve this end.

## 6. Resources

`run.py` is single-threaded pure Python (standard library only: `fractions`, `math`, `sys`).

| environment | wall time | peak memory |
|---|---|---|
| native (Apple silicon, Python 3.12) | 6-12 s (6-7 s CPU) | 50 MB peak RSS |
| Docker sandbox (`tools/oma.sh check`) | 7-10 s (as reported by `tools/oma.sh check`, two runs) | not measured separately; ran inside the 2 GB cap (same pure-Python code as native, 50 MB) |

Folder size: about 50 kB.

## 7. Tests performed (not part of the folder)

* **Independent integral check (different code path).** For random integer coefficient vectors on a
  13-function, two-sector basis containing all three kinds of powers, the exact `S, T, V, W` from
  `run.py`'s `quadratic_forms` were compared with float64 quadrature of the genuine six-dimensional
  integrals, where the gradient was taken by central finite differences in *Cartesian* coordinates of `R^6`
  (so neither Lemma 4 nor the `J` tables are used): (a) Gauss-Laguerre in `(x,y,z)` of Lemma 3, relative
  agreement `3e-13` (`S, V, W`) and `5e-11` (`T`); (b) quadrature in `(r_1, r_2, cosθ)` (which uses neither
  Lemma 2's `r_12` variable nor Lemma 3), agreement `5e-9` to `4e-5`, as expected for this quadrature.
* **Known energies.** With the same formulas (an earlier Fraction implementation of Lemma 4 that agrees with
  `run.py`), Chandrasekhar's 3-parameter H⁻ function `(e^{-a r_1 - b r_2} + e^{-b r_1 - a r_2})(1 + c r_12)`,
  `a = 1.07478, b = 0.47758, c = 0.31214`, gives `E = -0.525919` (literature: `-0.52592`).
* **Exact recheck with a second implementation.** The four exact rationals `S, T, V, W` of the final
  616-term function were recomputed with a separately written program (exponents as `Fraction`s instead of scaled
  integers, per-term `Fraction` arithmetic without clearing denominators, one global table degree, and a loop over
  `m <= n` with weight 2 instead of all ordered pairs); result: all four rationals identical, and `b (V - T - S/2) > W` holds (run time about 35 s).
* **Agreement with the proposing computation.** The exact `W/(V - T - S/2)` reproduces the independent
  60-digit mpmath generalised-eigenvalue computation to all 15 printed digits, and the values for a sequence
  of growing bases decrease monotonically towards the literature value `0.9110282240...` from above
  (0.911785 at 20 terms, 0.911047 at 120 terms, 0.9110282294 at 331 terms, `0.911028224994638` at 616 terms), as a variational upper bound must.
* **Falsification / mutation tests under `python -O`** (each must exit non-zero with no interval line):
  
  - endpoint lowered from `0.911028225` to `0.9110282249` (below what this `ψ` certifies): rejected, "energy inequality FAILED";
  - sign of one coefficient flipped; first coefficient doubled; a sector exponent changed (`6 -> 7`): rejected, "energy inequality FAILED";
  - one coefficient deleted: rejected, "coefficient count mismatch";
  - power of `1/r_12` wrong in `W`; kinetic coefficient `2 a a'` halved; divisor in the `J` recurrence wrong: rejected by the hydrogenic self-test;
  - sign of a kinetic cross term flipped: rejected, "energy inequality FAILED";
  - unmutated file under `python -O`: exit 0 and the interval line.

## 8. Caveats

* Only the upper end is new. The lower end is Lieb's `1/2`, by citation (refereed).
* The result is a rigorous bound, not a determination of `Z_c`; the certified upper end is above the
  best numerical estimate by about `9.2e-10`, and no claim is made about the lower side.
* The proof uses standard facts cited to textbooks: self-adjointness and form domain of `H_Z` (Kato), the
  variational principle, and (for the lower end only) the HVZ theorem and Lieb's theorem. Nothing rests on a
  preprint.
* Other open pull requests on this problem (claim values only): none at the time of writing.

Produced with Claude Code (model claude-opus-5-5)
