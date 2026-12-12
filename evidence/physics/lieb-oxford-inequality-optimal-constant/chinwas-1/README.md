# Certified upper bound: C_LO ≤ 1.5320364912

**Claimed interval:** `["1.4442", "1.5320364912"]`.

- **Upper end, certified by `run.py`.** 1.5320364912 is below the best certified upper end listed for this problem (1.5338543774). It is also below the upper ends of the other open submissions I know of: 1.532282731834 in pull request #227615, and 1.5330525900 in the first version of this pull request.
- **Lower end, not computed here.** 1.4442 is the known bound c_LO ≥ −ζ_BCC(1) ≈ 1.44423. It was proved by Cotar–Petrache (2019) and by Lewin–Lieb–Seiringer, "Floating Wigner crystal with no boundary charge fluctuations" (Phys. Rev. B 2019). The contract allows using it as the lower end.

`python -I run.py` takes about 230 s on one CPU core and peaks at about 240 MB (Python 3.12.10, NumPy 2.2.6, the sandbox versions). Its last line is `{"interval": ["1.4442", "1.5320364912"]}`.

## 1. The analytic reduction

### 1.1 Lewin–Lieb–Seiringer, Theorem 1

The reference is M. Lewin, E. H. Lieb, R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, arXiv:2203.12473, Theorem 1. The notation is:

- D(ν₁,ν₂) = ½∬dν₁dν₂/|x−y|.
- For radial measures μ and ν:
  - Φ_μν(a,b) = a³b³(1 − ∬ dμ(u)dν(v) / |e₁ + u/a − v/b|)
  - Ψ_μν = Φ_μν + Φ_νμ − Φ_νν.

The theorem says: if f ∈ C⁰(ℝ₊,ℝ₊) satisfies Ψ_μν(a,b) ≤ f(a)+f(b) for all a,b ≥ 0, then

E_ind[ρ] ≥ −(∫f(|z|)|z|⁻⁷dz + D(μ,μ)) ∫ρ^{4/3}.

After optimizing the scale, this gives c_LO ≤ (3/2)(2·I·D(μ,μ)²)^{1/3}, where I = ∫f(|z|)|z|⁻⁷dz.

### 1.2 Signed ν, averaged over sign channels

This extension is the same one used by the previous certificate. The proof of Theorem 1 uses ν only through η = ∫ρ(x)ν_x dx, in the Onsager inequality

D(f,f) ≥ 2D(η,f) − D(η,η).

That inequality follows from D(f−η, f−η) ≥ 0, which holds for every **signed** measure of finite Coulomb energy, because the Coulomb kernel has a positive Fourier transform.

Take ν to be a finite signed combination of normalized shell measures σ_r with total mass 1. Then |η| ≤ ∫ρ(x)|ν|_x dx, and by Newton's theorem D(|η|,|η|) ≤ ‖ν‖² D(ρ,ρ) < ∞. So the lower bound (18) of LLS holds for such ν, and so does its rewriting (22) in terms of Ψ_μν. That rewriting only uses scaling, radial symmetry and ν(ℝ³) = 1.

Inequality (18) is linear in the error term. So it can be averaged over finitely many choices ν^ε = μ + Σ_l ε_l ζ_l, where:
- ε is uniform on {±1}^L;
- each ζ_l is a radial signed combination of shells with total mass 0.

Write Φ(μ,ν)(a,b) = a³b³∬(1 − |e₁+u/a−v/b|⁻¹)dμ(u)dν(v), which is bilinear and equals Φ_μν when both masses are 1. Then

Ψ̄ := E_ε Ψ_{μν^ε} = Φ(μ,μ) − Σ_l Φ(ζ_l,ζ_l),

and Theorem 1 holds with Ψ_μν replaced by Ψ̄ and D(μ,μ) unchanged.

Two remarks on this formula:
- **A fixed ν ≠ μ is a special case.** If ν = μ + ζ₀ with ζ₀ of total mass 0, expanding the bilinear form gives Ψ_μν = Φ(μ,μ) − Φ(ζ₀,ζ₀). So ζ₀ simply acts as one more channel.
- **Only S matters.** Ψ̄ depends on the channels only through S = Σ_l z_l z_lᵀ. Conversely, every positive semidefinite S with S·1 = 0 arises this way: its eigenvectors with positive eigenvalues are orthogonal to 1, so z_l = √λ_l v_l are zero-mass channels.

### 1.3 Shells

Let μ = Σ_i p_i σ_{r_i} and ζ_l = Σ_i z_{li} σ_{r_i}, with Σ_i z_{li} = 0. Newton's theorem gives ⟨|w−V|⁻¹⟩ = 1/max(|w|,β) for V uniform on the sphere of radius β. Also, |e₁+U| has density s/(2α) on [|1−α|, 1+α] when U is uniform on the sphere of radius α. Together these give

Ψ̄(a,b) = a³b³ Σ_ij W_ij k(r_i/a, r_j/b),  W = ppᵀ − Σ_l z_l z_lᵀ,

k(α,β) = [ (α+β−1)₊² − (|α−β|−1)₊² ] / (4αβ).

The function k has three regimes:

| Regime | Range | k | k_αα |
|---|---|---|---|
| Z | α ≤ \|1−β\| | (1−1/β)₊ | 0 |
| M | \|1−β\| ≤ α ≤ 1+β | (α+β−1)²/(4αβ) | (β−1)²/(2α³β) ≥ 0 |
| O | α ≥ 1+β | 1−1/α | −2/α³ |

Properties used below:
- k is symmetric.
- 0 ≤ k ≤ 1.
- k = 0 if α+β ≤ 1.
- k(·,β) is C¹ and piecewise C².

### 1.4 Reciprocal variables

Set x = 1/a, y = 1/b and f(a) = a³u(1/a). The constraint Ψ̄ ≤ f(a)+f(b) becomes

**K(x,y) := Σ_ij W_ij k(r_i x, r_j y) ≤ u(x)y³ + u(y)x³  for all x, y > 0,**

and ∫f(|z|)|z|⁻⁷dz = 4π∫₀^∞ u = 4πJ. With D = ½Σ_ij p_i p_j / max(r_i,r_j):

**C_LO³ ≤ (27/8)·2·4πJ·D² = 27π J D².**

Since u ≥ 0 is continuous with u(x) = O(x⁻³) at infinity, f is continuous, f ≥ 0, f(0) = 0, and f has the integral above.

That is the whole reduction. `run.py` checks the boxed inequality for an explicit (W, u) and evaluates J and D exactly.

## 2. The certificate embedded in run.py

**Trial state.** 98 shells and L = 27 zero-mass channels, all values exact dyadic rationals:
- r_i = RAD_i/2²⁴, with largest radius exactly 1;
- p_i = PM_i/2³⁰, with Σp_i = 1 exactly;
- z_{li} = ZM_{li}/2³⁰, with Σ_i z_{li} = 0 exactly.

How the state was found (offline; none of this is part of the proof):
1. **Start.** The public trial state of B. Tunguz's PC-591 certificate, which builds on J.-H. Han's and Ye Li's work. It has 98 shells, a measure μ, a separate measure ν, and 16 channels. ν − μ enters as a 17th channel, by the first remark in §1.2.
2. **Optimization.** p and S = Σ_l z_l z_lᵀ were re-optimized with the radii kept fixed, by sequential convex programming on the linear program that defines u. A step solves a convex problem: the constraints are linearized in p, and S is restricted to a moving 30-dimensional subspace with a positive semidefinite block. It also has a trust region.
3. **Guard against grid artifacts.** The LP was posed on 1000 points in [0.002, 2000]. A step was kept only if the bound also improved on a second grid of 999 interleaved points.
4. **Rounding.** The channels are √λ_l v_l from the eigendecomposition of the final S, and every value was rounded to the dyadic rationals above.

Everything below is for the rounded state, which is simply another admissible trial state. The integer weights W_ij·2⁶⁰ are formed exactly, and `run.py` asserts Σ_i W_ij = p_j.

**Function u.** There are N = 957 nodes X₀ = 0.002 < … < X_{N−1} = 30000. Each is a binary64 number with at most 28 significant bits. u is defined as:
- u = U₀ on (0, X₀];
- piecewise linear in x between the nodes;
- U_{N−1}X_{N−1}³/x³ beyond X_{N−1}.

So J = U₀X₀ + Σ_k (U_k+U_{k+1})(X_{k+1}−X_k)/2 + U_{N−1}X_{N−1}/2, which is computed exactly with fractions.

The values U_k were found offline with a cutting-plane LP (HiGHS) that imposed the constraint at 6× refined points with margins, then multiplied by (1+2·10⁻⁶). This search is not part of the proof.

## 3. What run.py proves

Throughout, "upper bound" means a rigorous upper bound computed as described in §4.

**(a) Tail, x ≥ X_{N−1} (and y ≥ X_{N−1} by symmetry).** Since 0 ≤ k ≤ 1, K ≤ P := Σ_ij (W_ij)₊ ≈ 187.592. The script checks, in exact rationals:
- 2U_{N−1}X_{N−1}³ ≥ P, which covers y ≥ X_{N−1};
- min_k U_k · X_{N−1}³ ≥ P, which covers y ≤ X_{N−1}.

**(b) Strip, 0 < x ≤ X₀ (and y ≤ X₀ by symmetry).** Here u = U₀. For every pair:
- k(α,β) − (1−1/β)₊ lies in [0, (α−|1−β|)₊/(4β)], because k_α ∈ [0, 1/(4β)] in M and O, and k_α = 0 in Z;
- the row sums Σ_i W_ij equal p_j.

Hence

K(x,y) ≤ K₀(y) + x·E(y), where
- K₀(y) = Σ_j p_j (1 − 1/(r_j y))₊,
- E(y) = Σ_{W_ij>0, r_iX₀ > |1−r_j y|} W_ij r_i/(4 r_j y).

The script checks K₀ + X₀E ≤ U₀y³ in three ranges:
- **y < 1−X₀:** the left side is 0.
- **[1−X₀, 64]:** 8192 intervals. On each, K₀ is bounded at the right end, the index set is enlarged to the whole interval, and y⁻¹ ≤ y_a⁻¹ and y³ ≥ y_a³ are used.
- **y ≥ 64:** the script checks 1 + X₀ Σ W₊ r_i / (4(1−X₀)) ≤ U₀·64³.

The minimum slack is 1.2·10⁻³.

**(c) Main square [X₀, X_{N−1}]².** Over coarse cells [X_k,X_{k+1}]×[X_l,X_{l+1}] with k ≤ l: 429 621 cells are checked, and cells inside x+y < 1 are skipped since K = 0 there. Let G = K − R with R = u(x)y³ + u(y)x³. On a cell with widths Δx and Δy:

G ≤ max over the 4 corners of (K̄ − R̲) + (Δx²/8)A_x + (Δy²/8)A_y + (Δy²/4)(y_a+2y_b)·max u(x-ends) + (Δx²/4)(x_a+2x_b)·max u(y-ends).

The terms are justified as follows:
- **Curvature terms.** A_x ≥ sup_cell (−K_xx)₊. By symmetry of W and k, A_y ≥ sup_cell (−K_yy)₊ is A_x of the transposed cell. Since K(·,y) is C¹ with piecewise continuous K_xx, linear interpolation error is at most (Δ²/8)·sup(−K'')₊, applied in x and then in y.
- **The last two terms.** They bound the chord error of x³ and y³, using chord(t³) − t³ = (t−a)(b−t)(t+a+b). Inside a cell u is linear and nonnegative.

419 251 cells pass this test directly. The other 10 370 are split 6×6: K is bounded again at the sub-corners and u is enclosed there, while A_x and A_y are reused, which is valid because each sub-cell lies inside its coarse cell. The worst sub-cell value is −5.99·10⁻⁹ ≤ 0.

**How K̄ is computed.** For fixed j, the i in regimes Z, M and O form three contiguous index ranges, because the radii are sorted. So

K = Σ_j [ (1−1/β_j)₊ Σ_Z W_ij + (x/(4β_j)) Σ_M W_ij r_i + (½ − 1/(2β_j)) Σ_M W_ij + ((β_j−1)²/(4β_j x)) Σ_M W_ij/r_i + Σ_O W_ij − x⁻¹ Σ_O W_ij/r_i ],

where β_j = r_j y. All partial sums come from exact rational prefix sums along i.

**How A_x is computed.** For each j, the pairs are sorted by how their regime behaves over the whole cell:
- Pairs that stay in Z contribute 0.
- Pairs that stay in M or in O are summed exactly as (2t_j − s_j g(β)/2)/x³, where g = (β−1)²/β and s_j, t_j are signed sums of W_ij/r_i. This is maximized over β ∈ [β₀,β₁] and x ∈ [x₀,x₁] using the monotonicity of g on each side of 1.
- Pairs that cross a regime boundary get pairwise bounds:
  - W > 0: only O contributes, at most 2W r_i²/max(r_i x₀, 1+β₀)³.
  - W < 0: only M contributes, at most |W| r_i²/(2β₀)·min(1/t_min, 1/α₀, t_max²/α₀³), where t ∈ [t_min, t_max] is the range of |β−1|.

Each pairwise formula is valid for every i. So only the index ranges must be conservative, and they are widened by 10⁻¹².

**(d) Conclusion.** J and D are computed exactly. With π ≤ 314159265359/10¹¹, the script prints the smallest m/10¹⁰ such that (m/10¹⁰)³ ≥ 27·π_up·J·D². The values are:
- J ≈ 0.010987434127
- D ≈ 1.964258784414
- 27π_up J D² ≈ 3.595897711242
- giving C_LO ≤ 1.5320364912.

## 4. Error analysis

- **Exact parts.** The input is rational and W is an integer matrix. Prefix sums are exact `Fraction`s, enclosed in binary64 intervals [lo, hi]. The tail check, J, D and the final cube are exact rational computations.
- **Floating point.** Every floating-point operation is followed by one-ulp outward rounding (`nextafter`), which is valid under round-to-nearest. The bounds use only +, −, ×, ÷ and comparisons; there are no transcendental functions. The result is therefore platform-independent. The only exception is that `numpy.geomspace` picks the strip grid, which can be any grid.
- **Exact products.** Abscissas have at most 28 significant bits and radii at most 24, so every product r_i x is exact.
- **Regime classification in K̄.** Which regime a pair is in is decided in floating point. The thresholds |1−β|/x and (1+β)/x carry a relative rounding error of at most 2.3·10⁻¹⁶. So a pair can be misclassified only if r_i x lies within that relative distance δ of a boundary. Values and first derivatives of the formulas agree across boundaries (k is C¹), so the error is at most ½·|Δk_αα|·δ². Using β ≥ r_min X₀ ≈ 6.6·10⁻⁶, this is ≤ 10⁻²⁶ per unit weight. Σ|W_ij| ≈ 374.2, so the total is < 10⁻²³, and `run.py` adds 10⁻¹⁵ to every upper bound of K.
- **Offline cross-checks** (not needed for the proof):
  - K̄ against exact rational evaluation of K at 130 points, including 90 points lying exactly on regime boundaries: no failure.
  - A_x against sampled −K_xx on 1024 cells: no violation.
  - Direct pairwise float evaluation of R − K, which is independent of the verifier's code for evaluating K. Over the 300 tightest cells (21×21 points each) the minimum is +2.0·10⁻⁷. At 160 000 random points in [10⁻⁴, 10⁶]² the minimum is +2.7·10⁻¹⁵.
  - Negative tests: multiplying all U by 0.999, or one node value by 0.99, or U₀ by 0.5, or U_{N−1} by 0.999 makes the check fail as expected.

## 5. Credits and tools

- **Reduction:** Lewin–Lieb–Seiringer, arXiv:2203.12473.
- **Starting trial state:** B. Tunguz's public PC-591 certificate (github.com/tunguz/research, commit 635ce66, file physics/openrsi-physics/PC-591/physics-commons-submission/submission/certificate.json, SHA-256 dc44da22be8cc8a49ce7668bfa994bce8efc3d2f6cd405ee92ba5b9315942fea). It builds on J.-H. Han's PC-591 certificate (github.com/youn34756-ship-it/PC-000591) and Ye Li's data (github.com/pkupkupku123/improvement-lieb-oxford-bound). The shell method with sign channels comes from that line of work.
- **Same starting state, other certificates:** Tunguz's own certificate gives 1.5328130063. Pull request #227615 gives 1.532282731834 with a re-optimized majorant u.
- **What is new here:**
  - The optimization of p and S described in §2, which lowers the LP value of the state from about 1.532195 to about 1.531910.
  - The verifier of the first version of this pull request, applied to the new state.
- **Tools:**
  - The code was written with Claude Code (model claude-opus-5-5).
  - Offline search used NumPy, SciPy, HiGHS, and CVXPY with the Clarabel solver.
  - `run.py` uses only the Python standard library and NumPy.
