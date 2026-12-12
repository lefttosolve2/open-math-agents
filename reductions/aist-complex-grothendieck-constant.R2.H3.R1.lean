import OMAReductions.R_aist_complex_grothendieck_constant_R2

/-!
# Finite witnesses from the linear and cubic Gaussian projections

Reduction aist-complex-grothendieck-constant.R2.H3.R1 of aist-complex-grothendieck-constant.R2.H3.
Credit: @dywsy21

The construction is based on sections 7 and 8 of Steven Heilman, Chris Jones and
Giulio Malavolta, Sharper Bounds for the Complex Grothendieck Constant,
https://arxiv.org/abs/2609.25462.

* H1 asks for the polar change of variables on a uniform polar grid.
  It is independent of the prices. The sector moments factor into angular
  and radial integrals, including an unbounded outer annulus.
* H2 is the finite price certificate of section 8.2, with the free coefficients
  specialized as below. We evaluate the angular Fourier integrals in closed
  form. Only the radial moments in the six by six Gram matrices require
  integration. We rotate the distinguished coordinate so that the two
  positive prices P and Q need only be found for real nonnegative u.

To pass between them we prove a signed cubature lemma. On each cell, append
the quadratic cost to the vector of monomials. Its integral is a finite real
linear combination of point evaluations, since the span of the range is
finite dimensional and closed. Hence the same weights match both the required
moments and the cost. Positivity is used in the two Young inequalities before
cubature, so no sign restrictions are needed on the quadrature weights.
We then expand the cost in the six monomials of bidegrees D. In this order
the residual polynomial has vector (u-a, a, b, c-2d, d, e). The coefficient
of each product in the Hermitian pairing is precisely the moment obtained
by adding one bidegree to the transpose of the other.

We prove the fourth and sixth cumulant formulas of equation (8.12) here.
Gaussian integration by parts and polarization express each real Wick cubic
as a linear combination of Hermite polynomials of linear forms. The three
count_wick lemmas evaluate the derivative recursion up to permutations of the
vertices. The contract lemmas rewrite the connected graph sums as tensor
contractions. The disconnected terms cancel from the cumulants. In particular
the term A₀ can be expressed by pairing two copies of D with swapped indices,
so no diagonalization is needed.

We derive the real fourth and sixth cumulant estimates by matrix
Cauchy-Schwarz. The inequality with constant 68 follows by splitting the
nonnegative quadrant at a = 2b. Averaging over four complex phases then
gives the absolute moments of a complex cubic. We bound its first moment
by integrating a sum of squares.

On the complex product Gaussian space let P be the linear subspace and Q the
orthogonal complement of P inside the span of the linear and (2,1) cubic terms.
The operator is the projection onto P minus 37/50 times the projection onto Q.
We rotate the projection of (f+g)/2 onto the first coordinate. On each slice
the projection of (f-g)/2 onto Q has six modes, with conditional mean u in the
residual cubic space. The moment estimates control the average of the
polynomial from H2.

To relate H2 to the price certificate in section 8.2, write D and G for the
inverses of the real blocks E and R of a given row, using indices starting at 1.
Use the coefficients
  (r,s) = ε (D₁₂, √2 D₁₃) / (1 + D₁₁),    v = ε √2 G₁₂ / (1 + G₁₁),
  (j,k) = 2(ε-δ) (r,s),                    m = 2 ε v.
For residual phase δu the remaining two complex blocks of the free variable
in (8.9) are
  ((ε-δ)u - ra - s conj b, εa, ε√2 conj b),    (εc - vd, ε√2 d).
Eliminating the first coordinate of each block by a Schur complement gives
the correction terms S and J in H2. Thus a polynomial P from (8.10) gives
the right hand side P(δ|u|) - δ|u|² - 2β²/ε, with the table scale δσ.
In H2 we round the permissible C up from the table values by
(67, 2468, 3094, 3095, 2253, 44, 44, 73, 73) times 10⁻⁶, respectively.
These increments can also be added to the constant coefficients of the
polynomial majorants to allow for errors when enclosing the price bounds.
The lemma price_profile checks every endpoint with the increased caps.
The proposed grids use (N,M,h) = (800,256,1/100) for rows 1, 2, 7, 8, 9 and
(400,128,1/50) for rows 3 through 6. Both grids have outer radius 8.
At a node, completing the square gives a finite test for the quadratic form.
Between nodes, interpolate both prices and use joint convexity of
(x,p) ↦ ‖x‖²/p for p positive in the free variables of equation (8.9).
The polar change of variables and numerical price certificate remain hypotheses.

For the finite witness we approximate the direction of a Gaussian vector by
a simple sphere-valued function. The matrix entries are the operator pairings of
the cell indicators. All scalar tests are represented exactly. The variance of
the squared length controls the loss in the vector test. In dimension
10⁷ we allow squared error 22 / 10⁸, so the remaining gap is at least
1 - (87/50) (22 / 10⁸) - (7/5) (714285 / 10⁶) = 1543 / 2500000000.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace OMA.R_aist_complex_grothendieck_constant_R2_H3_R1

/-- Polar change of coordinates, with the last radial bin extended to infinity.
Only monomials of degree at most six are needed to test the two prices. -/
def H1 : Prop :=
  let γ := (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))
  ∀ (N M : ℕ) (h : ℝ), 0 < M → 0 < h →
    let I := Fin (N+1) × Fin M
    let R := fun i : I => if i.1.val = N then Set.Ici (i.1.val*h)
      else Set.Ico (i.1.val*h) ((i.1.val+1)*h)
    let t := 2*Real.pi/M
    ∃ μ : I → Measure ℂ, (∀ i, μ i ≤ γ) ∧
      (∀ f : ℂ → ℝ, Integrable f γ →
        (∫ z, f z ∂γ) = ∑ i, ∫ z, f z ∂μ i) ∧
      ∀ (i : I) (a b : ℕ), a+b ≤ 6 →
        (∫ z, z^a * conj z^b ∂μ i) =
        ((∫ r in R i, r^(a+b+1)*Real.exp (-r^2)/Real.pi) : ℝ) *
          ∫ θ in Set.Ico (-Real.pi+i.2.val*t) (-Real.pi+(i.2.val+1)*t),
            Complex.exp (θ*Complex.I)^a * conj (Complex.exp (θ*Complex.I))^b

/-- Numerical price certificate for the nine profiles of section 8.2.
The quantities G are real parts of Hermitian pairings on the six monomials
with bidegrees D. For fixed u and prices this is a quadratic inequality in
the ten real components of a, b, c, d and e. -/
def H2 : Prop :=
  let ε := (37 / 50 : ℝ)
  ∀ l C : ℝ, (l,C) ∈
    [(121848821/10^9,725232/10^6), (232185104/10^9,763066/10^6), (333426881/10^9,819956/10^6),
     (492185281/10^9,949376/10^6), (610085330/10^9,1082902/10^6), (697084166/10^9,1197266/10^6),
     (782190305/10^9,1325155/10^6), (833308193/10^9,1408200/10^6), (884543194/10^9,1495850/10^6)] →
  ∀ σ x : ℝ, 0 ≤ σ → σ ≤ 49/50 → 0 ≤ x → x ≤ 31/4 →
    ∃ (β p₀ p₁ p₂ p₄ p₆ : ℝ) (r s v j k m : ℂ),
      0 ≤ p₁ ∧ 0 ≤ p₆ ∧
      2*β^2/ε +
        (p₀ + p₁*(49/50*σ) + p₂*σ^2 + p₄*((2+x^2)*σ^4) +
         p₆*((6+9*x^2+50*x^3)*σ^6)) ≤ C ∧
      ∀ u : ℝ, 0 ≤ u → ∃ (N M : ℕ) (h : ℝ), 0 < M ∧ 0 < h ∧
        let I := Fin (N+1) × Fin M
        let R := fun i : I => if i.1.val = N then Set.Ici (i.1.val*h)
          else Set.Ico (i.1.val*h) ((i.1.val+1)*h)
        let t := 2*Real.pi/M
        ∃ P Q : I → ℝ, (∀ i, 0 < P i) ∧ (∀ i, 0 < Q i) ∧
        let M₀ := fun (i : I) (a b : ℕ) =>
          let p := -Real.pi+i.2.val*t
          let q := -Real.pi+(i.2.val+1)*t
          let κ := ((a:ℂ)-b)*Complex.I
          ((∫ r in R i, r^(a+b+1)*Real.exp (-r^2)/Real.pi) : ℝ) *
            (if κ = 0 then ((q-p:ℝ) : ℂ) else (Complex.exp (κ*q)-Complex.exp (κ*p))/κ)
        let D : Fin 6 → ℕ × ℕ := ![(0,0),(1,1),(2,0),(1,0),(2,1),(0,1)]
        let G := fun i (A B : Fin 6 → ℂ) =>
          (∑ j, ∑ k, conj (A j)*B k*M₀ i ((D j).2+(D k).1) ((D j).1+(D k).2)).re
        ∀ a b c d e : ℂ,
        let L : Fin 6 → ℂ := ![0,0,0,l-2*β,β,0]
        let Y : Fin 6 → ℂ := ![(u : ℂ)-a,a,b,c-2*d,d,e]
        let S := ![r*a+s*conj b,0,0,v*d,0,0]
        let J := ![j*a+k*conj b,0,0,m*d,0,0]
        let W := ε • Y - S
        (∑ i, (((P i+Q i)*(M₀ i 0 0).re + G i (L+W) (L+W)/P i + G i (L-W) (L-W)/Q i)/2 +
          G i S S - ε*G i Y Y - G i Y J)) ≤ p₀ + p₁*u + p₂*u^2 + p₄*u^4 + p₆*u^6

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (P Q : Submodule ℂ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

lemma proj_in (v : E) : P.starProjection v ∈ P := by
  rw [Submodule.starProjection_apply]
  exact Submodule.coe_mem _

lemma proj_inner (v w : E) (hw : w ∈ P) : ⟪w, P.starProjection v⟫_ℂ = ⟪w, v⟫_ℂ := by
  rw [← P.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]

lemma proj_sq (v : E) : ⟪P.starProjection v, v⟫_ℂ = (‖P.starProjection v‖ : ℂ) ^ 2 := by
  rw [← proj_inner P v _ (proj_in P v), inner_self_eq_norm_sq_to_K]
  rfl

lemma proj_estimate (v w : E) (hw : w ∈ P) :
    2 * (⟪w, v⟫_ℂ).re ≤ ‖P.starProjection v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hm := sq_nonneg ‖w - P.starProjection v‖
  rw [norm_sub_sq (𝕜 := ℂ), proj_inner P v w hw] at hm
  change 0 ≤ ‖w‖ ^ 2 - 2 * (⟪w, v⟫_ℂ).re + ‖P.starProjection v‖ ^ 2 at hm
  linarith

lemma proj_near (v w : E) (hw : w ∈ P) (ho : Q ≤ Pᗮ) :
    ‖v‖ ^ 2 - (1 + 37 / 50 : ℝ) * ‖v - w‖ ^ 2 ≤
    ‖P.starProjection v‖ ^ 2 - (37 / 50 : ℝ) * ‖Q.starProjection v‖ ^ 2 := by
  have hwQ : Q.starProjection w = 0 :=
    (Q.starProjection_apply_eq_zero_iff).mpr <|
      (Submodule.mem_orthogonal' Q w).mpr fun u hu => (P.mem_orthogonal u).mp (ho hu) w hw
  have hq := Q.norm_starProjection_apply_le (v - w)
  rw [map_sub, hwQ, sub_zero] at hq
  have h1 := proj_estimate P v w hw
  have hh : ‖v - w‖ ^ 2 = ‖w‖ ^ 2 - 2 * (⟪w, v⟫_ℂ).re + ‖v‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
    rfl
  linarith [pow_le_pow_left₀ (norm_nonneg _) hq 2]

lemma signed_proj_diag (v : E) :
    (⟪v, (P.starProjection - (37 / 50 : ℂ) • Q.starProjection) v⟫_ℂ).re =
      ‖P.starProjection v‖ ^ 2 - (37 / 50 : ℝ) * ‖Q.starProjection v‖ ^ 2 := by
  have he : (37 / 50 : ℂ) = ((37 / 50 : ℝ) : ℂ) := by norm_num
  rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, he, Complex.sub_re,
    Complex.re_ofReal_mul, ← P.inner_starProjection_left_eq_right,
    ← Q.inner_starProjection_left_eq_right, proj_sq, proj_sq, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

lemma polar_proj (h k : E) :
    (⟪h + k, P.starProjection (h - k)⟫_ℂ).re =
      ‖P.starProjection h‖ ^ 2 - ‖P.starProjection k‖ ^ 2 := by
  have hc : ⟪k, P.starProjection h⟫_ℂ = conj ⟪h, P.starProjection k⟫_ℂ := by
    rw [inner_conj_symm, P.inner_starProjection_left_eq_right]
  have hp : ∀ u : E, (⟪u, P.starProjection u⟫_ℂ).re = ‖P.starProjection u‖ ^ 2 := by
    intro u
    rw [← P.inner_starProjection_left_eq_right, proj_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [map_sub, inner_sub_right, inner_add_left, inner_add_left, hc, Complex.sub_re,
    Complex.add_re, Complex.add_re, Complex.conj_re, hp, hp]
  ring

lemma signed_proj_cross (h k : E) :
    (⟪h + k, (P.starProjection - (37 / 50 : ℂ) • Q.starProjection) (h - k)⟫_ℂ).re =
      ‖P.starProjection h‖ ^ 2 - (37 / 50 : ℝ) * ‖Q.starProjection h‖ ^ 2 +
        (37 / 50 : ℝ) * ‖Q.starProjection k‖ ^ 2 - ‖P.starProjection k‖ ^ 2 := by
  have he : (37 / 50 : ℂ) = ((37 / 50 : ℝ) : ℂ) := by norm_num
  rw [sub_apply, smul_apply, inner_sub_right,
    inner_smul_right, he, Complex.sub_re, Complex.re_ofReal_mul, polar_proj, polar_proj]
  ring

lemma matrix_form {m : ℕ} (T : E →L[ℂ] E) (e : Fin m → E) (s t : Fin m → ℂ) :
    ⟪∑ i, s i • e i, T (∑ j, t j • e j)⟫_ℂ =
    ∑ i, ∑ j, ⟪e i, T (e j)⟫_ℂ * conj (s i) * t j := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, inner_smul_left]
  ring

lemma vector_form {m d : ℕ} (T : E →L[ℂ] E) (e : Fin m → E) (x : Fin m → Fin d → ℂ) :
    (∑ i, ∑ j, ⟪e i, T (e j)⟫_ℂ * ∑ k, conj (x i k) * x j k) =
    ∑ k, ⟪∑ i, x i k • e i, T (∑ j, x j k • e j)⟫_ℂ := by
  simp_rw [matrix_form T e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun k i => ∑ j, ⟪e i, T (e j)⟫_ℂ * conj (x i k) * x j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end Hilbert

section Functions

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma l2_inner {f g : Ω → ℂ} {u v : Lp ℂ 2 μ}
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) :
    ⟪u, v⟫_ℂ = ∫ z, conj (f z) * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with z hz hw
  rw [hz, hw, RCLike.inner_apply, mul_comm]

lemma l2_sq {f : Ω → ℂ} {u : Lp ℂ 2 μ} (hu : u =ᵐ[μ] f) :
    ‖u‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have hi : ⟪u, u⟫_ℂ = (‖u‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K u
  rw [Complex.ofReal_pow, ← hi, l2_inner hu hu,
    ← integral_complex_ofReal]
  refine integral_congr_ae <| Eventually.of_forall fun z => ?_
  dsimp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma l2_integrable_sq {f : Ω → ℂ} {u : Lp ℂ 2 μ} (hu : u =ᵐ[μ] f) :
    Integrable (fun z => ‖f z‖ ^ 2) μ := by
  have hf : MemLp f (↑(2 : ℕ)) μ := by simpa using (Lp.memLp u).ae_eq hu
  exact hf.integrable_norm_pow (by decide)

lemma l2_family {m : ℕ} [IsFiniteMeasure μ] (r : Ω → Fin m) (hr : Measurable r) :
    ∃ e : Fin m → Lp ℂ 2 μ, ∀ s : Fin m → ℂ,
      (⇑(∑ i, s i • e i)) =ᵐ[μ] fun z => s (r z) := by
  let χ : Fin m → Ω → ℂ := fun i z => if r z = i then 1 else 0
  have hχ : ∀ i, MemLp (χ i) 2 μ := by
    intro i
    have hm : Measurable (χ i) := Measurable.ite (measurableSet_eq_fun hr measurable_const)
      measurable_const measurable_const
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      simp only [χ]; split <;> simp)
  let e := fun i => (hχ i).toLp (χ i)
  refine ⟨e, fun s => ?_⟩
  have he : ∀ᵐ z ∂μ, ∀ i, (s i • e i) z = s i * χ i z := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (s i) (e i), (hχ i).coeFn_toLp] with z hz h
    change e i z = χ i z at h
    rw [hz, Pi.smul_apply, smul_eq_mul, h]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => s i • e i), he] with z hz h
  rw [hz, Finset.sum_apply]
  simp [h, χ]

end Functions

section Partition

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ}

/-- Approximate the direction by a simple map taking values on the same unit sphere.
The squared radial error is dominated by the variance integrand. -/
lemma simple_directions (X : Ω → EuclideanSpace ℂ (Fin d)) (hX : Measurable X)
    (y : EuclideanSpace ℂ (Fin d)) (hy : ‖y‖ = 1)
    (hi : Integrable (fun z => (‖X z‖ ^ 2 - 1) ^ 2) μ)
    (hv : (∫ z, (‖X z‖ ^ 2 - 1) ^ 2 ∂μ) ≤ 1 / 10000000) :
    ∃ F : SimpleFunc Ω (EuclideanSpace ℂ (Fin d)), (∀ z, ‖F z‖ = 1) ∧
      (∫ z, ‖F z - X z‖ ^ 2 ∂μ) ≤ 22 / 100000000 := by
  let f := fun z => if X z = 0 then y else ‖X z‖⁻¹ • X z
  have hf : Measurable f :=
    Measurable.ite (measurableSet_eq_fun hX measurable_const) measurable_const
      (hX.norm.inv.smul hX)
  have hf1 (z) : ‖f z‖ = 1 := by
    dsimp only [f]
    split_ifs with h
    · exact hy
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hf2 (z) : ‖f z - X z‖ ^ 2 ≤ (‖X z‖ ^ 2 - 1) ^ 2 := by
    dsimp only [f]
    split_ifs with h
    · simp [h, hy]
    have hn := norm_ne_zero_iff.mpr h
    have hs : ‖‖X z‖⁻¹ • X z - X z‖ = |1 - ‖X z‖| := by
      rw [show ‖X z‖⁻¹ • X z - X z = (‖X z‖⁻¹ - 1) • X z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      calc
        _ = |(‖X z‖⁻¹ - 1) * ‖X z‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg (X z))]
        _ = _ := by rw [sub_mul, inv_mul_cancel₀ hn, one_mul]
    rw [hs, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (1 - ‖X z‖))
      (show 0 ≤ ‖X z‖ ^ 2 + 2 * ‖X z‖ by positivity)]
  let S : Set (EuclideanSpace ℂ (Fin d)) := {v | ‖v‖ = 1}
  have hyS : y ∈ S := hy
  let A := SimpleFunc.approxOn f hf S y hyS
  have hA (n : ℕ) (z : Ω) : ‖A n z‖ = 1 := SimpleFunc.approxOn_mem hf hyS n z
  have hb (n : ℕ) (z : Ω) : ‖‖A n z - f z‖ ^ 2‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hu := norm_sub_le (A n z) (f z)
    rw [hA, hf1] at hu
    nlinarith [norm_nonneg (A n z - f z)]
  have ht : Tendsto (fun n => ∫ z, ‖A n z - f z‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht0 : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
    rw [← ht0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4)
      (fun n => (((A n).measurable.sub hf).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (hb n)) ?_
    refine Eventually.of_forall fun z => ?_
    have hz := SimpleFunc.tendsto_approxOn hf hyS (subset_closure (show f z ∈ S from hf1 z))
    simpa [A] using ((hz.sub (tendsto_const_nhds (x := f z))).norm.pow 2)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100000000 by norm_num))).exists
  have hn' : (∫ z, ‖A n z - f z‖ ^ 2 ∂μ) < 1 / 100000000 := hn
  refine ⟨A n, hA n, ?_⟩
  have hi' : Integrable (fun z => ‖A n z - f z‖ ^ 2) μ :=
    Integrable.mono' (integrable_const (4 : ℝ))
      (((A n).measurable.sub hf).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (hb n))
  have hdom := (hi'.const_mul 2).add (hi.const_mul 2)
  calc
    _ ≤ ∫ z, 2 * ‖A n z - f z‖ ^ 2 + 2 * (‖X z‖ ^ 2 - 1) ^ 2 ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hdom
      refine Eventually.of_forall fun z => ?_
      have htri : ‖A n z - X z‖ ≤ ‖A n z - f z‖ + ‖f z - X z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (A n z - f z) (f z - X z)
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖A n z - f z‖ - ‖f z - X z‖), hf2 z,
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    _ ≤ _ := by
      rw [integral_add (hi'.const_mul 2) (hi.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

lemma number_cells [Nonempty Ω] (F : SimpleFunc Ω (EuclideanSpace ℂ (Fin d)))
    (hF : ∀ z, ‖F z‖ = 1) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ (r : Ω → Fin m) (x : Fin m → Fin d → ℂ),
      Measurable r ∧ (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧ ∀ z k, x (r z) k = F z k := by
  classical
  let e := F.range.equivFin.toEmbedding.trans (Fin.castAddEmb 3)
  let _ : Nonempty ↥F.range := ⟨⟨F (Classical.arbitrary Ω), F.mem_range_self _⟩⟩
  let X (i : Fin (F.range.card + 3)) := (Function.invFun e i).val
  let R (z : EuclideanSpace ℂ (Fin d)) : Fin (F.range.card + 3) :=
    if hz : z ∈ F.range then e ⟨z, hz⟩ else 0
  refine ⟨F.range.card + 3, by omega, F.map R, fun i k => X i k, (F.map R).measurable, ?_, ?_⟩
  · intro i
    rw [← EuclideanSpace.norm_sq_eq, show ‖X i‖ = 1 from
      (SimpleFunc.forall_mem_range (f := F) (p := fun w => ‖w‖ = 1)).mpr hF _ (Function.invFun e i).property]
    norm_num
  · intro z k
    change X (R (F z)) k = _
    simp only [X, R, F.mem_range_self, ↓reduceDIte]
    rw [Function.leftInverse_invFun e.injective ⟨F z, F.mem_range_self z⟩]

end Partition

section FiniteWitness

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma bilinear_norm_bound (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ f g : Lp ℂ 2 μ, (∀ᵐ z ∂μ, ‖f z‖ ≤ 1) → (∀ᵐ z ∂μ, ‖g z‖ ≤ 1) →
      (⟪f, T g⟫_ℂ).re ≤ 714285 / 1000000)
    (f g : Lp ℂ 2 μ) (hf : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1) (hg : ∀ᵐ z ∂μ, ‖g z‖ ≤ 1) :
    ‖⟪f, T g⟫_ℂ‖ ≤ 714285 / 1000000 := by
  let a := ⟪f, T g⟫_ℂ
  by_cases ha : a = 0
  · change ‖a‖ ≤ _
    rw [ha, norm_zero]
    norm_num
  let c := conj a / (‖a‖ : ℂ)
  have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hc : ‖c‖ = 1 := by
    rw [show c = _ from rfl, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ha)]
  have hca : c * a = (‖a‖ : ℂ) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, mul_comm (conj a) a, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
  have hcg : ∀ᵐ z ∂μ, ‖(c • g) z‖ ≤ 1 := by
    filter_upwards [hg, Lp.coeFn_smul c g] with z hz hs
    rw [hs, Pi.smul_apply, norm_smul, hc, one_mul]
    exact hz
  have h := hT f (c • g) hf hcg
  rw [map_smul, inner_smul_right, hca, Complex.ofReal_re] at h
  exact h

variable [IsProbabilityMeasure μ] [Nonempty Ω] {d : ℕ}

/-- A signed projection with a nearly constant length family in its positive subspace
gives a finite witness. Both test vectors use the same partition. -/
lemma finite_witness
    (P Q : Submodule ℂ (Lp ℂ 2 μ)) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (ho : Q ≤ Pᗮ)
    (X : Ω → EuclideanSpace ℂ (Fin d)) (hX : Measurable X)
    (y : EuclideanSpace ℂ (Fin d)) (hy : ‖y‖ = 1)
    (hi : Integrable (fun z => (‖X z‖ ^ 2 - 1) ^ 2) μ)
    (hv : (∫ z, (‖X z‖ ^ 2 - 1) ^ 2 ∂μ) ≤ 1 / 10000000)
    (hP : ∀ k, ∃ w : Lp ℂ 2 μ, w ∈ P ∧ w =ᵐ[μ] fun z => X z k)
    (hT : ∀ f g : Lp ℂ 2 μ, (∀ᵐ z ∂μ, ‖f z‖ ≤ 1) → (∀ᵐ z ∂μ, ‖g z‖ ≤ 1) →
      (⟪f, (P.starProjection - (37 / 50 : ℂ) • Q.starProjection) g⟫_ℂ).re ≤ 714285 / 1000000) :
    ∃ m n d : ℕ, 3 ≤ m ∧ 3 ≤ n ∧
      ∃ a : Fin m → Fin n → ℂ, ∃ x : Fin m → Fin d → ℂ, ∃ y : Fin n → Fin d → ℂ,
        (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧ (∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) ∧
          ∀ s : Fin m → ℂ, ∀ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) → (∀ j, ‖t j‖ = 1) →
            (14 / 10 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖ <
              ‖∑ i, ∑ j, a i j * ∑ k, conj (x i k) * y j k‖ := by
  classical
  obtain ⟨F, hF, herr⟩ := simple_directions X hX y hy hi hv
  obtain ⟨m, hm, r, x, hr, hx, hcell⟩ := number_cells F hF
  obtain ⟨e, he⟩ := l2_family (μ := μ) r hr
  let T := P.starProjection - (37 / 50 : ℂ) • Q.starProjection
  refine ⟨m, m, d, hm, hm, fun i j => ⟪e i, T (e j)⟫_ℂ, x, x, hx, hx, ?_⟩
  intro s t hs ht
  have hsc : ‖∑ i, ∑ j, ⟪e i, T (e j)⟫_ℂ * s i * t j‖ ≤ 714285 / 1000000 := by
    have hb (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
        ∀ᵐ z ∂μ, ‖(∑ i, u i • e i) z‖ ≤ 1 := by
      filter_upwards [he u] with z hz
      rw [hz, hu]
    have hu (i) : ‖conj (s i)‖ = 1 := (Complex.norm_conj _).trans (hs i)
    have hb' := bilinear_norm_bound T hT _ _ (hb (fun i => conj (s i)) hu) (hb t ht)
    simpa only [matrix_form, starRingEnd_self_apply] using hb'
  let v (k : Fin d) := ∑ i, x i k • e i
  have hve (k) : (v k) =ᵐ[μ] fun z => F z k :=
    (he fun i => x i k).trans (Eventually.of_forall fun z => hcell z k)
  choose w hw hw' using hP
  have hd (k) : ⇑(v k - w k) =ᵐ[μ] fun z => F z k - X z k :=
    (Lp.coeFn_sub (v k) (w k)).trans ((hve k).sub (hw' k))
  have htot : ∑ k, ‖v k‖ ^ 2 = 1 := by
    simp_rw [fun k => l2_sq (hve k)]
    rw [← integral_finsetSum _ (fun k _ => l2_integrable_sq (hve k))]
    simp_rw [← EuclideanSpace.norm_sq_eq, hF]
    simp
  have hdiff : ∑ k, ‖v k - w k‖ ^ 2 ≤ 22 / 100000000 := by
    simp_rw [fun k => l2_sq (hd k)]
    rw [← integral_finsetSum _ (fun k _ => l2_integrable_sq (hd k))]
    simpa only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply] using herr
  rw [vector_form T e x]
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  change 14 / 10 * _ < ∑ k, (⟪v k, T (v k)⟫_ℂ).re
  simp_rw [show ∀ k, (⟪v k, T (v k)⟫_ℂ).re = _ from fun k => signed_proj_diag P Q (v k)]
  have lower := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => proj_near P Q (v k) (w k) (hw k) ho)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot] at lower
  linarith

end FiniteWitness

section Gaussian

variable {γ : Measure ℂ}
lemma radial_moment (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (k : ℕ) :
    ∫ z, ‖z‖ ^ k ∂γ = Real.Gamma (((k : ℝ) + 2) / 2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := k) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp_rw [Real.rpow_natCast, Real.rpow_two] at h
  rw [hg, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = (∫ z : ℂ, ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2)) / Real.pi := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    _ = _ := by rw [h]; field_simp

lemma radial_even (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (k : ℕ) : ∫ z, ‖z‖ ^ (2 * k) ∂γ = (k.factorial : ℝ) := by
  rw [radial_moment hg, ← Real.Gamma_nat_eq_factorial]
  congr 1
  push_cast
  ring

lemma radial_integrable (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (k : ℕ) : Integrable (fun z => ‖z‖ ^ k) γ := by
  by_contra h
  have hpos := Real.Gamma_pos_of_pos (show 0 < ((k : ℝ) + 2) / 2 by positivity)
  rw [← radial_moment hg, integral_undef h] at hpos
  exact lt_irrefl _ hpos

lemma gauss_probability (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : IsProbabilityMeasure γ := by
  constructor
  have h := radial_even hg 0
  simp only [Nat.mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Nat.factorial_zero, Nat.cast_one] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

lemma radial_first (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : (∫ z, ‖z‖ ∂γ) ≤ 9 / 10 := by
  have h := radial_moment hg 1
  rw [Nat.cast_one, show ((1 : ℝ) + 2) / 2 = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at h
  simp only [pow_one] at h
  rw [h]
  nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_d2]

lemma gauss_fourier (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (t : ℂ) :
    charFun γ t = Complex.exp (-(‖t‖ : ℂ) ^ 2 / 4) := by
  rw [charFun_apply, hg, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = (∫ z : ℂ, Complex.exp (-(1 : ℂ) * (‖z‖ : ℂ) ^ 2 +
            Complex.I * (⟪t, z⟫_ℝ : ℂ))) / (Real.pi : ℂ) := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.exp_add,
        real_inner_comm t z, mul_comm Complex.I, neg_one_mul]
      ring
    _ = _ := by
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := 1) (by norm_num)]
      rw [Complex.finrank_real_complex, Complex.I_sq]
      norm_num [show (2 : ℂ) / 2 = 1 by norm_num]

variable [IsProbabilityMeasure γ] {n : ℕ}

lemma multigauss_fourier (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (t : EuclideanSpace ℂ (Fin n)) :
    charFun ((Measure.pi fun _ : Fin n => γ).map (WithLp.toLp 2)) t =
    Complex.exp (-(‖t‖ : ℂ) ^ 2 / 4) := by
  rw [charFun_pi]
  simp_rw [gauss_fourier hg, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

lemma gauss_rotation (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (E : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℂ => (E (WithLp.toLp 2 z)).ofLp)
      (Measure.pi fun _ : Fin n => γ) (Measure.pi fun _ : Fin n => γ) := by
  let M := Measure.pi fun _ : Fin n => γ
  let u := fun z : Fin n → ℂ => (E (WithLp.toLp 2 z)).ofLp
  have hm : Measurable u := by unfold u; fun_prop
  refine ⟨hm, (charFun_eq_pi_iff (ν := M.map u) (μ := fun _ : Fin n => γ)).mp ?_⟩
  intro t
  have h : ∀ x, ⟪E x, t⟫_ℝ = ⟪x, E.symm t⟫_ℝ := by
    intro x
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      E.norm_map, E.symm.norm_map, ← E.symm.norm_map (E x - t), map_sub, E.symm_apply_apply]
  rw [← charFun_pi, multigauss_fourier hg, ← E.symm.norm_map t, ← multigauss_fourier hg]
  rw [Measure.map_map (by fun_prop) hm]
  change charFun (M.map (E ∘ (WithLp.toLp 2))) t = charFun (M.map (WithLp.toLp 2)) (E.symm t)
  rw [← Measure.map_map E.continuous.measurable (by fun_prop), charFun_apply,
    integral_map E.continuous.measurable.aemeasurable (by fun_prop), charFun_apply]
  simp_rw [h]

end Gaussian

section MomentTools

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma mp_integral {S : Type} [MeasurableSpace S] {ν : Measure S} {u : Ω → S}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : S → G}
    (hu : MeasurePreserving u μ ν) (hf : AEStronglyMeasurable f ν) :
    (∫ z, f (u z) ∂μ) = ∫ x, f x ∂ν := by
  rw [← hu.map_eq] at hf ⊢
  rw [integral_map hu.measurable.aemeasurable hf]

lemma mom_mul {f g : Ω → ℂ}
    (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) (hg : ∀ k : ℕ, MemLp g (k : ℝ≥0∞) μ) (k : ℕ) :
    MemLp (fun z => f z * g z) (k : ℝ≥0∞) μ := by
  let _ : ENNReal.HolderTriple (↑(2 * k) : ℝ≥0∞) (↑(2 * k) : ℝ≥0∞) (↑k) := by
    constructor
    push_cast
    rw [ENNReal.mul_inv (by left; norm_num) (by left; norm_num), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (hg (2 * k)).mul' (hf (2 * k))

lemma mom_sq {f : Ω → ℂ} (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) : MemLp f 2 μ := by
  simpa using hf 2

lemma mom_integrable {f : Ω → ℂ} (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) :
    Integrable f μ := by
  exact memLp_one_iff_integrable.mp (by simpa using hf 1)

lemma mom_pow {f : Ω → ℂ} (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) (k : ℕ) (hk : k ≠ 0) :
    Integrable (fun z => ‖f z‖ ^ k) μ :=
  (hf k).integrable_norm_pow hk

variable {γ : Measure ℂ} {n : ℕ}

lemma gauss_mom (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (k : ℕ) : MemLp (fun z : ℂ => z) (k : ℝ≥0∞) γ := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    fun_prop
  rw [← integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hk) (by simp)]
  simpa using radial_integrable hg k

variable [IsProbabilityMeasure γ]

lemma gauss_coordinate (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (i : Fin n) (k : ℕ) :
    MemLp (fun z : Fin n → ℂ => z i) (k : ℝ≥0∞) (Measure.pi fun _ => γ) :=
  (gauss_mom hg k).comp_measurePreserving (measurePreserving_eval (fun _ => γ) i)

lemma radial_variance (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) :
    MemLp (fun z => ‖z‖ ^ 2) 2 γ ∧ Var[fun z => ‖z‖ ^ 2; γ] = 1 := by
  have h2 : (∫ z, ‖z‖ ^ 2 ∂γ) = 1 := by simpa using radial_even hg 1
  have h4 : (∫ z, ‖z‖ ^ 4 ∂γ) = 2 := by
    exact (radial_even hg 2).trans (by norm_num [Nat.factorial])
  have hi : MemLp (fun z => ‖z‖ ^ 2) 2 γ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using radial_integrable hg (2*2)
  refine ⟨hi, ?_⟩
  rw [variance_eq_sub hi]
  simp only [Pi.pow_apply, ← pow_mul, show 2 * 2 = 4 from rfl, h2, h4]
  norm_num

/-- The squared length of the normalized coordinate vector has variance exactly 1/n. -/
lemma gauss_concentration (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hn : 0 < n) :
    let M := Measure.pi fun _ : Fin n => γ
    let X := fun z : Fin n → ℂ => (Real.sqrt n)⁻¹ • (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))
    Integrable (fun z => (‖X z‖ ^ 2 - 1) ^ 2) M ∧ (∫ z, (‖X z‖ ^ 2 - 1) ^ 2 ∂M) = 1 / (n : ℝ) := by
  intro M X
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let U (z : ℂ) := ‖z‖ ^ 2
  let V := ∑ i : Fin n, fun z : Fin n → ℂ => U (z i)
  have hu : (∫ z, U z ∂γ) = 1 := by simpa [U] using radial_even hg 1
  have hui : MemLp U 2 γ := (radial_variance hg).1
  have hvi : MemLp V 2 M := by
    unfold V
    exact memLp_finsetSum' _ (fun i _ => hui.comp_measurePreserving
      (measurePreserving_eval (fun _ => γ) i))
  have hmean : (∫ z, V z ∂M) = (n : ℝ) := by
    simp only [V, Finset.sum_apply]
    have hi (i : Fin n) : Integrable (fun z => U (z i)) M :=
      (measurePreserving_eval (fun _ => γ) i).integrable_comp_of_integrable
        (hui.integrable (by norm_num))
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have h (i : Fin n) : ∫ z, U (z i) ∂M = 1 :=
      (mp_integral (measurePreserving_eval (fun _ => γ) i) hui.1).trans hu
    simp [h]
  have hvar : Var[V; M] = (n : ℝ) := by
    rw [variance_sum_pi (X := fun _ : Fin n => U) (μ := fun _ => γ) (fun _ => hui)]
    simp only [U, (radial_variance hg).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hs : ∀ z, ‖X z‖ ^ 2 = (n : ℝ)⁻¹ * V z := by
    intro z
    rw [show X z = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      inv_pow, Real.sq_sqrt hn'.le, EuclideanSpace.norm_sq_eq]
    simp [V, U]
  have hu' : MemLp (fun z => ‖X z‖ ^ 2) 2 M := by
    simp_rw [hs]
    exact hvi.const_mul _
  refine ⟨(hu'.sub (memLp_const (1 : ℝ))).integrable_sq, ?_⟩
  have he := variance_const_mul (n : ℝ)⁻¹ V M
  rw [variance_eq_integral (hvi.const_mul (n : ℝ)⁻¹).aemeasurable, integral_const_mul, hmean,
    inv_mul_cancel₀ hn'.ne', hvar] at he
  simp_rw [hs]
  rw [he]
  field_simp

end MomentTools

section Chaos

variable {n : ℕ}

lemma linear_expand (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (z : Fin n → ℂ) :
    L z = ∑ i, L (Pi.single i 1) * z i := by
  have h : ∑ i, z i • (Pi.single i 1 : Fin n → ℂ) = z := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (show ∑ i, Pi.single i (z i • (1 : ℂ)) = z by simp [Finset.univ_sum_single])
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : Fin n → ℂ)) := congrArg L h.symm
    _ = _ := by simp [map_sum, mul_comm]

lemma linear_in_cubics (a : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    ⇑a ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)} :=
  Submodule.subset_span ⟨a, 0, 0, 0, by simp⟩

lemma product_in_cubics (a b c : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    (fun z => a z * b z * conj (c z)) ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)} :=
  Submodule.subset_span ⟨0, a, b, c, by simp⟩

lemma cubics_finite (n : ℕ) :
    FiniteDimensional ℂ ↥(Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) := by
  let L := fun (i : Fin n) (z : Fin n → ℂ) => z i
  let C := fun (i : Fin n × Fin n × Fin n) (z : Fin n → ℂ) =>
    z i.1 * z i.2.1 * conj (z i.2.2)
  let S := Submodule.span ℂ (Set.range L ∪ Set.range C)
  have hS : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite _ ((Set.finite_range L).union (Set.finite_range C))
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  refine Submodule.span_le.mpr ?_
  rintro p ⟨a,b,c,d,hp⟩
  let A := fun (a : (Fin n → ℂ) →ₗ[ℂ] ℂ) i => a (Pi.single i 1)
  have heq : p = (∑ i, A a i • L i) +
        ∑ k, ∑ j, ∑ i, (A b i * A c j * conj (A d k)) • C (i,j,k) := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp, L, C, A]
    rw [linear_expand a z, linear_expand b z, linear_expand c z, linear_expand d z]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  exact S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (.inl ⟨i,rfl⟩)))
    (S.sum_mem fun k _ => S.sum_mem fun j _ => S.sum_mem fun i _ =>
      S.smul_mem _ (Submodule.subset_span (.inr ⟨(i,j,k),rfl⟩)))

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma linear_mom (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (k : ℕ) :
    MemLp (⇑L) (k : ℝ≥0∞) (Measure.pi fun _ : Fin n => γ) := by
  have he : ⇑L = fun z => ∑ i, L (Pi.single i 1) * z i := funext (linear_expand L)
  rw [he]
  exact memLp_finsetSum _ fun i _ => (gauss_coordinate hg i k).const_mul _

lemma cubic_mom (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) {p : (Fin n → ℂ) → ℂ}
    (hp : p ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) (k : ℕ) :
    MemLp p (k : ℝ≥0∞) (Measure.pi fun _ : Fin n => γ) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,b,c,d,he⟩ := h
    rw [show p = _ from funext he]
    exact (linear_mom hg a k).add
      (mom_mul (mom_mul (linear_mom hg b) (linear_mom hg c))
        (fun k => (linear_mom hg d k).star) k)
  | zero => exact memLp_const (0 : ℂ)
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul c _ _ hu => exact hu.const_smul c

lemma cubic_meas {p : (Fin n → ℂ) → ℂ} (hp : p ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) : Measurable p := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,b,c,d,he⟩ := h
    rw [show p = _ from funext he]
    exact (a.continuous_of_finiteDimensional.measurable.add
      ((b.continuous_of_finiteDimensional.measurable.mul
        c.continuous_of_finiteDimensional.measurable).mul
          (Complex.continuous_conj.measurable.comp d.continuous_of_finiteDimensional.measurable)))
  | zero => exact measurable_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul c _ _ hu => exact measurable_const.smul hu

lemma lift_functions {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (V : Submodule ℂ (Ω → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    ∃ P : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ P ∧
      ∀ u, u ∈ P ↔ ∃ f ∈ V, u =ᵐ[μ] f := by
  let T : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hV f.val f.property).toLp f.val
      map_add' := fun f g => (hV f.val f.property).toLp_add (hV g.val g.property)
      map_smul' := fun c f => (hV f.val f.property).toLp_const_smul c }
  refine ⟨T.range, T.finiteDimensional_range, fun u => ?_⟩
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.val, f.property, (hV _ f.property).coeFn_toLp⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨⟨f,hf⟩, Lp.ext ((hV _ hf).coeFn_toLp.trans he.symm)⟩

lemma first_space (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (n : ℕ) :
    ∃ P : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin n => γ)), FiniteDimensional ℂ P ∧
      ∀ u, u ∈ P ↔ ∃ a : (Fin n → ℂ) →ₗ[ℂ] ℂ, u =ᵐ[(Measure.pi fun _ : Fin n => γ)] ⇑a := by
  let V := (LinearMap.ltoFun ℂ (Fin n → ℂ) ℂ ℂ).range
  have hV : ∀ f ∈ V, MemLp f 2 (Measure.pi fun _ : Fin n => γ) := by
    rintro f ⟨a,rfl⟩
    exact mom_sq (linear_mom hg a)
  obtain ⟨P,hP,he⟩ := lift_functions V hV
  refine ⟨P,hP,fun u => ?_⟩
  rw [he]
  constructor
  · rintro ⟨f,⟨a,rfl⟩,h⟩
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,⟨a,rfl⟩,h⟩

end Chaos

section Stein

variable {I : Type} [Fintype I]

lemma gaussian_product_density :
    (Measure.pi fun _ : I => gaussianReal 0 1) = (volume : Measure (I → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ : I => gaussianPDFReal 0 1)
      (fun i => (integrable_gaussianPDFReal _ _).restrict (s := s i)))
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral _ (by norm_num : (1 : NNReal) ≠ 0)]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

lemma density_derivative (u x : I → ℝ) :
    HasLineDerivAt ℝ (fun y => ∏ i, gaussianPDFReal 0 1 (y i))
      (-(dotProduct u x) * (∏ i, gaussianPDFReal 0 1 (x i))) x u := by
  classical
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have e (y : I → ℝ) : (∏ i, gaussianPDFReal 0 1 (y i)) =
      c ^ Fintype.card I * Real.exp (∑ i, -(y i)^2/2) := by
    simp [gaussianPDFReal, Finset.prod_mul_distrib, Real.exp_sum, c]
  have hd : HasDerivAt (fun t : ℝ => ∑ i, -((x + t • u) i)^2 / 2)
      (-dotProduct u x) 0 := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    convert! ((((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)).pow 2).neg.div_const 2
      using 1
    simp
    ring
  simp_rw [e]
  unfold HasLineDerivAt
  convert! hd.exp.const_mul (c ^ Fintype.card I) using 1
  simp only [zero_smul, add_zero]
  ring

lemma gaussian_stein (u : I → ℝ) {f f' : (I → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : I => gaussianReal 0 1))
    (hf' : Integrable f' (Measure.pi fun _ : I => gaussianReal 0 1))
    (hxf : Integrable (fun x => dotProduct u x * f x) (Measure.pi fun _ : I => gaussianReal 0 1))
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x u) :
    (∫ x, dotProduct u x * f x ∂(Measure.pi fun _ : I => gaussianReal 0 1)) =
    ∫ x, f' x ∂(Measure.pi fun _ : I => gaussianReal 0 1) := by
  classical
  let p := fun x : I → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)
  let p' := fun x => -(dotProduct u x) * p x
  have hn (x) : 0 ≤ p x := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  have hm : Measurable (fun x => ENNReal.ofReal (p x)) := by unfold p; fun_prop
  have hk : ∀ᵐ x ∂(volume : Measure (I → ℝ)), ENNReal.ofReal (p x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have prodInt {g : (I → ℝ) → ℝ} (h : Integrable g (Measure.pi fun _ : I => gaussianReal 0 1)) :
      Integrable (fun x => p x * g x) := by
    rw [gaussian_product_density,integrable_withDensity_iff_integrable_smul' hm hk] at h
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using h
  have eq (g : (I → ℝ) → ℝ) : (∫ x, g x ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = ∫ x, p x * g x := by
    rw [gaussian_product_density, integral_withDensity_eq_integral_toReal_smul hm hk]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  have he : (fun x => p' x * f x) = fun x => -(p x * (dotProduct u x * f x)) := by
    funext x
    dsimp [p']
    ring
  have hp : Integrable (fun x => p' x * f x) := by rw [he]; exact (prodInt hxf).neg
  have h : (∫ x, p x * f' x) = - ∫ x, p' x * f x :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := u) (f := p) (f' := p') (g := f) (g' := f')
      hp (prodInt hf') (prodInt hf) (fun x _ => density_derivative u x) (fun x _ => hd x)
  rw [he, integral_neg, neg_neg] at h
  rw [eq, eq]
  exact h.symm

lemma linear_direction (u v z : I → ℝ) :
    HasLineDerivAt ℝ (fun x => dotProduct u x) (dotProduct u v) z v := by
  classical
  unfold HasLineDerivAt
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dotProduct u v)).const_add (dotProduct u z)

lemma linear_moments_real (u : I → ℝ) (k : ℕ) :
    MemLp (fun z => dotProduct u z) (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  classical
  unfold dotProduct
  refine memLp_finsetSum _ (fun i _ => ?_)
  have h : MemLp (fun z : I → ℝ => z i) (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1) :=
    (IsGaussian.memLp_id (gaussianReal 0 1) _ (by simp)).comp_measurePreserving
      (measurePreserving_eval _ i)
  exact h.const_mul _

lemma r_mul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) (hg : ∀ k : ℕ, MemLp g (k : ℝ≥0∞) μ) (k : ℕ) :
    MemLp (fun z => f z * g z) (k : ℝ≥0∞) μ := by
  let _ : ENNReal.HolderTriple (↑(2 * k) : ℝ≥0∞) (↑(2 * k) : ℝ≥0∞) (↑k) := by
    constructor
    push_cast
    rw [ENNReal.mul_inv (by left; norm_num) (by left; norm_num), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (hg (2*k)).mul' (hf (2*k))

lemma r_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) μ) : Integrable f μ :=
  memLp_one_iff_integrable.mp (by simpa using hf 1)

end Stein

section Wick

variable {I : Type}

lemma hermite_exists (I : Type) [Fintype I] :
    ∃ H : ℕ → (I → ℝ) → (I → ℝ) → ℝ, (∀ u z, H 0 u z = 1) ∧
      ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
        k * dotProduct u u * H (k-1) u z := by
  let F := fun (k : ℕ) (u z : I → ℝ) => Nat.rec (motive := fun _ => ℝ × ℝ) (1,1)
    (fun n p => (dotProduct u z * p.1 - n * dotProduct u u * p.2,p.1)) k
  refine ⟨fun k u z => (F k u z).1, fun _ _ => rfl, ?_⟩
  intro k u z
  cases k <;> rfl

lemma direction_mul {f g : (I → ℝ) → ℝ} {x u : I → ℝ} {a b : ℝ}
    (hf : HasLineDerivAt ℝ f a x u) (hg : HasLineDerivAt ℝ g b x u) :
    HasLineDerivAt ℝ (fun z => f z * g z) (a*g x + f x*b) x u := by
  unfold HasLineDerivAt at *
  convert! hf.mul hg using 1
  simp only [zero_smul, add_zero]

variable [Fintype I]

lemma hermite_moments {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z) (n : ℕ) (u : I → ℝ) (k : ℕ) :
    MemLp (H n u) (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero =>
      rw [show H 0 u = fun _ => (1:ℝ) from funext (h₀ u)]
      exact memLp_const _
    | succ n =>
      rw [show H (n+1) u = _ from funext (hr n u)]
      exact (r_mul (linear_moments_real u) (ih n (by omega)) k).sub
        ((ih (n-1) (by omega) k).const_mul _)

lemma hermite_direction {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z) (n : ℕ) (u v x : I → ℝ) :
    HasLineDerivAt ℝ (H n u) (n * dotProduct u v * H (n-1) u x) x v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [show H 0 u = fun _ => (1:ℝ) from funext (h₀ u), Nat.cast_zero,
        zero_mul, HasLineDerivAt]
      exact hasDerivAt_const _ _
    | succ n =>
      have ha := direction_mul (linear_direction u v x) (ih n (by omega))
      have hb := ih (n-1) (by omega)
      rw [show H (n+1) u = _ from funext (hr n u)]
      unfold HasLineDerivAt at *
      convert! ha.sub (hb.const_mul ((n:ℝ) * dotProduct u u)) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
      cases n with
      | zero => simp
      | succ n =>
        rw [hr n u x]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring

lemma hermite_shift {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z) (n : ℕ) (u : I → ℝ) {f g : (I → ℝ) → ℝ}
    (hf : ∀ k : ℕ, MemLp f (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1))
    (hg : ∀ k : ℕ, MemLp g (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1))
    (hd : ∀ x, HasLineDerivAt ℝ f (g x) x u) :
    (∫ z, H (n+1) u z * f z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) =
    ∫ z, H n u z * g z ∂(Measure.pi fun _ : I => gaussianReal 0 1) := by
  let a := (n:ℝ) * dotProduct u u
  let R := fun z => a * H (n-1) u z * f z
  let F := fun z => H n u z * f z
  let G := fun z => R z + H n u z * g z
  have hi := hermite_moments h₀ hr
  have hR : Integrable R (Measure.pi fun _ : I => gaussianReal 0 1) :=
    r_int (r_mul (fun i => (hi (n-1) u i).const_mul a) hf)
  have hF := r_mul (hi n u) hf
  have hG := r_int (r_mul (hi n u) hg)
  have h := gaussian_stein u (f := F) (f' := G) (r_int hF) (hR.fun_add hG)
    (r_int (r_mul (linear_moments_real u) hF))
    (fun x => direction_mul (hermite_direction h₀ hr n u u x) (hd x))
  have he (z) : dotProduct u z * F z = R z + H (n+1) u z * f z := by
    rw [hr]
    unfold R F a
    ring
  simp_rw [he] at h
  unfold G at h
  rw [integral_add hR (r_int (r_mul (hi _ u) hf)), integral_add hR hG] at h
  exact add_left_cancel h

end Wick

section ProductWick

variable {I : Type} [Fintype I]

set_option maxHeartbeats 900000 in
lemma hermite_six {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (u v w r y z : I → ℝ) (a b c d e f : ℕ) :
    (∫ x, H (a+1) u x * (H b v x * (H c w x * (H d r x * (H e y x * (H f z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) =
      (b * dotProduct v u) * (∫ x, H a u x * (H (b-1) v x * (H c w x * (H d r x * (H e y x * (H f z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) +
      (c * dotProduct w u) * (∫ x, H a u x * (H b v x * (H (c-1) w x * (H d r x * (H e y x * (H f z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) +
      (d * dotProduct r u) * (∫ x, H a u x * (H b v x * (H c w x * (H (d-1) r x * (H e y x * (H f z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) +
      (e * dotProduct y u) * (∫ x, H a u x * (H b v x * (H c w x * (H d r x * (H (e-1) y x * (H f z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) +
      (f * dotProduct z u) * (∫ x, H a u x * (H b v x * (H c w x * (H d r x * (H e y x * (H (f-1) z x))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)) := by
  let F := fun x => H b v x * (H c w x * (H d r x * (H e y x * (H f z x))))
  let G := fun x => (b * dotProduct v u) * (H (b-1) v x * (H c w x * (H d r x * (H e y x * (H f z x))))) +
      (c * dotProduct w u) * (H b v x * (H (c-1) w x * (H d r x * (H e y x * (H f z x))))) +
      (d * dotProduct r u) * (H b v x * (H c w x * (H (d-1) r x * (H e y x * (H f z x))))) +
      (e * dotProduct y u) * (H b v x * (H c w x * (H d r x * (H (e-1) y x * (H f z x))))) +
      (f * dotProduct z u) * (H b v x * (H c w x * (H d r x * (H e y x * (H (f-1) z x)))))
  have hi := hermite_moments h₀ hr
  have hF : ∀ k : ℕ, MemLp F (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1) :=
    (r_mul (hi b v) (r_mul (hi c w) (r_mul (hi d r) (r_mul (hi e y) (hi f z)))))
  have h1 := (r_mul (hi (b-1) v) (r_mul (hi c w) (r_mul (hi d r) (r_mul (hi e y) (hi f z)))))
  have j1 := r_int (r_mul (hi a u) h1)
  have h2 := (r_mul (hi b v) (r_mul (hi (c-1) w) (r_mul (hi d r) (r_mul (hi e y) (hi f z)))))
  have j2 := r_int (r_mul (hi a u) h2)
  have h3 := (r_mul (hi b v) (r_mul (hi c w) (r_mul (hi (d-1) r) (r_mul (hi e y) (hi f z)))))
  have j3 := r_int (r_mul (hi a u) h3)
  have h4 := (r_mul (hi b v) (r_mul (hi c w) (r_mul (hi d r) (r_mul (hi (e-1) y) (hi f z)))))
  have j4 := r_int (r_mul (hi a u) h4)
  have h5 := (r_mul (hi b v) (r_mul (hi c w) (r_mul (hi d r) (r_mul (hi e y) (hi (f-1) z)))))
  have j5 := r_int (r_mul (hi a u) h5)
  have hG (k : ℕ) : MemLp G (k : ℝ≥0∞) (Measure.pi fun _ : I => gaussianReal 0 1) := by
    exact ((((((h1 k).const_mul (b * dotProduct v u)).add ((h2 k).const_mul (c * dotProduct w u))).add ((h3 k).const_mul (d * dotProduct r u))).add ((h4 k).const_mul (e * dotProduct y u))).add ((h5 k).const_mul (f * dotProduct z u)))
  have hd (x) : HasLineDerivAt ℝ F (G x) x u := by
    have hm := (direction_mul (hermite_direction h₀ hr b v u x) (direction_mul (hermite_direction h₀ hr c w u x) (direction_mul (hermite_direction h₀ hr d r u x) (direction_mul (hermite_direction h₀ hr e y u x) (hermite_direction h₀ hr f z u x)))))
    convert! hm using 1
    dsimp only [G]
    ring
  rw [hermite_shift h₀ hr a u hF hG hd]
  have he (x) : H a u x * G x =
      (b * dotProduct v u) * (H a u x * (H (b-1) v x * (H c w x * (H d r x * (H e y x * (H f z x)))))) +
      (c * dotProduct w u) * (H a u x * (H b v x * (H (c-1) w x * (H d r x * (H e y x * (H f z x)))))) +
      (d * dotProduct r u) * (H a u x * (H b v x * (H c w x * (H (d-1) r x * (H e y x * (H f z x)))))) +
      (e * dotProduct y u) * (H a u x * (H b v x * (H c w x * (H d r x * (H (e-1) y x * (H f z x)))))) +
      (f * dotProduct z u) * (H a u x * (H b v x * (H c w x * (H d r x * (H e y x * (H (f-1) z x)))))) := by
    dsimp only [G]
    ring
  simp_rw [he]
  have k1 := j1.const_mul (b * dotProduct v u)
  have k2 := j2.const_mul (c * dotProduct w u)
  have k3 := j3.const_mul (d * dotProduct r u)
  have k4 := j4.const_mul (e * dotProduct y u)
  have k5 := j5.const_mul (f * dotProduct z u)
  rw [integral_add (((k1.fun_add k2).fun_add k3).fun_add k4) k5,
    integral_add ((k1.fun_add k2).fun_add k3) k4,
    integral_add (k1.fun_add k2) k3,
    integral_add k1 k2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

end ProductWick

section WickForm

variable {I : Type} [Fintype I]

lemma linear_products_real (u v : I → ℝ) :
    (∫ z, dotProduct u z * dotProduct v z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = dotProduct v u := by
  have h := gaussian_stein u (f := fun z => dotProduct v z) (f' := fun _ => dotProduct v u)
    (r_int (linear_moments_real v)) (integrable_const _)
    (r_int (r_mul (linear_moments_real u) (linear_moments_real v)))
    (linear_direction v u)
  simpa using h

lemma hermite_three_orth {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (v u : I → ℝ) : (∫ z, H 3 v z * dotProduct u z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = 0 := by
  have h2 : (∫ z, H 2 v z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = 0 := by
    have e := hermite_shift h₀ hr 1 v (f := fun _ => 1) (g := fun _ => 0)
      (fun _ => memLp_const _) (fun _ => memLp_const _)
      (fun _ => hasDerivAt_const _ _)
    simpa using e
  rw [hermite_shift h₀ hr 2 v (f := fun z => dotProduct u z) (g := fun _ => dotProduct u v)
    (linear_moments_real u) (fun _ => memLp_const _) (linear_direction u v),
    integral_mul_const, h2, zero_mul]

lemma hermite_three_value {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z) (u z : I → ℝ) :
    H 3 u z = dotProduct u z ^ 3 - 3 * dotProduct u u * dotProduct u z := by
  rw [hr 2,hr 1, hr 0]
  norm_num [h₀]
  ring

lemma cubic_polarization (f : I → I → I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (V : J → I → ℝ), (∑ j, w j) = 1 ∧
      ∀ z : I → ℝ, (∑ i, ∑ j, ∑ k, f i j k * z i * z j * z k) =
        ∑ i, w i * dotProduct (V i) z ^ 3 := by
  classical
  let J := I × I × I × Fin 4
  let E := fun i => (Pi.single i 1 : I → ℝ)
  let w := fun p : J => f p.1 p.2.1 p.2.2.1 / 24
  let V := fun p : J => ![E p.1 + E p.2.1 + E p.2.2.1,
    E p.1 - E p.2.1 - E p.2.2.1,
    E p.2.1 - E p.1 - E p.2.2.1,
    E p.2.2.1 - E p.1 - E p.2.1] p.2.2.2
  refine ⟨Option J,inferInstance,(fun x => Option.elim x (1 - ∑ i, w i) w),
    fun x => Option.elim x 0 V,?_,?_⟩
  · simp [Fintype.sum_option]
  intro z
  have he (i) : dotProduct (E i) z = z i := by simp only [E, single_one_dotProduct]
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, zero_dotProduct, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, J, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp [Fin.sum_univ_succ,V,w,add_dotProduct,sub_dotProduct,he]
  ring

lemma wick_linear_vanish {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    {J : Type} [Fintype J] (w : J → ℝ) (V : J → I → ℝ) (a : I → ℝ)
    (X : (I → ℝ) → ℝ) (he : ∀ z, X z = dotProduct a z + ∑ i, w i * H 3 (V i) z)
    (ho : ∀ i, (∫ z, z i * X z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = 0) :
    ∀ z, X z = ∑ i, w i * H 3 (V i) z := by
  classical
  have ha (i) : a i = 0 := by
    let u := (Pi.single i 1 : I → ℝ)
    have he' (z) : z i * X z = dotProduct u z * dotProduct a z +
        ∑ j, w j * (H 3 (V j) z * dotProduct u z) := by
      have hu : dotProduct u z = z i := by simp only [u, single_one_dotProduct]
      rw [he, hu, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hi (j : J) (_ : j ∈ Finset.univ) :
        Integrable (fun z => w j * (H 3 (V j) z * dotProduct u z)) (Measure.pi fun _ : I => gaussianReal 0 1) :=
      (r_int (r_mul (hermite_moments h₀ hr 3 (V j)) (linear_moments_real u))).const_mul _
    have h := ho i
    simp_rw [he'] at h
    rw [integral_add (r_int (r_mul (linear_moments_real u) (linear_moments_real a)))
        (integrable_finsetSum _ hi),integral_finsetSum _ hi,linear_products_real] at h
    simp_rw [integral_const_mul, hermite_three_orth h₀ hr,mul_zero] at h
    simpa [u,dotProduct_single] using h
  intro z
  rw [he,show a = 0 from funext ha,zero_dotProduct,zero_add]

lemma rank_wick_form {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (a : I → ℝ) (f : I → I → I → ℝ) :
    let X := fun z : I → ℝ => (∑ i, a i * z i) +
      ∑ i, ∑ j, ∑ k, f i j k * z i * z j * z k
    (∀ i, (∫ z, z i * X z ∂(Measure.pi fun _ : I => gaussianReal 0 1)) = 0) →
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (V : J → I → ℝ),
      (∑ j, w j) = 1 ∧ ∀ z, X z = ∑ i, w i * H 3 (V i) z := by
  classical
  intro X ho
  obtain ⟨J,hJ,w,V,hw,hV⟩ := cubic_polarization f
  let u := fun j => 3 * w j * dotProduct (V j) (V j)
  let A := a + ∑ j, u j • V j
  refine ⟨J,hJ,w,V,hw,wick_linear_vanish h₀ hr w V A X ?_ ho⟩
  intro z
  dsimp [X, A]
  rw [hV,add_dotProduct,sum_dotProduct,add_assoc]
  change dotProduct a z + _ = _
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul,hermite_three_value h₀ hr]
  dsimp [u]
  ring

end WickForm

section Joint

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 1200000 in
lemma joint_hermites {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    ∃ T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ,
    (∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T a b c d e f P =
      ∑ x : J × J × J × J × J × J, (w x.1 * (w x.2.1 * (w x.2.2.1 * (w x.2.2.2.1 * (w x.2.2.2.2.1 * (w x.2.2.2.2.2)))))) *
        P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
        (∫ z, H a (V x.1) z * (H b (V x.2.1) z * (H c (V x.2.2.1) z * (H d (V x.2.2.2.1) z * (H e (V x.2.2.2.2.1) z * (H f (V x.2.2.2.2.2) z))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1))) ∧
    (∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T (a+1) b c d e f P =
      b * T a (b-1) c d e f (fun i j k l p q => P i j k l p q * K j i) +
      c * T a b (c-1) d e f (fun i j k l p q => P i j k l p q * K k i) +
      d * T a b c (d-1) e f (fun i j k l p q => P i j k l p q * K l i) +
      e * T a b c d (e-1) f (fun i j k l p q => P i j k l p q * K p i) +
      f * T a b c d e (f-1) (fun i j k l p q => P i j k l p q * K q i)) ∧
    (∀ (a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ) (P Q : J → J → J → J → J → J → ℝ)
      (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J)),
    (∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2)))))) →
    (∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) →
    T a b c d e f P = T a₁ b₁ c₁ d₁ e₁ f₁ Q) := by
  intro K
  let T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ := fun a b c d e f P =>
      ∑ x : J × J × J × J × J × J, (w x.1 * (w x.2.1 * (w x.2.2.1 * (w x.2.2.2.1 * (w x.2.2.2.2.1 * (w x.2.2.2.2.2)))))) *
        P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
        (∫ z, H a (V x.1) z * (H b (V x.2.1) z * (H c (V x.2.2.1) z * (H d (V x.2.2.2.1) z * (H e (V x.2.2.2.2.1) z * (H f (V x.2.2.2.2.2) z))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1))
  refine ⟨T, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro a b c d e f P
    simp only [T, K, hermite_six h₀ hr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    repeat' first
      | apply congrArg₂ (· + ·)
      | refine Finset.sum_congr rfl fun x _ => ?_
        ring
  · intro a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ P Q e₀ hU hP
    refine Fintype.sum_equiv e₀ _ _ fun x => ?_
    have hw := hU (fun _ => w) x
    rw [hw, hP x]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z =>
      hU (fun k i => H k (V i) z) x)

end Joint

/- The next three identities are generated finite calculations. Each Z represents
a multigraph with one vertex for each factor. The natural number at a vertex
counts the slots still to be paired. The monomial records the edges already
present. The equations r apply the Hermite recurrence to one remaining slot,
relabel the vertices, and collect terms with the same graph. -/
set_option maxHeartbeats 3000000 in
lemma count_wick_2 {J : Type} (K : J → J → ℝ) (hK : ∀ i j, K i j = K j i)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ)
    (step : ∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T (a+1) b c d e f P =
      b * T a (b-1) c d e f (fun i j k l p q => P i j k l p q * K j i) +
      c * T a b (c-1) d e f (fun i j k l p q => P i j k l p q * K k i) +
      d * T a b c (d-1) e f (fun i j k l p q => P i j k l p q * K l i) +
      e * T a b c d (e-1) f (fun i j k l p q => P i j k l p q * K p i) +
      f * T a b c d e (f-1) (fun i j k l p q => P i j k l p q * K q i))
    (perm : ∀ (a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ) (P Q : J → J → J → J → J → J → ℝ)
      (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J)),
    (∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2)))))) →
    (∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) →
    T a b c d e f P = T a₁ b₁ c₁ d₁ e₁ f₁ Q) :
    T 3 3 0 0 0 0 (fun _ _ _ _ _ _ => 1) =
      6 * T 0 0 0 0 0 0 (fun i j _ _ _ _ => K i j * K i j * K i j) := by
  have mv {a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ} {P Q : J → J → J → J → J → J → ℝ}
      (n : ℕ) (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J))
      (h : ∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2))))))
      (h' : ∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) :
      (n : ℝ) * T a b c d e f P = (n : ℝ) * T a₁ b₁ c₁ d₁ e₁ f₁ Q :=
    congrArg (fun r : ℝ => (n:ℝ) * r) (perm _ _ _ _ _ _ _ _ _ _ _ _ P Q e₀ h h')
  let τ0 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    (Equiv.refl _)
  let Z0 := T 3 3 0 0 0 0 (fun _ _ _ _ _ _ => 1)
  let Z1 := T 2 2 0 0 0 0 (fun i j _ _ _ _ => K i j)
  let Z2 := T 1 1 0 0 0 0 (fun i j _ _ _ _ => K i j * K i j)
  let Z3 := T 0 0 0 0 0 0 (fun i j _ _ _ _ => K i j * K i j * K i j)
  have r0 : Z0 = ↑(3 : ℕ) * Z1 := by
    unfold Z0
    rw [step 2 3 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (mv 3 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_one, mul_assoc, mul_comm, mul_left_comm]
  have r1 : Z1 = ↑(2 : ℕ) * Z2 := by
    unfold Z1
    rw [step 1 2 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r2 : Z2 = ↑(1 : ℕ) * Z3 := by
    unfold Z2
    rw [step 0 1 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (mv 1 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm]
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at r0 r1 r2
  change Z0 = 6 * Z3
  linear_combination
    r0 +
    3 * r1 +
    6 * r2


set_option maxHeartbeats 3000000 in
lemma count_wick_4 {J : Type} (K : J → J → ℝ) (hK : ∀ i j, K i j = K j i)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ)
    (step : ∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T (a+1) b c d e f P =
      b * T a (b-1) c d e f (fun i j k l p q => P i j k l p q * K j i) +
      c * T a b (c-1) d e f (fun i j k l p q => P i j k l p q * K k i) +
      d * T a b c (d-1) e f (fun i j k l p q => P i j k l p q * K l i) +
      e * T a b c d (e-1) f (fun i j k l p q => P i j k l p q * K p i) +
      f * T a b c d e (f-1) (fun i j k l p q => P i j k l p q * K q i))
    (perm : ∀ (a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ) (P Q : J → J → J → J → J → J → ℝ)
      (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J)),
    (∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2)))))) →
    (∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) →
    T a b c d e f P = T a₁ b₁ c₁ d₁ e₁ f₁ Q) :
    T 3 3 3 3 0 0 (fun _ _ _ _ _ _ => 1) =
      108 * T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i j * K i j * K k l * K k l * K k l) +
      1944 * T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i j * K i k * K j l * K k l * K k l) +
      1296 * T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i k * K i l * K j k * K j l * K k l) := by
  have mv {a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ} {P Q : J → J → J → J → J → J → ℝ}
      (n : ℕ) (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J))
      (h : ∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2))))))
      (h' : ∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) :
      (n : ℝ) * T a b c d e f P = (n : ℝ) * T a₁ b₁ c₁ d₁ e₁ f₁ Q :=
    congrArg (fun r : ℝ => (n:ℝ) * r) (perm _ _ _ _ _ _ _ _ _ _ _ _ P Q e₀ h h')
  let τ0 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    (Equiv.refl _)
  let τ2 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ3 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ4 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ5 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let Z0 := T 3 3 3 3 0 0 (fun _ _ _ _ _ _ => 1)
  let Z1 := T 2 2 3 3 0 0 (fun i j _ _ _ _ => K i j)
  let Z2 := T 1 1 3 3 0 0 (fun i j _ _ _ _ => K i j * K i j)
  let Z3 := T 1 2 2 3 0 0 (fun i j k _ _ _ => K i j * K i k)
  let Z4 := T 1 0 2 3 0 0 (fun i j k _ _ _ => K i j * K i j * K j k)
  let Z5 := T 2 0 2 2 0 0 (fun i j k l _ _ => K i j * K j k * K j l)
  let Z6 := T 3 0 0 3 0 0 (fun _ j k _ _ _ => K j k * K j k * K j k)
  let Z7 := T 1 0 0 3 0 0 (fun i j k _ _ _ => K i j * K i k * K j k * K j k)
  let Z8 := T 1 0 1 2 0 0 (fun i j k l _ _ => K i j * K i k * K j k * K j l)
  let Z9 := T 2 0 0 2 0 0 (fun i j k l _ _ => K i j * K j k * K j k * K k l)
  let Z10 := T 2 0 0 2 0 0 (fun i j k l _ _ => K i l * K j k * K j k * K j k)
  let Z11 := T 1 0 0 1 0 0 (fun i j k l _ _ => K i j * K i k * K j k * K j l * K k l)
  let Z12 := T 1 0 0 1 0 0 (fun i j k l _ _ => K i j * K i l * K j k * K j k * K k l)
  let Z13 := T 1 0 0 1 0 0 (fun i j k l _ _ => K i l * K i l * K j k * K j k * K j k)
  let Z14 := T 2 0 0 0 0 0 (fun i j k l _ _ => K i l * K j k * K j k * K j l * K k l)
  let Z15 := T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i j * K i j * K k l * K k l * K k l)
  let Z16 := T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i j * K i k * K j l * K k l * K k l)
  let Z17 := T 0 0 0 0 0 0 (fun i j k l _ _ => K i j * K i k * K i l * K j k * K j l * K k l)
  have r0 : Z0 = ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 := by
    unfold Z0
    rw [step 2 3 3 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 3 τ0 ?_ ?_)
      (mv 3 ⟨fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 τ2 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ2, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_one, mul_assoc, mul_comm, mul_left_comm]
  have r1 : Z1 = ↑(2 : ℕ) * Z2 + ↑(3 : ℕ) * Z3 + ↑(3 : ℕ) * Z3 := by
    unfold Z1
    rw [step 1 2 3 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 3 τ0 ?_ ?_))
      (mv 3 τ3 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ3, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r2 : Z2 = ↑(1 : ℕ) * Z6 + ↑(3 : ℕ) * Z4 + ↑(3 : ℕ) * Z4 := by
    unfold Z2
    rw [step 0 1 3 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ4 ?_ ?_)
      (mv 3 τ5 ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ4, τ5, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r3 : Z3 = ↑(2 : ℕ) * Z4 + ↑(2 : ℕ) * Z4 + ↑(3 : ℕ) * Z5 := by
    unfold Z3
    rw [step 0 2 2 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ5 ?_ ?_)
      (mv 2 τ4 ?_ ?_))
      (mv 3 τ5 ?_ ?_))
    all_goals
      intros
      simp only [τ4, τ5, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r4 : Z4 = ↑(2 : ℕ) * Z7 + ↑(3 : ℕ) * Z9 := by
    unfold Z4
    rw [step 0 0 2 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ4 ?_ ?_)
      (mv 3 ⟨fun x => (x.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ4, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r5 : Z5 = ↑(2 : ℕ) * Z8 + ↑(2 : ℕ) * Z8 := by
    unfold Z5
    rw [step 1 0 2 2 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 2 τ3 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ3, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r6 : Z6 = ↑(3 : ℕ) * Z10 := by
    unfold Z6
    rw [step 2 0 0 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r7 : Z7 = ↑(3 : ℕ) * Z14 := by
    unfold Z7
    rw [step 0 0 0 3 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 ⟨fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r8 : Z8 = ↑(1 : ℕ) * Z14 + ↑(2 : ℕ) * Z11 := by
    unfold Z8
    rw [step 0 0 1 2 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.1,x.1,x.2.2.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ4 ?_ ?_))
    all_goals
      intros
      simp only [τ4, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r9 : Z9 = ↑(2 : ℕ) * Z12 := by
    unfold Z9
    rw [step 1 0 0 2 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r10 : Z10 = ↑(2 : ℕ) * Z13 := by
    unfold Z10
    rw [step 1 0 0 2 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r11 : Z11 = ↑(1 : ℕ) * Z17 := by
    unfold Z11
    rw [step 0 0 0 1 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r12 : Z12 = ↑(1 : ℕ) * Z16 := by
    unfold Z12
    rw [step 0 0 0 1 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ2 ?_ ?_)
    all_goals
      intros
      simp only [τ2, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r13 : Z13 = ↑(1 : ℕ) * Z15 := by
    unfold Z13
    rw [step 0 0 0 1 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ2 ?_ ?_)
    all_goals
      intros
      simp only [τ2, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r14 : Z14 = 0 := by
    unfold Z14
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  change Z0 = 108 * Z15 + 1944 * Z16 + 1296 * Z17
  linear_combination
    r0 +
    9 * r1 +
    18 * r2 +
    54 * r3 +
    324 * r4 +
    162 * r5 +
    18 * r6 +
    648 * r7 +
    648 * r8 +
    972 * r9 +
    54 * r10 +
    1296 * r11 +
    1944 * r12 +
    108 * r13 +
    2592 * r14

set_option maxHeartbeats 25000000 in
lemma count_wick_6 {J : Type} (K : J → J → ℝ) (hK : ∀ i j, K i j = K j i)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ)
    (step : ∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T (a+1) b c d e f P =
      b * T a (b-1) c d e f (fun i j k l p q => P i j k l p q * K j i) +
      c * T a b (c-1) d e f (fun i j k l p q => P i j k l p q * K k i) +
      d * T a b c (d-1) e f (fun i j k l p q => P i j k l p q * K l i) +
      e * T a b c d (e-1) f (fun i j k l p q => P i j k l p q * K p i) +
      f * T a b c d e (f-1) (fun i j k l p q => P i j k l p q * K q i))
    (perm : ∀ (a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ) (P Q : J → J → J → J → J → J → ℝ)
      (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J)),
    (∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2)))))) →
    (∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) →
    T a b c d e f P = T a₁ b₁ c₁ d₁ e₁ f₁ Q) :
    T 3 3 3 3 3 3 (fun _ _ _ _ _ _ => 1) =
      3240 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k l * K p q * K p q * K p q) +
      174960 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k p * K l q * K p q * K p q) +
      116640 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k p * K k q * K l p * K l q * K p q) +
      1049760 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j k * K k l * K l p * K l q * K p q * K p q) +
      2099520 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k l * K k p * K l q * K p q * K p q) +
      699840 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k p * K l q * K l q * K p q) +
      4199040 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k q * K l p * K l q * K p q) +
      2799360 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i k * K i l * K j k * K j p * K k q * K l p * K l q * K p q) +
      466560 * T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i k * K i l * K j p * K j q * K k p * K k q * K l p * K l q) := by
  have mv {a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : ℕ} {P Q : J → J → J → J → J → J → ℝ}
      (n : ℕ) (e₀ : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J))
      (h : ∀ (U : ℕ → J → ℝ) x,
      U a x.1 * (U b x.2.1 * (U c x.2.2.1 * (U d x.2.2.2.1 * (U e x.2.2.2.2.1 * (U f x.2.2.2.2.2))))) =
      U a₁ (e₀ x).1 * (U b₁ (e₀ x).2.1 * (U c₁ (e₀ x).2.2.1 * (U d₁ (e₀ x).2.2.2.1 * (U e₁ (e₀ x).2.2.2.2.1 * (U f₁ (e₀ x).2.2.2.2.2))))))
      (h' : ∀ x, P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = Q (e₀ x).1 (e₀ x).2.1 (e₀ x).2.2.1 (e₀ x).2.2.2.1 (e₀ x).2.2.2.2.1 (e₀ x).2.2.2.2.2) :
      (n : ℝ) * T a b c d e f P = (n : ℝ) * T a₁ b₁ c₁ d₁ e₁ f₁ Q :=
    congrArg (fun r : ℝ => (n:ℝ) * r) (perm _ _ _ _ _ _ _ _ _ _ _ _ P Q e₀ h h')
  let τ0 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    (Equiv.refl _)
  let τ4 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.2.2.2.2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.1), fun _ => rfl, fun _ => rfl⟩
  let τ5 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ8 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ9 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ15 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ16 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ17 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.2,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
  let τ18 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1),fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
  let τ21 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ22 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ23 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.2,x.2.1,x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
  let τ25 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ29 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.1,x.2.1,x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.1,x.2.1,x.2.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ30 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ31 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.2,x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
  let τ32 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.2,x.2.2.2.2.1),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.1,x.2.2.2.2.2,x.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
  let τ33 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ34 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.1,x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ39 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.2),fun x => (x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  let τ46 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.2.2.2.2.2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1),fun x => (x.2.2.2.2.2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
  let τ54 : (J × J × J × J × J × J) ≃ (J × J × J × J × J × J) :=
    ⟨fun x => (x.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1,x.2.1,x.2.2.1),fun x => (x.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
  let Z0 := T 3 3 3 3 3 3 (fun _ _ _ _ _ _ => 1)
  let Z1 := T 2 2 3 3 3 3 (fun i j _ _ _ _ => K i j)
  let Z2 := T 1 1 3 3 3 3 (fun i j _ _ _ _ => K i j * K i j)
  let Z3 := T 1 2 2 3 3 3 (fun i j k _ _ _ => K i j * K i k)
  let Z4 := T 1 0 2 3 3 3 (fun i j k _ _ _ => K i j * K i j * K j k)
  let Z5 := T 2 0 2 2 3 3 (fun i j k l _ _ => K i j * K j k * K j l)
  let Z6 := T 3 0 0 3 3 3 (fun _ j k _ _ _ => K j k * K j k * K j k)
  let Z7 := T 1 0 0 3 3 3 (fun i j k _ _ _ => K i j * K i k * K j k * K j k)
  let Z8 := T 1 0 1 2 3 3 (fun i j k l _ _ => K i j * K i k * K j k * K j l)
  let Z9 := T 1 0 2 2 2 3 (fun i j k l p _ => K i j * K i p * K j k * K j l)
  let Z10 := T 2 0 0 2 3 3 (fun i j k l _ _ => K i j * K j k * K j k * K k l)
  let Z11 := T 2 0 0 2 3 3 (fun i j k l _ _ => K i l * K j k * K j k * K j k)
  let Z12 := T 1 0 0 2 2 3 (fun i j k l p _ => K i j * K i j * K j k * K k l * K k p)
  let Z13 := T 1 0 0 1 3 3 (fun i j k l _ _ => K i j * K i k * K j k * K j l * K k l)
  let Z14 := T 1 0 0 2 2 3 (fun i j k l p _ => K i j * K i k * K j k * K j l * K k p)
  let Z15 := T 1 0 0 1 3 3 (fun i j k l _ _ => K i j * K i l * K j k * K j k * K k l)
  let Z16 := T 1 0 0 2 2 3 (fun i j k l p _ => K i j * K i p * K j k * K j k * K k l)
  let Z17 := T 2 0 0 2 2 2 (fun i j k l p q => K i j * K j k * K j l * K k p * K k q)
  let Z18 := T 1 0 0 1 3 3 (fun i j k l _ _ => K i l * K i l * K j k * K j k * K j k)
  let Z19 := T 1 0 0 2 2 3 (fun i j k l p _ => K i l * K i p * K j k * K j k * K j k)
  let Z20 := T 2 0 0 0 3 3 (fun i j k l _ _ => K i l * K j k * K j k * K j l * K k l)
  let Z21 := T 1 0 0 0 2 3 (fun i j k l p _ => K i j * K i k * K j k * K j l * K k l * K l p)
  let Z22 := T 1 0 1 0 2 2 (fun i j k l p q => K i j * K i k * K j k * K j l * K l p * K l q)
  let Z23 := T 1 0 0 2 1 2 (fun i j k l p q => K i j * K i p * K j k * K j l * K k p * K k q)
  let Z24 := T 2 0 0 0 2 2 (fun i j k l p q => K i j * K j k * K j l * K k l * K k p * K l q)
  let Z25 := T 1 0 0 0 2 3 (fun i j k l p _ => K i k * K i l * K j k * K j k * K j l * K l p)
  let Z26 := T 2 0 0 0 2 2 (fun i j k l p q => K i k * K j k * K j k * K j l * K l p * K l q)
  let Z27 := T 1 0 0 0 2 3 (fun i j k l p _ => K i l * K i l * K j k * K j k * K j k * K l p)
  let Z28 := T 1 0 0 0 2 3 (fun i j k l p _ => K i l * K i l * K j k * K j k * K j l * K k p)
  let Z29 := T 1 0 0 0 2 3 (fun i j k l p _ => K i l * K i p * K j k * K j k * K j l * K k l)
  let Z30 := T 2 0 0 0 2 2 (fun i j k l p q => K i l * K j k * K j k * K j k * K l p * K l q)
  let Z31 := T 3 0 0 0 0 3 (fun _ j k l p _ => K j k * K j k * K j k * K l p * K l p * K l p)
  let Z32 := T 3 0 0 0 0 3 (fun _ j k l p _ => K j k * K j k * K j l * K k p * K l p * K l p)
  let Z33 := T 3 0 0 0 0 3 (fun _ j k l p _ => K j k * K j l * K j p * K k l * K k p * K l p)
  let Z34 := T 1 0 0 0 1 2 (fun i j k l p q => K i j * K i k * K j k * K j l * K k p * K l p * K l q)
  let Z35 := T 1 0 0 0 1 2 (fun i j k l p q => K i j * K i p * K j k * K j l * K k l * K k p * K l q)
  let Z36 := T 1 0 0 0 2 1 (fun i j k l p q => K i k * K i l * K j k * K j l * K j p * K k q * K l q)
  let Z37 := T 1 0 0 0 0 3 (fun i j k l p _ => K i k * K i p * K j k * K j k * K j l * K l p * K l p)
  let Z38 := T 1 0 0 0 1 2 (fun i j k l p q => K i k * K i p * K j k * K j k * K j l * K l p * K l q)
  let Z39 := T 2 0 0 0 0 2 (fun i j k l p q => K i k * K j k * K j k * K j l * K l p * K l p * K p q)
  let Z40 := T 1 0 0 0 0 3 (fun i j k l p _ => K i l * K i p * K j k * K j k * K j k * K l p * K l p)
  let Z41 := T 1 0 0 0 1 2 (fun i j k l p q => K i l * K i p * K j k * K j k * K j k * K l p * K l q)
  let Z42 := T 1 0 0 0 0 3 (fun i j k l p _ => K i l * K i p * K j k * K j k * K j l * K k p * K l p)
  let Z43 := T 1 0 0 0 0 3 (fun i j k l p _ => K i l * K i p * K j k * K j l * K j p * K k l * K k p)
  let Z44 := T 2 0 0 0 0 2 (fun i j k l p q => K i l * K j k * K j k * K j k * K l p * K l p * K p q)
  let Z45 := T 2 0 0 0 0 2 (fun i j k l p q => K i l * K j k * K j k * K j l * K k p * K l p * K p q)
  let Z46 := T 2 0 0 0 0 2 (fun i j k l p q => K i l * K j k * K j l * K j p * K k l * K k p * K p q)
  let Z47 := T 1 0 0 0 0 3 (fun i j k l p _ => K i p * K i p * K j k * K j k * K j l * K k l * K l p)
  let Z48 := T 2 0 0 0 0 2 (fun i j k l p q => K i p * K j k * K j k * K j l * K k l * K l p * K p q)
  let Z49 := T 2 0 0 0 0 2 (fun i j k l p q => K i q * K j k * K j k * K j k * K l p * K l p * K l p)
  let Z50 := T 2 0 0 0 0 2 (fun i j k l p q => K i q * K j k * K j k * K j l * K k p * K l p * K l p)
  let Z51 := T 2 0 0 0 0 2 (fun i j k l p q => K i q * K j k * K j l * K j p * K k l * K k p * K l p)
  let Z52 := T 1 1 0 0 0 0 (fun i j k l p q => K i j * K i j * K k l * K k p * K k q * K l p * K l q * K p q)
  let Z53 := T 1 0 0 0 0 1 (fun i j k l p q => K i j * K i p * K j k * K j l * K k p * K k q * K l p * K l q)
  let Z54 := T 1 0 0 0 0 1 (fun i j k l p q => K i k * K i p * K j k * K j l * K j p * K k l * K l q * K p q)
  let Z55 := T 1 0 0 0 0 1 (fun i j k l p q => K i k * K i q * K j k * K j k * K j l * K l p * K l p * K p q)
  let Z56 := T 1 0 0 0 0 1 (fun i j k l p q => K i l * K i p * K j k * K j k * K j k * K l p * K l q * K p q)
  let Z57 := T 1 0 0 0 0 1 (fun i j k l p q => K i l * K i p * K j k * K j k * K j l * K k p * K l q * K p q)
  let Z58 := T 1 0 0 0 0 1 (fun i j k l p q => K i l * K i q * K j k * K j k * K j k * K l p * K l p * K p q)
  let Z59 := T 1 0 0 0 0 1 (fun i j k l p q => K i l * K i q * K j k * K j k * K j l * K k p * K l p * K p q)
  let Z60 := T 1 0 0 0 0 1 (fun i j k l p q => K i l * K i q * K j k * K j l * K j p * K k l * K k p * K p q)
  let Z61 := T 1 0 0 0 0 1 (fun i j k l p q => K i p * K i q * K j k * K j k * K j l * K k l * K l p * K p q)
  let Z62 := T 2 0 0 0 0 0 (fun i j k l p q => K i p * K j k * K j k * K j l * K k p * K l q * K l q * K p q)
  let Z63 := T 1 0 0 0 0 1 (fun i j k l p q => K i q * K i q * K j k * K j k * K j k * K l p * K l p * K l p)
  let Z64 := T 1 0 0 0 0 1 (fun i j k l p q => K i q * K i q * K j k * K j k * K j l * K k p * K l p * K l p)
  let Z65 := T 2 0 0 0 0 0 (fun i j k l p q => K i q * K j k * K j k * K j k * K l p * K l p * K l q * K p q)
  let Z66 := T 2 0 0 0 0 0 (fun i j k l p q => K i q * K j k * K j k * K j l * K k l * K l p * K p q * K p q)
  let Z67 := T 2 0 0 0 0 0 (fun i j k l p q => K i q * K j k * K j k * K j l * K k p * K l p * K l q * K p q)
  let Z68 := T 2 0 0 0 0 0 (fun i j k l p q => K i q * K j k * K j l * K j p * K k l * K k p * K l q * K p q)
  let Z69 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k l * K p q * K p q * K p q)
  let Z70 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k p * K l q * K p q * K p q)
  let Z71 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i j * K k l * K k p * K k q * K l p * K l q * K p q)
  let Z72 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j k * K k l * K l p * K l q * K p q * K p q)
  let Z73 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k l * K k p * K l q * K p q * K p q)
  let Z74 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k p * K l q * K l q * K p q)
  let Z75 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k q * K l p * K l q * K p q)
  let Z76 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i k * K i l * K j k * K j p * K k q * K l p * K l q * K p q)
  let Z77 := T 0 0 0 0 0 0 (fun i j k l p q => K i j * K i k * K i l * K j p * K j q * K k p * K k q * K l p * K l q)
  have r0 : Z0 = ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 + ↑(3 : ℕ) * Z1 := by
    unfold Z0
    rw [step 2 3 3 3 3 3]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 3 τ0 ?_ ?_)
      (mv 3 ⟨fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.1,x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.1,x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 τ4 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ4, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_one, mul_comm, mul_left_comm]
  have r1 : Z1 = ↑(2 : ℕ) * Z2 + ↑(3 : ℕ) * Z3 + ↑(3 : ℕ) * Z3 + ↑(3 : ℕ) * Z3 + ↑(3 : ℕ) * Z3 := by
    unfold Z1
    rw [step 1 2 3 3 3 3]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 3 τ0 ?_ ?_))
      (mv 3 τ5 ?_ ?_))
      (mv 3 ⟨fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ5, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r2 : Z2 = ↑(1 : ℕ) * Z6 + ↑(3 : ℕ) * Z4 + ↑(3 : ℕ) * Z4 + ↑(3 : ℕ) * Z4 + ↑(3 : ℕ) * Z4 := by
    unfold Z2
    rw [step 0 1 3 3 3 3]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ8 ?_ ?_)
      (mv 3 τ9 ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ8, τ9, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r3 : Z3 = ↑(2 : ℕ) * Z4 + ↑(2 : ℕ) * Z4 + ↑(3 : ℕ) * Z5 + ↑(3 : ℕ) * Z5 + ↑(3 : ℕ) * Z5 := by
    unfold Z3
    rw [step 0 2 2 3 3 3]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ9 ?_ ?_)
      (mv 2 τ8 ?_ ?_))
      (mv 3 τ9 ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.1,x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ8, τ9, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r4 : Z4 = ↑(2 : ℕ) * Z7 + ↑(3 : ℕ) * Z10 + ↑(3 : ℕ) * Z10 + ↑(3 : ℕ) * Z10 := by
    unfold Z4
    rw [step 0 0 2 3 3 3]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ8 ?_ ?_)
      (mv 3 τ15 ?_ ?_))
      (mv 3 τ16 ?_ ?_))
      (mv 3 τ17 ?_ ?_))
    all_goals
      intros
      simp only [τ15, τ16, τ17, τ8, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r5 : Z5 = ↑(2 : ℕ) * Z8 + ↑(2 : ℕ) * Z8 + ↑(3 : ℕ) * Z9 + ↑(3 : ℕ) * Z9 := by
    unfold Z5
    rw [step 1 0 2 2 3 3]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 2 τ5 ?_ ?_))
      (mv 3 τ0 ?_ ?_))
      (mv 3 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, τ5, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r6 : Z6 = ↑(3 : ℕ) * Z11 + ↑(3 : ℕ) * Z11 + ↑(3 : ℕ) * Z11 := by
    unfold Z6
    rw [step 2 0 0 3 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 3 τ0 ?_ ?_)
      (mv 3 ⟨fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2),fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 3 ⟨fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ0, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r7 : Z7 = ↑(3 : ℕ) * Z20 + ↑(3 : ℕ) * Z20 + ↑(3 : ℕ) * Z20 := by
    unfold Z7
    rw [step 0 0 0 3 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 3 τ21 ?_ ?_)
      (mv 3 τ22 ?_ ?_))
      (mv 3 τ23 ?_ ?_))
    all_goals
      intros
      simp only [τ21, τ22, τ23, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r8 : Z8 = ↑(1 : ℕ) * Z20 + ↑(2 : ℕ) * Z13 + ↑(3 : ℕ) * Z14 + ↑(3 : ℕ) * Z14 := by
    unfold Z8
    rw [step 0 0 1 2 3 3]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.1,x.1,x.2.2.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ8 ?_ ?_))
      (mv 3 τ25 ?_ ?_))
      (mv 3 ⟨fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ25, τ8, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r9 : Z9 = ↑(2 : ℕ) * Z14 + ↑(2 : ℕ) * Z14 + ↑(2 : ℕ) * Z12 + ↑(3 : ℕ) * Z17 := by
    unfold Z9
    rw [step 0 0 2 2 2 3]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ25 ?_ ?_)
      (mv 2 ⟨fun x => (x.2.2.2.1,x.1,x.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 2 τ16 ?_ ?_))
      (mv 3 ⟨fun x => (x.2.2.2.2.1,x.1,x.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1),fun x => (x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ16, τ25, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r10 : Z10 = ↑(2 : ℕ) * Z15 + ↑(3 : ℕ) * Z16 + ↑(3 : ℕ) * Z16 := by
    unfold Z10
    rw [step 1 0 0 2 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 3 τ0 ?_ ?_))
      (mv 3 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r11 : Z11 = ↑(2 : ℕ) * Z18 + ↑(3 : ℕ) * Z19 + ↑(3 : ℕ) * Z19 := by
    unfold Z11
    rw [step 1 0 0 2 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 3 τ0 ?_ ?_))
      (mv 3 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r12 : Z12 = ↑(2 : ℕ) * Z25 + ↑(2 : ℕ) * Z25 + ↑(3 : ℕ) * Z26 := by
    unfold Z12
    rw [step 0 0 0 2 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ29 ?_ ?_)
      (mv 2 τ30 ?_ ?_))
      (mv 3 τ31 ?_ ?_))
    all_goals
      intros
      simp only [τ29, τ30, τ31, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r13 : Z13 = ↑(1 : ℕ) * Z33 + ↑(3 : ℕ) * Z21 + ↑(3 : ℕ) * Z21 := by
    unfold Z13
    rw [step 0 0 0 1 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ16 ?_ ?_)
      (mv 3 τ21 ?_ ?_))
      (mv 3 τ32 ?_ ?_))
    all_goals
      intros
      simp only [τ16, τ21, τ32, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r14 : Z14 = ↑(2 : ℕ) * Z21 + ↑(2 : ℕ) * Z21 + ↑(3 : ℕ) * Z24 := by
    unfold Z14
    rw [step 0 0 0 2 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ15 ?_ ?_)
      (mv 2 τ33 ?_ ?_))
      (mv 3 τ17 ?_ ?_))
    all_goals
      intros
      simp only [τ15, τ17, τ33, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r15 : Z15 = ↑(1 : ℕ) * Z32 + ↑(3 : ℕ) * Z25 + ↑(3 : ℕ) * Z25 := by
    unfold Z15
    rw [step 0 0 0 1 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ34 ?_ ?_)
      (mv 3 τ21 ?_ ?_))
      (mv 3 τ32 ?_ ?_))
    all_goals
      intros
      simp only [τ21, τ32, τ34, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r16 : Z16 = ↑(2 : ℕ) * Z25 + ↑(2 : ℕ) * Z28 + ↑(3 : ℕ) * Z26 := by
    unfold Z16
    rw [step 0 0 0 2 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ21 ?_ ?_)
      (mv 2 τ22 ?_ ?_))
      (mv 3 τ21 ?_ ?_))
    all_goals
      intros
      simp only [τ21, τ22, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r17 : Z17 = ↑(2 : ℕ) * Z22 + ↑(2 : ℕ) * Z23 + ↑(2 : ℕ) * Z23 := by
    unfold Z17
    rw [step 1 0 0 2 2 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ5 ?_ ?_)
      (mv 2 τ0 ?_ ?_))
      (mv 2 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, τ5, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r18 : Z18 = ↑(1 : ℕ) * Z31 + ↑(3 : ℕ) * Z27 + ↑(3 : ℕ) * Z27 := by
    unfold Z18
    rw [step 0 0 0 1 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ34 ?_ ?_)
      (mv 3 τ21 ?_ ?_))
      (mv 3 τ32 ?_ ?_))
    all_goals
      intros
      simp only [τ21, τ32, τ34, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r19 : Z19 = ↑(2 : ℕ) * Z27 + ↑(2 : ℕ) * Z27 + ↑(3 : ℕ) * Z30 := by
    unfold Z19
    rw [step 0 0 0 2 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ21 ?_ ?_)
      (mv 2 τ22 ?_ ?_))
      (mv 3 τ21 ?_ ?_))
    all_goals
      intros
      simp only [τ21, τ22, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r20 : Z20 = ↑(3 : ℕ) * Z29 + ↑(3 : ℕ) * Z29 := by
    unfold Z20
    rw [step 1 0 0 0 3 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 3 τ0 ?_ ?_)
      (mv 3 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r21 : Z21 = ↑(2 : ℕ) * Z43 + ↑(3 : ℕ) * Z46 := by
    unfold Z21
    rw [step 0 0 0 0 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ22 ?_ ?_)
      (mv 3 τ23 ?_ ?_))
    all_goals
      intros
      simp only [τ22, τ23, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r22 : Z22 = ↑(1 : ℕ) * Z48 + ↑(2 : ℕ) * Z34 + ↑(2 : ℕ) * Z34 := by
    unfold Z22
    rw [step 0 0 1 0 2 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 1 τ33 ?_ ?_)
      (mv 2 ⟨fun x => (x.2.2.1,x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.1,x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 2 ⟨fun x => (x.2.2.1,x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1),fun x => (x.2.2.1,x.2.1,x.1,x.2.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ33, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r23 : Z23 = ↑(2 : ℕ) * Z34 + ↑(1 : ℕ) * Z45 + ↑(2 : ℕ) * Z36 := by
    unfold Z23
    rw [step 0 0 0 2 1 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (mv 2 τ29 ?_ ?_)
      (mv 1 ⟨fun x => (x.2.2.2.1,x.1,x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1,x.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
      (mv 2 τ30 ?_ ?_))
    all_goals
      intros
      simp only [τ29, τ30, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r24 : Z24 = ↑(2 : ℕ) * Z35 + ↑(2 : ℕ) * Z35 := by
    unfold Z24
    rw [step 1 0 0 0 2 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 2 ⟨fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1),fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [τ0, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r25 : Z25 = ↑(2 : ℕ) * Z42 + ↑(3 : ℕ) * Z45 := by
    unfold Z25
    rw [step 0 0 0 0 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ39 ?_ ?_)
      (mv 3 τ39 ?_ ?_))
    all_goals
      intros
      simp only [τ39, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r26 : Z26 = ↑(2 : ℕ) * Z38 + ↑(2 : ℕ) * Z38 := by
    unfold Z26
    rw [step 1 0 0 0 2 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 2 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r27 : Z27 = ↑(2 : ℕ) * Z40 + ↑(3 : ℕ) * Z44 := by
    unfold Z27
    rw [step 0 0 0 0 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ22 ?_ ?_)
      (mv 3 τ23 ?_ ?_))
    all_goals
      intros
      simp only [τ22, τ23, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r28 : Z28 = ↑(2 : ℕ) * Z37 + ↑(3 : ℕ) * Z39 := by
    unfold Z28
    rw [step 0 0 0 0 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ39 ?_ ?_)
      (mv 3 τ39 ?_ ?_))
    all_goals
      intros
      simp only [τ39, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r29 : Z29 = ↑(2 : ℕ) * Z47 + ↑(3 : ℕ) * Z48 := by
    unfold Z29
    rw [step 0 0 0 0 2 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ39 ?_ ?_)
      (mv 3 τ39 ?_ ?_))
    all_goals
      intros
      simp only [τ39, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r30 : Z30 = ↑(2 : ℕ) * Z41 + ↑(2 : ℕ) * Z41 := by
    unfold Z30
    rw [step 1 0 0 0 2 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 τ0 ?_ ?_)
      (mv 2 τ18 ?_ ?_))
    all_goals
      intros
      simp only [τ0, τ18, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r31 : Z31 = ↑(3 : ℕ) * Z49 := by
    unfold Z31
    rw [step 2 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r32 : Z32 = ↑(3 : ℕ) * Z50 := by
    unfold Z32
    rw [step 2 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r33 : Z33 = ↑(3 : ℕ) * Z51 := by
    unfold Z33
    rw [step 2 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r34 : Z34 = ↑(1 : ℕ) * Z68 + ↑(2 : ℕ) * Z54 := by
    unfold Z34
    rw [step 0 0 0 0 1 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.1,x.2.1,x.2.2.2.2.1,x.2.2.2.1),fun x => (x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ31 ?_ ?_))
    all_goals
      intros
      simp only [τ31, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r35 : Z35 = ↑(1 : ℕ) * Z67 + ↑(2 : ℕ) * Z54 := by
    unfold Z35
    rw [step 0 0 0 0 1 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.1),fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ39 ?_ ?_))
    all_goals
      intros
      simp only [τ39, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r36 : Z36 = ↑(2 : ℕ) * Z53 + ↑(1 : ℕ) * Z68 := by
    unfold Z36
    rw [step 0 0 0 0 2 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 2 ⟨fun x => (x.2.2.2.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.2),fun x => (x.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 1 ⟨fun x => (x.2.2.2.2.1,x.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1,x.2.1),fun x => (x.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1,x.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_))
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r37 : Z37 = ↑(3 : ℕ) * Z62 := by
    unfold Z37
    rw [step 0 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 ⟨fun x => (x.2.2.2.2.2,x.2.1,x.2.2.1,x.2.2.2.1,x.1,x.2.2.2.2.1),fun x => (x.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r38 : Z38 = ↑(1 : ℕ) * Z62 + ↑(2 : ℕ) * Z57 := by
    unfold Z38
    rw [step 0 0 0 0 1 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.1),fun x => (x.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ39 ?_ ?_))
    all_goals
      intros
      simp only [τ39, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r39 : Z39 = ↑(2 : ℕ) * Z55 := by
    unfold Z39
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r40 : Z40 = ↑(3 : ℕ) * Z65 := by
    unfold Z40
    rw [step 0 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ46 ?_ ?_)
    all_goals
      intros
      simp only [τ46, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r41 : Z41 = ↑(1 : ℕ) * Z65 + ↑(2 : ℕ) * Z56 := by
    unfold Z41
    rw [step 0 0 0 0 1 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (congrArg₂ (· + ·) (mv 1 ⟨fun x => (x.2.2.2.2.2,x.2.1,x.2.2.1,x.1,x.2.2.2.2.1,x.2.2.2.1),fun x => (x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
      (mv 2 τ22 ?_ ?_))
    all_goals
      intros
      simp only [τ22, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r42 : Z42 = ↑(3 : ℕ) * Z67 := by
    unfold Z42
    rw [step 0 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ46 ?_ ?_)
    all_goals
      intros
      simp only [τ46, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r43 : Z43 = ↑(3 : ℕ) * Z68 := by
    unfold Z43
    rw [step 0 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ46 ?_ ?_)
    all_goals
      intros
      simp only [τ46, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r44 : Z44 = ↑(2 : ℕ) * Z58 := by
    unfold Z44
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r45 : Z45 = ↑(2 : ℕ) * Z59 := by
    unfold Z45
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r46 : Z46 = ↑(2 : ℕ) * Z60 := by
    unfold Z46
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r47 : Z47 = ↑(3 : ℕ) * Z66 := by
    unfold Z47
    rw [step 0 0 0 0 0 3]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 3 τ46 ?_ ?_)
    all_goals
      intros
      simp only [τ46, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r48 : Z48 = ↑(2 : ℕ) * Z61 := by
    unfold Z48
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r49 : Z49 = ↑(2 : ℕ) * Z63 := by
    unfold Z49
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r50 : Z50 = ↑(2 : ℕ) * Z64 := by
    unfold Z50
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r51 : Z51 = ↑(2 : ℕ) * Z52 := by
    unfold Z51
    rw [step 1 0 0 0 0 2]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 2 τ4 ?_ ?_)
    all_goals
      intros
      simp only [τ4, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_assoc, mul_comm, mul_left_comm]
  have r52 : Z52 = ↑(1 : ℕ) * Z71 := by
    unfold Z52
    rw [step 0 1 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (mv 1 τ0 ?_ ?_)
    all_goals
      intros
      simp only [τ0, Equiv.refl_apply, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r53 : Z53 = ↑(1 : ℕ) * Z77 := by
    unfold Z53
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1),fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r54 : Z54 = ↑(1 : ℕ) * Z76 := by
    unfold Z54
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.2.1,x.2.2.2.1),fun x => (x.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r55 : Z55 = ↑(1 : ℕ) * Z74 := by
    unfold Z55
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.2.1,x.2.1,x.2.2.2.1),fun x => (x.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r56 : Z56 = ↑(1 : ℕ) * Z71 := by
    unfold Z56
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r57 : Z57 = ↑(1 : ℕ) * Z75 := by
    unfold Z57
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2),fun x => (x.2.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r58 : Z58 = ↑(1 : ℕ) * Z70 := by
    unfold Z58
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1),fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r59 : Z59 = ↑(1 : ℕ) * Z73 := by
    unfold Z59
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ54 ?_ ?_)
    all_goals
      intros
      simp only [τ54, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r60 : Z60 = ↑(1 : ℕ) * Z75 := by
    unfold Z60
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ54 ?_ ?_)
    all_goals
      intros
      simp only [τ54, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r61 : Z61 = ↑(1 : ℕ) * Z72 := by
    unfold Z61
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 ⟨fun x => (x.1,x.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.1,x.2.1,x.2.2.1),fun x => (x.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.1,x.2.1), fun _ => rfl, fun _ => rfl⟩ ?_ ?_)
    all_goals
      intros
      simp only [Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r62 : Z62 = 0 := by
    unfold Z62
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have r63 : Z63 = ↑(1 : ℕ) * Z69 := by
    unfold Z63
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ4 ?_ ?_)
    all_goals
      intros
      simp only [τ4, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r64 : Z64 = ↑(1 : ℕ) * Z70 := by
    unfold Z64
    rw [step 0 0 0 0 0 1]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    refine (mv 1 τ4 ?_ ?_)
    all_goals
      intros
      simp only [τ4, Equiv.coe_fn_mk, Nat.reduceSub, hK, mul_comm, mul_left_comm]
  have r65 : Z65 = 0 := by
    unfold Z65
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have r66 : Z66 = 0 := by
    unfold Z66
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have r67 : Z67 = 0 := by
    unfold Z67
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have r68 : Z68 = 0 := by
    unfold Z68
    rw [step 1 0 0 0 0 0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 r41 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52 r53 r54 r55 r56 r57 r58 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68
  change Z0 = 3240 * Z69 + 174960 * Z70 + 116640 * Z71 + 1049760 * Z72 + 2099520 * Z73 + 699840 * Z74 + 4199040 * Z75 + 2799360 * Z76 + 466560 * Z77
  linear_combination
    r0 +
    15 * r1 +
    30 * r2 +
    180 * r3 +
    1080 * r4 +
    1620 * r5 +
    30 * r6 +
    2160 * r7 +
    6480 * r8 +
    9720 * r9 +
    9720 * r10 +
    270 * r11 +
    19440 * r12 +
    12960 * r13 +
    77760 * r14 +
    19440 * r15 +
    58320 * r16 +
    29160 * r17 +
    540 * r18 +
    1620 * r19 +
    25920 * r20 +
    388800 * r21 +
    58320 * r22 +
    116640 * r23 +
    233280 * r24 +
    311040 * r25 +
    233280 * r26 +
    9720 * r27 +
    116640 * r28 +
    155520 * r29 +
    4860 * r30 +
    540 * r31 +
    19440 * r32 +
    12960 * r33 +
    466560 * r34 +
    933120 * r35 +
    233280 * r36 +
    233280 * r37 +
    933120 * r38 +
    349920 * r39 +
    19440 * r40 +
    19440 * r41 +
    622080 * r42 +
    777600 * r43 +
    29160 * r44 +
    1049760 * r45 +
    1166400 * r46 +
    311040 * r47 +
    524880 * r48 +
    1620 * r49 +
    58320 * r50 +
    38880 * r51 +
    77760 * r52 +
    466560 * r53 +
    2799360 * r54 +
    699840 * r55 +
    38880 * r56 +
    1866240 * r57 +
    58320 * r58 +
    2099520 * r59 +
    2332800 * r60 +
    1049760 * r61 +
    1632960 * r62 +
    3240 * r63 +
    116640 * r64 +
    77760 * r65 +
    933120 * r66 +
    2799360 * r67 +
    3032640 * r68

section DiagramMoments

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 1200000 in
lemma joint_average {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (w : J → ℝ) (V : J → I → ℝ)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (J → J → J → J → J → J → ℝ) → ℝ) (ht : ∀ (a b c d e f : ℕ) (P : J → J → J → J → J → J → ℝ),
    T a b c d e f P =
      ∑ x : J × J × J × J × J × J, (w x.1 * (w x.2.1 * (w x.2.2.1 * (w x.2.2.2.1 * (w x.2.2.2.2.1 * (w x.2.2.2.2.2)))))) *
        P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
        (∫ z, H a (V x.1) z * (H b (V x.2.1) z * (H c (V x.2.2.1) z * (H d (V x.2.2.2.1) z * (H e (V x.2.2.2.2.1) z * (H f (V x.2.2.2.2.2) z))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1)))
    (a b c d e f : ℕ) :
    let Y := fun m z => ∑ i, w i * H m (V i) z
    T a b c d e f (fun _ _ _ _ _ _ => 1) =
    ∫ z, (Y a z * (Y b z * (Y c z * (Y d z * (Y e z * Y f z))))) ∂(Measure.pi fun _ : I => gaussianReal 0 1) := by
  intro Y
  have hi := hermite_moments h₀ hr
  have hc (x : J × J × J × J × J × J) (_ : x ∈ Finset.univ) :
      Integrable (fun z => (w x.1 * (w x.2.1 * (w x.2.2.1 * (w x.2.2.2.1 * (w x.2.2.2.2.1 * w x.2.2.2.2.2))))) *
        (H a (V x.1) z * (H b (V x.2.1) z * (H c (V x.2.2.1) z * (H d (V x.2.2.2.1) z * (H e (V x.2.2.2.2.1) z * H f (V x.2.2.2.2.2) z)))))) (Measure.pi fun _ : I => gaussianReal 0 1) :=
    (r_int (r_mul (hi a (V x.1)) (r_mul (hi b (V x.2.1)) (r_mul (hi c (V x.2.2.1)) (r_mul (hi d (V x.2.2.2.1)) (r_mul (hi e (V x.2.2.2.2.1)) (hi f (V x.2.2.2.2.2)))))))).const_mul _
  rw [ht]
  simp only [mul_one, ← integral_const_mul]
  rw [← integral_finsetSum _ hc]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Y, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

set_option maxHeartbeats 1200000 in
lemma wick_moments {H : ℕ → (I → ℝ) → (I → ℝ) → ℝ}
    (h₀ : ∀ u z, H 0 u z = 1)
    (hr : ∀ k u z, H (k+1) u z = dotProduct u z * H k u z -
      k * dotProduct u u * H (k-1) u z)
    (w : J → ℝ) (V : J → I → ℝ) (hw : (∑ j, w j) = 1) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let X := fun z => ∑ i, w i * H 3 (V i) z
    let m := fun r : ℕ => ∫ z, X z ^ r ∂(Measure.pi fun _ : I => gaussianReal 0 1)
    m 2 =
      6 * A (fun i j _ _ _ _ => K i j * K i j * K i j) ∧
    m 4 =
      108 * A (fun i j k l _ _ => K i j * K i j * K i j * K k l * K k l * K k l) +
      1944 * A (fun i j k l _ _ => K i j * K i j * K i k * K j l * K k l * K k l) +
      1296 * A (fun i j k l _ _ => K i j * K i k * K i l * K j k * K j l * K k l) ∧
    m 6 =
      3240 * A (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k l * K p q * K p q * K p q) +
      174960 * A (fun i j k l p q => K i j * K i j * K i j * K k l * K k l * K k p * K l q * K p q * K p q) +
      116640 * A (fun i j k l p q => K i j * K i j * K i j * K k l * K k p * K k q * K l p * K l q * K p q) +
      1049760 * A (fun i j k l p q => K i j * K i j * K i k * K j k * K k l * K l p * K l q * K p q * K p q) +
      2099520 * A (fun i j k l p q => K i j * K i j * K i k * K j l * K k l * K k p * K l q * K p q * K p q) +
      699840 * A (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k p * K l q * K l q * K p q) +
      4199040 * A (fun i j k l p q => K i j * K i j * K i k * K j l * K k p * K k q * K l p * K l q * K p q) +
      2799360 * A (fun i j k l p q => K i j * K i k * K i l * K j k * K j p * K k q * K l p * K l q * K p q) +
      466560 * A (fun i j k l p q => K i j * K i k * K i l * K j p * K j q * K k p * K k q * K l p * K l q) := by
  intro K A X m
  obtain ⟨T,ht,step,perm⟩ := joint_hermites h₀ hr w V
  have hK : ∀ i j, K i j = K j i := fun _ _ => dotProduct_comm _ _
  have ha (P : J → J → J → J → J → J → ℝ) : T 0 0 0 0 0 0 P = A P := by
    rw [ht]
    simp only [A,h₀,mul_one,integral_const,probReal_univ,one_smul,Fintype.sum_prod_type]
  have h := joint_average h₀ hr w V T ht
  refine ⟨?_,?_,?_⟩
  · have he := count_wick_2 K hK T step perm
    rw [h 3 3 0 0 0 0] at he
    simp only [ha, h₀, mul_one, hw] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change X z ^ 2 = (X z * X z)
    ring
  · have he := count_wick_4 K hK T step perm
    rw [h 3 3 3 3 0 0] at he
    simp only [ha, h₀, mul_one, hw] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change X z ^ 4 = (X z * (X z * (X z * X z)))
    ring
  · have he := count_wick_6 K hK T step perm
    rw [h 3 3 3 3 3 3] at he
    simp only [ha] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change X z ^ 6 = (X z * (X z * (X z * (X z * (X z * X z)))))
    ring

end DiagramMoments

/- Expand a product of rank-one sums by exchanging the vertex and edge
labels. The auxiliary slots of an order-two or order-four diagram disappear
because the total weight is one. -/
section Contractions

variable {I J : Type} [Fintype J]

set_option maxHeartbeats 1400000 in
lemma expand_forms_2 {X : Type} [Fintype X] (w : J → ℝ) (V : J → I → ℝ)
    (f0 f1 : X → I × I × I)
    (P : J → J → ℝ)
    (he : ∀ i j, (∑ z : X, ((V i (f0 z).1 * V i (f0 z).2.1 * V i (f0 z).2.2) * (V j (f1 z).1 * V j (f1 z).2.1 * V j (f1 z).2.2))) = P i j) :
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    (∑ z : X, (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * F (f1 z).1 (f1 z).2.1 (f1 z).2.2)) =
      ∑ i, ∑ j, (w i * w j) * P i j := by
  intro F
  have h (z : X) :
      (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * F (f1 z).1 (f1 z).2.1 (f1 z).2.2) =
      ∑ y : J × J, (w y.1 * w y.2) * ((V y.1 (f0 z).1 * V y.1 (f0 z).2.1 * V y.1 (f0 z).2.2) * (V y.2 (f1 z).1 * V y.2 (f1 z).2.1 * V y.2 (f1 z).2.2)) := by
    simp only [F, Fintype.sum_prod_type, Finset.sum_mul_sum]
    iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
    ac_rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,he,Fintype.sum_prod_type]

lemma separate_edges_2 [Fintype I] (u0 u1 u2 : I → ℝ) :
    (∑ x : I × I × I, (u0 x.1 * (u1 x.2.1 * u2 x.2.2))) =
      ((∑ x, u0 x) * ((∑ x, u1 x) * (∑ x, u2 x))) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

lemma unused_slots_2 (w : J → ℝ) (hw : (∑ j, w j) = 1)
    (P : J → J → ℝ) :
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    A (fun i j _ _ _ _ => P i j) =
    ∑ i, ∑ j, (w i * w j) * P i j := by
  intro A
  simp only [A, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]

set_option maxHeartbeats 1400000 in
lemma expand_forms_4 {X : Type} [Fintype X] (w : J → ℝ) (V : J → I → ℝ)
    (f0 f1 f2 f3 : X → I × I × I)
    (P : J → J → J → J → ℝ)
    (he : ∀ i j k l, (∑ z : X, ((V i (f0 z).1 * V i (f0 z).2.1 * V i (f0 z).2.2) * ((V j (f1 z).1 * V j (f1 z).2.1 * V j (f1 z).2.2) * ((V k (f2 z).1 * V k (f2 z).2.1 * V k (f2 z).2.2) * (V l (f3 z).1 * V l (f3 z).2.1 * V l (f3 z).2.2))))) = P i j k l) :
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    (∑ z : X, (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * (F (f1 z).1 (f1 z).2.1 (f1 z).2.2 * (F (f2 z).1 (f2 z).2.1 (f2 z).2.2 * F (f3 z).1 (f3 z).2.1 (f3 z).2.2)))) =
      ∑ i, ∑ j, ∑ k, ∑ l, (w i * (w j * (w k * w l))) * P i j k l := by
  intro F
  have h (z : X) :
      (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * (F (f1 z).1 (f1 z).2.1 (f1 z).2.2 * (F (f2 z).1 (f2 z).2.1 (f2 z).2.2 * F (f3 z).1 (f3 z).2.1 (f3 z).2.2))) =
      ∑ y : J × J × J × J, (w y.1 * (w y.2.1 * (w y.2.2.1 * w y.2.2.2))) * ((V y.1 (f0 z).1 * V y.1 (f0 z).2.1 * V y.1 (f0 z).2.2) * ((V y.2.1 (f1 z).1 * V y.2.1 (f1 z).2.1 * V y.2.1 (f1 z).2.2) * ((V y.2.2.1 (f2 z).1 * V y.2.2.1 (f2 z).2.1 * V y.2.2.1 (f2 z).2.2) * (V y.2.2.2 (f3 z).1 * V y.2.2.2 (f3 z).2.1 * V y.2.2.2 (f3 z).2.2)))) := by
    simp only [F, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    ac_rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,he,Fintype.sum_prod_type]

lemma separate_edges_4 [Fintype I] (u0 u1 u2 u3 u4 u5 : I → ℝ) :
    (∑ x : I × I × I × I × I × I, (u0 x.1 * (u1 x.2.1 * (u2 x.2.2.1 * (u3 x.2.2.2.1 * (u4 x.2.2.2.2.1 * u5 x.2.2.2.2.2)))))) =
      ((∑ x, u0 x) * ((∑ x, u1 x) * ((∑ x, u2 x) * ((∑ x, u3 x) * ((∑ x, u4 x) * (∑ x, u5 x)))))) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

lemma unused_slots_4 (w : J → ℝ) (hw : (∑ j, w j) = 1)
    (P : J → J → J → J → ℝ) :
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    A (fun i j k l _ _ => P i j k l) =
    ∑ i, ∑ j, ∑ k, ∑ l, (w i * (w j * (w k * w l))) * P i j k l := by
  intro A
  simp only [A, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]

set_option maxHeartbeats 1400000 in
lemma expand_forms_6 {X : Type} [Fintype X] (w : J → ℝ) (V : J → I → ℝ)
    (f0 f1 f2 f3 f4 f5 : X → I × I × I)
    (P : J → J → J → J → J → J → ℝ)
    (he : ∀ i j k l p q, (∑ z : X, ((V i (f0 z).1 * V i (f0 z).2.1 * V i (f0 z).2.2) * ((V j (f1 z).1 * V j (f1 z).2.1 * V j (f1 z).2.2) * ((V k (f2 z).1 * V k (f2 z).2.1 * V k (f2 z).2.2) * ((V l (f3 z).1 * V l (f3 z).2.1 * V l (f3 z).2.2) * ((V p (f4 z).1 * V p (f4 z).2.1 * V p (f4 z).2.2) * (V q (f5 z).1 * V q (f5 z).2.1 * V q (f5 z).2.2))))))) = P i j k l p q) :
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    (∑ z : X, (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * (F (f1 z).1 (f1 z).2.1 (f1 z).2.2 * (F (f2 z).1 (f2 z).2.1 (f2 z).2.2 * (F (f3 z).1 (f3 z).2.1 (f3 z).2.2 * (F (f4 z).1 (f4 z).2.1 (f4 z).2.2 * F (f5 z).1 (f5 z).2.1 (f5 z).2.2)))))) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q := by
  intro F
  have h (z : X) :
      (F (f0 z).1 (f0 z).2.1 (f0 z).2.2 * (F (f1 z).1 (f1 z).2.1 (f1 z).2.2 * (F (f2 z).1 (f2 z).2.1 (f2 z).2.2 * (F (f3 z).1 (f3 z).2.1 (f3 z).2.2 * (F (f4 z).1 (f4 z).2.1 (f4 z).2.2 * F (f5 z).1 (f5 z).2.1 (f5 z).2.2))))) =
      ∑ y : J × J × J × J × J × J, (w y.1 * (w y.2.1 * (w y.2.2.1 * (w y.2.2.2.1 * (w y.2.2.2.2.1 * w y.2.2.2.2.2))))) * ((V y.1 (f0 z).1 * V y.1 (f0 z).2.1 * V y.1 (f0 z).2.2) * ((V y.2.1 (f1 z).1 * V y.2.1 (f1 z).2.1 * V y.2.1 (f1 z).2.2) * ((V y.2.2.1 (f2 z).1 * V y.2.2.1 (f2 z).2.1 * V y.2.2.1 (f2 z).2.2) * ((V y.2.2.2.1 (f3 z).1 * V y.2.2.2.1 (f3 z).2.1 * V y.2.2.2.1 (f3 z).2.2) * ((V y.2.2.2.2.1 (f4 z).1 * V y.2.2.2.2.1 (f4 z).2.1 * V y.2.2.2.2.1 (f4 z).2.2) * (V y.2.2.2.2.2 (f5 z).1 * V y.2.2.2.2.2 (f5 z).2.1 * V y.2.2.2.2.2 (f5 z).2.2)))))) := by
    simp only [F, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
    ac_rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,he,Fintype.sum_prod_type]

lemma separate_edges_6 [Fintype I] (u0 u1 u2 u3 u4 u5 u6 u7 u8 : I → ℝ) :
    (∑ x : I × I × I × I × I × I × I × I × I, (u0 x.1 * (u1 x.2.1 * (u2 x.2.2.1 * (u3 x.2.2.2.1 * (u4 x.2.2.2.2.1 * (u5 x.2.2.2.2.2.1 * (u6 x.2.2.2.2.2.2.1 * (u7 x.2.2.2.2.2.2.2.1 * u8 x.2.2.2.2.2.2.2.2))))))))) =
      ((∑ x, u0 x) * ((∑ x, u1 x) * ((∑ x, u2 x) * ((∑ x, u3 x) * ((∑ x, u4 x) * ((∑ x, u5 x) * ((∑ x, u6 x) * ((∑ x, u7 x) * (∑ x, u8 x))))))))) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

set_option maxHeartbeats 1500000 in
lemma separate_components (w : J → ℝ) (hw : (∑ j, w j) = 1) (P : J → J → ℝ) (R : J → J → J → J → ℝ) :
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    A (fun i j k l p q => P i j * R k l p q) =
      A (fun i j _ _ _ _ => P i j) * A (fun i j k l _ _ => R i j k l) := by
  intro A
  have h2 : A (fun i j _ _ _ _ => P i j) = ∑ i, ∑ j, (w i * w j) * P i j := unused_slots_2 w hw P
  have h4 : A (fun i j k l _ _ => R i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, (w i * (w j * (w k * w l))) * R i j k l := unused_slots_4 w hw R
  rw [h2,h4]
  simp only [A,Finset.sum_mul]
  simp only [Finset.mul_sum]
  iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

end Contractions

section Contractions

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 1700000 in
lemma contract_2_0 (w : J → ℝ) (V : J → I → ℝ) (hw : (∑ j, w j) = 1) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j _ _ _ _ => K i j^3) =
      ∑ x : I × I × I, (F x.1 x.2.1 x.2.2 * F x.1 x.2.1 x.2.2) := by
  intro K A F
  symm
  refine Eq.trans ?_ (unused_slots_2 w hw (fun i j => K i j^3)).symm
  refine expand_forms_2 w V
    (fun x : I × I × I => (x.1,x.2.1,x.2.2))
    (fun x : I × I × I => (x.1,x.2.1,x.2.2))
    (fun i j => K i j^3) ?_
  intro i j
  refine Eq.trans ?_ ((separate_edges_2
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,pow_succ _ 2,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_4_0 (w : J → ℝ) (V : J → I → ℝ) (hw : (∑ j, w j) = 1) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l _ _ => K i j^2*K i k*K j l*K k l^2) =
      ∑ x : I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.1 x.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 * F x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))) := by
  intro K A F
  symm
  refine Eq.trans ?_ (unused_slots_4 w hw (fun i j k l => K i j^2*K i k*K j l*K k l^2)).symm
  refine expand_forms_4 w V
    (fun x : I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I => (x.1,x.2.1,x.2.2.2.1))
    (fun x : I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2))
    (fun x : I × I × I × I × I × I => (x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2))
    (fun i j k l => K i j^2*K i k*K j l*K k l^2) ?_
  intro i j k l
  refine Eq.trans ?_ ((separate_edges_4
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V j x * V l x)
    (fun x => V k x * V l x)
    (fun x => V k x * V l x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_4_1 (w : J → ℝ) (V : J → I → ℝ) (hw : (∑ j, w j) = 1) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l _ _ => K i j*K i k*K i l*K j k*K j l*K k l) =
      ∑ x : I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.2.2.1 x.2.2.2.2.1 * (F x.2.1 x.2.2.2.1 x.2.2.2.2.2 * F x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))) := by
  intro K A F
  symm
  refine Eq.trans ?_ (unused_slots_4 w hw (fun i j k l => K i j*K i k*K i l*K j k*K j l*K k l)).symm
  refine expand_forms_4 w V
    (fun x : I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I => (x.1,x.2.2.2.1,x.2.2.2.2.1))
    (fun x : I × I × I × I × I × I => (x.2.1,x.2.2.2.1,x.2.2.2.2.2))
    (fun x : I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2))
    (fun i j k l => K i j*K i k*K i l*K j k*K j l*K k l) ?_
  intro i j k l
  refine Eq.trans ?_ ((separate_edges_4
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V i x * V l x)
    (fun x => V j x * V k x)
    (fun x => V j x * V l x)
    (fun x => V k x * V l x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_0 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j^2*K i k*K j k*K k l*K l p*K l q*K p q^2) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.1 x.2.2.2.1 * (F x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 * (F x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (F x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * F x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.1,x.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j^2*K i k*K j k*K k l*K l p*K l q*K p q^2) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V j x * V k x)
    (fun x => V k x * V l x)
    (fun x => V l x * V p x)
    (fun x => V l x * V q x)
    (fun x => V p x * V q x)
    (fun x => V p x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_1 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j^2*K i k*K j l*K k l*K k p*K l q*K p q^2) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.1 x.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (F x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 * (F x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * F x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j^2*K i k*K j l*K k l*K k p*K l q*K p q^2) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V j x * V l x)
    (fun x => V k x * V l x)
    (fun x => V k x * V p x)
    (fun x => V l x * V q x)
    (fun x => V p x * V q x)
    (fun x => V p x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_2 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j^2*K i k*K j l*K k p^2*K l q^2*K p q) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.1 x.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (F x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (F x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * F x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j^2*K i k*K j l*K k p^2*K l q^2*K p q) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V j x * V l x)
    (fun x => V k x * V p x)
    (fun x => V k x * V p x)
    (fun x => V l x * V q x)
    (fun x => V l x * V q x)
    (fun x => V p x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_3 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j^2*K i k*K j l*K k p*K k q*K l p*K l q*K p q) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.1 x.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (F x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (F x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * F x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j^2*K i k*K j l*K k p*K k q*K l p*K l q*K p q) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V j x * V l x)
    (fun x => V k x * V p x)
    (fun x => V k x * V q x)
    (fun x => V l x * V p x)
    (fun x => V l x * V q x)
    (fun x => V p x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,sq,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_4 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j*K i k*K i l*K j k*K j p*K k q*K l p*K l q*K p q) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.2.2.1 x.2.2.2.2.1 * (F x.2.1 x.2.2.2.1 x.2.2.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (F x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * F x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.2.2.1,x.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.1,x.2.2.2.1,x.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j*K i k*K i l*K j k*K j p*K k q*K l p*K l q*K p q) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V i x * V l x)
    (fun x => V j x * V k x)
    (fun x => V j x * V p x)
    (fun x => V k x * V q x)
    (fun x => V l x * V p x)
    (fun x => V l x * V q x)
    (fun x => V p x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,mul_assoc]

set_option maxHeartbeats 1700000 in
lemma contract_6_5 (w : J → ℝ) (V : J → I → ℝ) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F := fun i j k => ∑ a, w a * V a i * V a j * V a k
    A (fun i j k l p q => K i j*K i k*K i l*K j p*K j q*K k p*K k q*K l p*K l q) =
      ∑ x : I × I × I × I × I × I × I × I × I, (F x.1 x.2.1 x.2.2.1 * (F x.1 x.2.2.2.1 x.2.2.2.2.1 * (F x.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (F x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * (F x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * F x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) := by
  intro K A F
  symm
  refine expand_forms_6 w V
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.1,x.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.1,x.2.2.2.1,x.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1))
    (fun x : I × I × I × I × I × I × I × I × I => (x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2))
    (fun i j k l p q => K i j*K i k*K i l*K j p*K j q*K k p*K k q*K l p*K l q) ?_
  intro i j k l p q
  refine Eq.trans ?_ ((separate_edges_6
    (fun x => V i x * V j x)
    (fun x => V i x * V k x)
    (fun x => V i x * V l x)
    (fun x => V j x * V p x)
    (fun x => V j x * V q x)
    (fun x => V k x * V p x)
    (fun x => V k x * V q x)
    (fun x => V l x * V p x)
    (fun x => V l x * V q x)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ac_rfl
  · simp only [K,dotProduct,mul_assoc]

end Contractions

/- In the next evaluations the equivalences permute the edge labels.
The two symmetry rules for f put the three indices at each vertex in order.
Each resulting monomial is one of the connected graph contractions above. -/
section Evaluation

variable {I : Type} [Fintype I]

set_option maxHeartbeats 1800000 in
lemma tensor_variance (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let C0 := ∑ x : I × I × I, (f x.1 x.2.1 x.2.2 * f x.1 x.2.1 x.2.2)
    G.trace = C0 := by
  intro F G C0
  have r0 : (∑ a, ∑ b, ∑ c, f b c a * f b c a) = C0 := by
    let e : (I × I × I) ≃ (I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2),
      fun x => (x.1,x.2.1,x.2.2), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23]
  simp (config := {maxSteps := 200000}) only [F, G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [r0]

set_option maxHeartbeats 1800000 in
lemma tensor_gram_four (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let C0 := ∑ x : I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 * f x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)))
    (∑ i, ∑ j, G i j ^ 2) = C0 := by
  intro F G C0
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f e g a * f e g b * (f c d a * f c d b)) = C0 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.1,x.2.2.2.2.2,x.1,x.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, G, Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  simp only [r0]

set_option maxHeartbeats 1800000 in
lemma tensor_sym_four (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let T := F * F.transpose
    let S : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q =>
      (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
    let C0 := ∑ x : I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 * f x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)))
    let C1 := ∑ x : I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.1 x.2.2.2.2.2 * f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)))
    (∑ p, ∑ q, S p q ^ 2) = (3 * C0 + 6 * C1) / 9 := by
  intro F T S C0 C1
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b g * f c d g * (f a b e * f c d e)) = C0 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a c g * f b d g * (f a b e * f c d e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a d g * f b c g * (f a b e * f c d e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r3 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b g * f c d g * (f a c e * f b d e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r4 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a c g * f b d g * (f a c e * f b d e)) = C0 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1,x.2.1,x.2.2.2.1),
      fun x => (x.1,x.2.2.2.2.1,x.2.1,x.2.2.2.2.2,x.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r5 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a d g * f b c g * (f a c e * f b d e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r6 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b g * f c d g * (f a d e * f b c e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r7 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a c g * f b d g * (f a d e * f b c e)) = C1 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2,x.1,x.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2,x.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r8 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a d g * f b c g * (f a d e * f b c e)) = C0 := by
    let e : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.2.2.1,x.2.2.2.2.2,x.2.2.2.2.1,x.2.1,x.2.2.1),
      fun x => (x.1,x.2.2.2.2.1,x.2.2.2.2.2,x.2.1,x.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, T, S, Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.of_apply, Fintype.sum_prod_type, div_mul_eq_mul_div, ← mul_div_assoc, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8]
  ring

end Evaluation

section Evaluation

variable {I : Type} [Fintype I]

set_option maxHeartbeats 1800000 in
lemma tensor_gram_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let D := F * G
    let C2 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (∑ p, ∑ i, D p i ^ 2) = C2 := by
  intro F G D C2
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f a b h * (f i j h * f i j c) * (f a b d * (f e g d * f e g c))) = C2 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C2
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, G, D, Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  simp only [r0]

set_option maxHeartbeats 1800000 in
lemma tensor_vec_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let b := F.transpose.mulVec (fun p => G p.1 p.2)
    let C0 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (∑ i, b i ^ 2) = C0 := by
  intro F G b C0
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f g h a * (f i j g * f i j h) * (f b c a * (f d e b * f d e c))) = C0 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.2.2.2.1,x.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C0
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, G, b, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, sq, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  simp only [r0]

set_option maxHeartbeats 1800000 in
lemma tensor_mixed_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let T := F * F.transpose
    let S : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q =>
      (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
    let D := F * G
    let U := S * F
    let C2 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C3 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (∑ p, ∑ i, D p i * U p i) = (C2 + 2 * C3) / 3 := by
  intro F G T S D U C2 C3
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f a b h * (f i j h * f i j c) * (f a b g * f d e g * f d e c)) = C2 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C2
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f a b h * (f i j h * f i j c) * (f a d g * f b e g * f d e c)) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C3
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  have r2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f a b h * (f i j h * f i j c) * (f a e g * f b d g * f d e c)) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C3
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, G, T, S, D, U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, div_mul_eq_mul_div, ← mul_div_assoc, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [r0, r1, r2]
  ring

set_option maxHeartbeats 1800000 in
lemma tensor_swap_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let G := F.transpose * F
    let D := F * G
    let C1 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j) = C1 := by
  intro F G D C1
  have r0 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, f a b h * (f i j h * f i j c) * (f a c d * (f e g d * f e g b))) = C1 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.1,x.2.1), fun _ => rfl, fun _ => rfl⟩
    unfold C1
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, h12, h23, mul_comm, mul_left_comm]
  simp (config := {maxSteps := 200000}) only [F, G, D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  simp only [r0]

end Evaluation

section MatrixProducts

variable {I : Type} [Fintype I]

lemma pair_tensor_product
    (A B : I × I → I × I → I → ℝ)
    (X Y : Matrix (I × I) (I × I) ℝ) (F : Matrix (I × I) I ℝ)
    (hX : ∀ p q, X p q = ∑ i, A p q i)
    (hY : ∀ p q, Y p q = ∑ i, B p q i) :
    (∑ p, ∑ i, (X*F) p i * (Y*F) p i) =
      ∑ x : I × I × I × I × I × I × I × I × I,
        A (x.1,x.2.1) (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1) x.2.2.2.2.2.2.2.2 * F (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1) x.2.2.1 *
        (B (x.1,x.2.1) (x.2.2.2.1,x.2.2.2.2.1) x.2.2.2.2.2.1 * F (x.2.2.2.1,x.2.2.2.2.1) x.2.2.1) := by
  simp only [Matrix.mul_apply, hX, hY, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]

lemma trace_tensor_product
    (A B C : I × I → I × I → I → ℝ)
    (X Y Z : Matrix (I × I) (I × I) ℝ)
    (hX : ∀ p q, X p q = ∑ i, A p q i)
    (hY : ∀ p q, Y p q = ∑ i, B p q i)
    (hZ : ∀ p q, Z p q = ∑ i, C p q i) :
    (X*Y*Z).trace =
      ∑ x : I × I × I × I × I × I × I × I × I,
        A (x.1,x.2.1) (x.2.2.2.2.2.1,x.2.2.2.2.2.2.1) x.2.2.2.2.2.2.2.2 *
        B (x.2.2.2.2.2.1,x.2.2.2.2.2.2.1) (x.2.2.1,x.2.2.2.1) x.2.2.2.2.2.2.2.1 *
        C (x.2.2.1,x.2.2.2.1) (x.1,x.2.1) x.2.2.2.2.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hX, hY, hZ, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]

end MatrixProducts

/- Expand the three summands of the symmetrization by matrix linearity,
leaving nine pairings and twenty-seven trace terms. -/
section MatrixProducts

variable {I : Type} [Fintype I]

set_option maxHeartbeats 1800000 in
lemma tensor_sym_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let T := F * F.transpose
    let S : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q =>
      (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
    let U := S * F
    let C2 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C3 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C4 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (∑ p, ∑ i, U p i ^ 2) = (C2 + 4 * C3 + 4 * C4) / 9 := by
  intro F T S U C2 C3 C4
  let T0 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T p q
  let A0 : I × I → I × I → I → ℝ := fun p q i => f p.1 p.2 i * f q.1 q.2 i
  have e0 (p q) : T0 p q = ∑ i, A0 p q i := by
    simp only [T0,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A0]
  let T1 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T (p.1,q.1) (p.2,q.2)
  let A1 : I × I → I × I → I → ℝ := fun p q i => f p.1 q.1 i * f p.2 q.2 i
  have e1 (p q) : T1 p q = ∑ i, A1 p q i := by
    simp only [T1,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A1]
  let T2 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T (p.1,q.2) (p.2,q.1)
  let A2 : I × I → I × I → I → ℝ := fun p q i => f p.1 q.2 i * f p.2 q.1 i
  have e2 (p q) : T2 p q = ∑ i, A2 p q i := by
    simp only [T2,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A2]
  have hs : S = (1/3 : ℝ) • (T0 + T1 + T2) := by
    ext p q
    simp only [S,T0,T1,T2,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
    ring
  have r0 : (∑ p, ∑ i, (T0*F) p i * (T0*F) p i) = C2 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A0 A0 T0 T0 F e0 e0).trans ?_
    unfold C2
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r1 : (∑ p, ∑ i, (T0*F) p i * (T1*F) p i) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.1,x.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A0 A1 T0 T1 F e0 e1).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r2 : (∑ p, ∑ i, (T0*F) p i * (T2*F) p i) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.1,x.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A0 A2 T0 T2 F e0 e2).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r3 : (∑ p, ∑ i, (T1*F) p i * (T0*F) p i) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A1 A0 T1 T0 F e1 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r4 : (∑ p, ∑ i, (T1*F) p i * (T1*F) p i) = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A1 A1 T1 T1 F e1 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r5 : (∑ p, ∑ i, (T1*F) p i * (T2*F) p i) = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A1 A2 T1 T2 F e1 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r6 : (∑ p, ∑ i, (T2*F) p i * (T0*F) p i) = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A2 A0 T2 T0 F e2 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r7 : (∑ p, ∑ i, (T2*F) p i * (T1*F) p i) = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A2 A1 T2 T1 F e2 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r8 : (∑ p, ∑ i, (T2*F) p i * (T2*F) p i) = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (pair_tensor_product A2 A2 T2 T2 F e2 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A2,F,Matrix.of_apply,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  unfold U
  rw [hs]
  simp only [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,sq,mul_add,add_mul,mul_mul_mul_comm (1/3 : ℝ) _ (1/3 : ℝ) _, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8]
  ring

end MatrixProducts


section MatrixProducts

variable {I : Type} [Fintype I]

set_option maxHeartbeats 6000000 in
lemma tensor_tri_six (f : I → I → I → ℝ)
    (h12 : ∀ a b c, f a b c = f b a c)
    (h23 : ∀ a b c, f a b c = f a c b) :
    let F : Matrix (I × I) I ℝ := Matrix.of fun p i => f p.1 p.2 i
    let T := F * F.transpose
    let S : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q =>
      (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
    let C2 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C3 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C4 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    let C5 := ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * (f x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)))))
    (S*S*S).trace = (C2 + 6 * C3 + 16 * C4 + 4 * C5) / 27 := by
  intro F T S C2 C3 C4 C5
  let T0 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T p q
  let A0 : I × I → I × I → I → ℝ := fun p q i => f p.1 p.2 i * f q.1 q.2 i
  have e0 (p q) : T0 p q = ∑ i, A0 p q i := by
    simp only [T0,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A0]
  let T1 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T (p.1,q.1) (p.2,q.2)
  let A1 : I × I → I × I → I → ℝ := fun p q i => f p.1 q.1 i * f p.2 q.2 i
  have e1 (p q) : T1 p q = ∑ i, A1 p q i := by
    simp only [T1,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A1]
  let T2 : Matrix (I × I) (I × I) ℝ := Matrix.of fun p q => T (p.1,q.2) (p.2,q.1)
  let A2 : I × I → I × I → I → ℝ := fun p q i => f p.1 q.2 i * f p.2 q.1 i
  have e2 (p q) : T2 p q = ∑ i, A2 p q i := by
    simp only [T2,T,F,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,A2]
  have hs : S = (1/3 : ℝ) • (T0 + T1 + T2) := by
    ext p q
    simp only [S,T0,T1,T2,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
    ring
  have r0 : (T0*T0*T0).trace = C2 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A0 A0 T0 T0 T0 e0 e0 e0).trans ?_
    unfold C2
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r1 : (T0*T0*T1).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.1,x.2.1,x.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A0 A1 T0 T0 T1 e0 e0 e1).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r2 : (T0*T0*T2).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.1,x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.1,x.2.1,x.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A0 A2 T0 T0 T2 e0 e0 e2).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r3 : (T0*T1*T0).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A1 A0 T0 T1 T0 e0 e1 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r4 : (T0*T1*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A1 A1 T0 T1 T1 e0 e1 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r5 : (T0*T1*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A1 A2 T0 T1 T2 e0 e1 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r6 : (T0*T2*T0).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A2 A0 T0 T2 T0 e0 e2 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r7 : (T0*T2*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.1,x.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A2 A1 T0 T2 T1 e0 e2 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r8 : (T0*T2*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1),
      fun x => (x.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A0 A2 A2 T0 T2 T2 e0 e2 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r9 : (T1*T0*T0).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1,x.2.1,x.2.2.2.2.2.2.2.2),
      fun x => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A0 A0 T1 T0 T0 e1 e0 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r10 : (T1*T0*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A0 A1 T1 T0 T1 e1 e0 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r11 : (T1*T0*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A0 A2 T1 T0 T2 e1 e0 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r12 : (T1*T1*T0).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A1 A0 T1 T1 T0 e1 e1 e0).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r13 : (T1*T1*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A1 A1 T1 T1 T1 e1 e1 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r14 : (T1*T1*T2).trace = C5 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A1 A2 T1 T1 T2 e1 e1 e2).trans ?_
    unfold C5
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r15 : (T1*T2*T0).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A2 A0 T1 T2 T0 e1 e2 e0).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r16 : (T1*T2*T1).trace = C5 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A2 A1 T1 T2 T1 e1 e2 e1).trans ?_
    unfold C5
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r17 : (T1*T2*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A1 A2 A2 T1 T2 T2 e1 e2 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r18 : (T2*T0*T0).trace = C3 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.1,x.2.1,x.2.2.2.2.2.2.2.2),
      fun x => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A0 A0 T2 T0 T0 e2 e0 e0).trans ?_
    unfold C3
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r19 : (T2*T0*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A0 A1 T2 T0 T1 e2 e0 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r20 : (T2*T0*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.1,x.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A0 A2 T2 T0 T2 e2 e0 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r21 : (T2*T1*T0).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A1 A0 T2 T1 T0 e2 e1 e0).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r22 : (T2*T1*T1).trace = C5 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A1 A1 T2 T1 T1 e2 e1 e1).trans ?_
    unfold C5
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r23 : (T2*T1*T2).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.1,x.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A1 A2 T2 T1 T2 e2 e1 e2).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r24 : (T2*T2*T0).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.1,x.2.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A2 A0 T2 T2 T0 e2 e2 e0).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A0, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r25 : (T2*T2*T1).trace = C4 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.2.2.2,x.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.1),
      fun x => (x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.1,x.2.2.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A2 A1 T2 T2 T1 e2 e2 e1).trans ?_
    unfold C4
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A1, A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  have r26 : (T2*T2*T2).trace = C5 := by
    let e : (I × I × I × I × I × I × I × I × I) ≃ (I × I × I × I × I × I × I × I × I) :=
      ⟨fun x => (x.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.1,x.1,x.2.2.2.2.2.1,x.2.1,x.2.2.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),
      fun x => (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2,x.2.2.2.1,x.2.1,x.2.2.2.2.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
    refine (trace_tensor_product A2 A2 A2 T2 T2 T2 e2 e2 e2).trans ?_
    unfold C5
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A2,e,Equiv.coe_fn_mk,h12,h23,mul_comm,mul_left_comm]
  rw [hs]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26]
  ring

end MatrixProducts

set_option maxHeartbeats 2800000 in
lemma tensor_cumulants {I J : Type} [Fintype I] [Fintype J] (w : J → ℝ) (V : J → I → ℝ) (hw : (∑ j, w j) = 1) :
    let K := fun i j => dotProduct (V i) (V j)
    let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
    let F : Matrix (I × I) I ℝ := fun p i =>
      ∑ a, w a * V a p.1 * V a p.2 * V a i
    let G := F.transpose * F
    let T := F * F.transpose
    let S : Matrix (I × I) (I × I) ℝ := fun p q =>
      (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
    let D := F * G
    let U := S * F
    let b := F.transpose.mulVec (fun p => G p.1 p.2)
    let x := 6*A (fun i j _ _ _ _ => K i j^3)
    let y := 108*A (fun i j k l _ _ => K i j^3*K k l^3) +
      1944*A (fun i j k l _ _ => K i j^2*K i k*K j l*K k l^2) +
      1296*A (fun i j k l _ _ => K i j*K i k*K i l*K j k*K j l*K k l)
    let z := 3240*A (fun i j k l p q => K i j^3*K k l^3*K p q^3) +
      174960*A (fun i j k l p q => K i j^3*K k l^2*K k p*K l q*K p q^2) +
      116640*A (fun i j k l p q => K i j^3*K k l*K k p*K k q*K l p*K l q*K p q) +
      1049760*A (fun i j k l p q => K i j^2*K i k*K j k*K k l*K l p*K l q*K p q^2) +
      2099520*A (fun i j k l p q => K i j^2*K i k*K j l*K k l*K k p*K l q*K p q^2) +
      699840*A (fun i j k l p q => K i j^2*K i k*K j l*K k p^2*K l q^2*K p q) +
      4199040*A (fun i j k l p q => K i j^2*K i k*K j l*K k p*K k q*K l p*K l q*K p q) +
      2799360*A (fun i j k l p q => K i j*K i k*K i l*K j k*K j p*K k q*K l p*K l q*K p q) +
      466560*A (fun i j k l p q => K i j*K i k*K i l*K j p*K j q*K k p*K k q*K l p*K l q)
    x = 6 * G.trace ∧ y - 3*x^2 = 1296 * ((∑ i, ∑ j, G i j ^ 2) + 3/2 * ∑ p, ∑ q, S p q ^ 2) ∧
    z - 15*y*x + 30*x^3 = 46656 * (135/2 * (S*S*S).trace - 20 * (∑ p, ∑ i, D p i ^ 2) +
       45/2 * (∑ i, b i ^ 2) + 165/2 * (∑ p, ∑ i, D p i * U p i) +
       45 * (∑ p, ∑ i, U p i ^ 2) +
       45 * ∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j) := by
  intro K A F G T S D U b x y z
  let f := fun i j k => ∑ a, w a * V a i * V a j * V a k
  have h12 (i j k) : f i j k = f j i k := by
    refine Finset.sum_congr rfl fun r _ => ?_
    ac_rfl
  have h23 (i j k) : f i j k = f i k j := by
    refine Finset.sum_congr rfl fun r _ => ?_
    ac_rfl
  let Y20 := A (fun i j _ _ _ _ => K i j^3)
  have v20 : Y20 = ∑ x : I × I × I, (f x.1 x.2.1 x.2.2 * f x.1 x.2.1 x.2.2) :=
    contract_2_0 w V hw
  let Y40 := A (fun i j k l _ _ => K i j^2*K i k*K j l*K k l^2)
  have v40 : Y40 = ∑ x : I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 * f x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))) :=
    contract_4_0 w V hw
  let Y41 := A (fun i j k l _ _ => K i j*K i k*K i l*K j k*K j l*K k l)
  have v41 : Y41 = ∑ x : I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.1 x.2.2.2.2.2 * f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))) :=
    contract_4_1 w V hw
  let Y60 := A (fun i j k l p q => K i j^2*K i k*K j k*K k l*K l p*K l q*K p q^2)
  have v60 : Y60 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_0 w V
  let Y61 := A (fun i j k l p q => K i j^2*K i k*K j l*K k l*K k p*K l q*K p q^2)
  have v61 : Y61 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_1 w V
  let Y62 := A (fun i j k l p q => K i j^2*K i k*K j l*K k p^2*K l q^2*K p q)
  have v62 : Y62 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_2 w V
  let Y63 := A (fun i j k l p q => K i j^2*K i k*K j l*K k p*K k q*K l p*K l q*K p q)
  have v63 : Y63 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.1 x.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_3 w V
  let Y64 := A (fun i j k l p q => K i j*K i k*K i l*K j k*K j p*K k q*K l p*K l q*K p q)
  have v64 : Y64 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.1 x.2.2.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * (f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * f x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_4 w V
  let Y65 := A (fun i j k l p q => K i j*K i k*K i l*K j p*K j q*K k p*K k q*K l p*K l q)
  have v65 : Y65 = ∑ x : I × I × I × I × I × I × I × I × I, (f x.1 x.2.1 x.2.2.1 * (f x.1 x.2.2.2.1 x.2.2.2.2.1 * (f x.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 * (f x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 * (f x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 * f x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2))))) :=
    contract_6_5 w V
  have e0 : G.trace = Y20 := by
    rw [v20]
    exact tensor_variance f h12 h23
  have e1 : (∑ i, ∑ j, G i j ^ 2) = Y40 := by
    rw [v40]
    exact tensor_gram_four f h12 h23
  have e2 : (∑ p, ∑ q, S p q ^ 2) = (3 * Y40 + 6 * Y41) / 9 := by
    rw [v40, v41]
    exact tensor_sym_four f h12 h23
  have e3 : (∑ p, ∑ i, D p i ^ 2) = Y62 := by
    rw [v62]
    exact tensor_gram_six f h12 h23
  have e4 : (∑ i, b i ^ 2) = Y60 := by
    rw [v60]
    exact tensor_vec_six f h12 h23
  have e5 : (∑ p, ∑ i, D p i * U p i) = (Y62 + 2 * Y63) / 3 := by
    rw [v62, v63]
    exact tensor_mixed_six f h12 h23
  have e6 : (∑ p, ∑ i, U p i ^ 2) = (Y62 + 4 * Y63 + 4 * Y64) / 9 := by
    rw [v62, v63, v64]
    exact tensor_sym_six f h12 h23
  have e7 : (∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j) = Y61 := by
    rw [v61]
    exact tensor_swap_six f h12 h23
  have e8 : (S*S*S).trace = (Y62 + 6 * Y63 + 16 * Y64 + 4 * Y65) / 27 := by
    rw [v62, v63, v64, v65]
    exact tensor_tri_six f h12 h23
  let Z := A (fun i j k l _ _ => K i j^3*K k l^3)
  have d4 : Z = Y20 * Y20 :=
    separate_components w hw (fun i j => K i j ^ 3) (fun i j _ _ => K i j ^ 3)
  have d0 : A (fun i j k l p q => K i j^3*K k l^3*K p q^3) = Y20 * Z := by
    have q := separate_components w hw (fun i j => K i j ^ 3) (fun i j k l => K i j^3*K k l^3)
    simpa only [A,Y20,Z,mul_assoc] using q
  have d1 : A (fun i j k l p q => K i j^3*K k l^2*K k p*K l q*K p q^2) = Y20 * Y40 := by
    have q := separate_components w hw (fun i j => K i j ^ 3) (fun i j k l => K i j^2*K i k*K j l*K k l^2)
    simpa only [A,Y20,Y40,mul_assoc] using q
  have d2 : A (fun i j k l p q => K i j^3*K k l*K k p*K k q*K l p*K l q*K p q) = Y20 * Y41 := by
    have q := separate_components w hw (fun i j => K i j ^ 3) (fun i j k l => K i j*K i k*K i l*K j k*K j l*K k l)
    simpa only [A,Y20,Y41,mul_assoc] using q
  change 6*Y20 = 6*G.trace ∧ y - 3*x^2 = 1296 * ((∑ i, ∑ j, G i j ^ 2) + 3/2 * ∑ p, ∑ q, S p q ^ 2) ∧ z - 15*y*x + 30*x^3 = 46656 * (135/2 * (S*S*S).trace - 20 * (∑ p, ∑ i, D p i ^ 2) +
       45/2 * (∑ i, b i ^ 2) + 165/2 * (∑ p, ∑ i, D p i * U p i) +
       45 * (∑ p, ∑ i, U p i ^ 2) +
       45 * ∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j)
  have hx : x = 6*Y20 := rfl
  have hy : y = 108*Z + 1944*Y40 + 1296*Y41 := rfl
  have hz : z = 3240*(Y20 * Z) + 174960*(Y20 * Y40) + 116640*(Y20 * Y41) +
      1049760*Y60 + 2099520*Y61 + 699840*Y62 + 4199040*Y63 + 2799360*Y64 + 466560*Y65 := by
    unfold z
    rw [d0,d1,d2]
  refine ⟨by rw [e0],?_,?_⟩
  · rw [hy,hx,d4,e1,e2]
    ring
  · rw [hz,hy,hx,d4,e3,e4,e5,e6,e7,e8]
    ring

section Matrices

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma double_cauchy (A B : Matrix I J ℝ) :
    (∑ i, ∑ j, A i j * B i j) ≤
      Real.sqrt (∑ i, ∑ j, A i j ^ 2) * Real.sqrt (∑ i, ∑ j, B i j ^ 2) := by
  simpa only [Fintype.sum_prod_type] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun p : I × J => A p.1 p.2) (fun p => B p.1 p.2)

lemma gram_mulvec_bound (A : Matrix I J ℝ) (v : J → ℝ) :
    (∑ i, A.mulVec v i ^ 2) ≤
    Real.sqrt (∑ i, ∑ j, (A.transpose * A) i j ^ 2) * ∑ j, v j ^ 2 := by
  let B : Matrix J J ℝ := fun i j => v i * v j
  have hB : (∑ i, ∑ j, B i j ^ 2) = (∑ i, v i ^ 2)^2 := by
    simp only [B, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h := double_cauchy (A.transpose * A) B
  rw [hB, Real.sqrt_sq (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  calc
    _ = dotProduct (A.mulVec v) (A.mulVec v) := by simp only [dotProduct,sq]
    _ = dotProduct v ((A.transpose * A).mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
    _ = _ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [B]
      ring

lemma gram_product_bound (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (∑ i, ∑ k, (A*B) i k ^ 2) ≤
    Real.sqrt (∑ i, ∑ j, (A.transpose*A) i j ^ 2) * ∑ j, ∑ k, B j k ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j k => B j k ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => gram_mulvec_bound A (fun j => B j k)

lemma frob_product_bound (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (∑ i, ∑ k, (A*B) i k ^ 2) ≤
    (∑ i, ∑ j, A i j ^ 2) * ∑ j, ∑ k, B j k ^ 2 := by
  rw [Finset.sum_comm (f := fun j k => B j k ^ 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B j k)

lemma gram_trace_sq (A : Matrix I J ℝ) :
    (∑ i, ∑ j, (A.transpose * A) i j ^ 2) ≤ (A.transpose * A).trace ^ 2 := by
  have he : (A.transpose*A).trace = ∑ j, ∑ i, A i j ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have h := frob_product_bound A.transpose A
  rw [he, sq (∑ j, ∑ i, A i j ^ 2)]
  simpa only [Matrix.transpose_apply, Finset.sum_comm (f := fun i j => A i j ^ 2)] using h

lemma gram_swap (A : Matrix I J ℝ) :
    (∑ i, ∑ j, (A * A.transpose) i j ^ 2) =
    (∑ i, ∑ j, (A.transpose * A) i j ^ 2) := by
  have hx {K : Type} [Fintype K] (X : Matrix K K ℝ) (hs : X.transpose = X) :
      (∑ i, ∑ j, X i j ^ 2) = (X * X).trace := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show X j i = X i j from congrArg (fun Y : Matrix K K ℝ => Y i j) hs, sq]
  rw [hx _ (by simp [Matrix.transpose_mul]), hx _ (by simp [Matrix.transpose_mul]),
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma trace_cube_bound (A : Matrix I I ℝ) :
    (A*A*A).trace ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) * (∑ i, ∑ j, A i j ^ 2) := by
  let h := ∑ i, ∑ j, A i j ^ 2
  have hh : 0 ≤ h := by unfold h; positivity
  have hA := double_cauchy (A*A) A.transpose
  have ht : (∑ i, ∑ j, A.transpose i j ^ 2) = h := Finset.sum_comm
  rw [ht] at hA
  refine hA.trans ?_
  rw [mul_comm (Real.sqrt h)]
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (frob_product_bound A A)).trans_eq (Real.sqrt_mul_self hh)) (by positivity)

lemma average_four_bound (T : Matrix (I × I) (I × I) ℝ) :
    (∑ p, ∑ q, ((T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1))/3)^2) ≤
    ∑ p, ∑ q, T p q ^ 2 := by
  let J := (I × I) × I × I
  let X := fun p : J => T p.1 p.2
  let e : J ≃ J := ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
    fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),fun _ => rfl,fun _ => rfl⟩
  let f : J ≃ J := ⟨fun p => ((p.1.1,p.2.2),(p.1.2,p.2.1)),
    fun p => ((p.1.1,p.2.1),(p.2.2,p.1.2)),fun _ => rfl,fun _ => rfl⟩
  suffices (∑ p : J, ((X p + X (e p) + X (f p))/3)^2) ≤ ∑ p, X p ^ 2 by
    simpa only [X, e, f, J, Equiv.coe_fn_mk, Fintype.sum_prod_type] using this
  have he := e.sum_comp (fun p => X p ^ 2)
  have hf := f.sum_comp (fun p => X p ^ 2)
  calc
    _ ≤ ∑ p, (X p^2 + X (e p)^2 + X (f p)^2)/3 := by
      refine Finset.sum_le_sum fun p _ => ?_
      linarith only [sq_nonneg (X p - X (e p)),sq_nonneg (X p - X (f p)),
        sq_nonneg (X (e p) - X (f p))]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, he, hf]
      ring

lemma crossed_bound (D : Matrix (I × I) I ℝ) :
    (∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j) ≤ (∑ p, ∑ k, D p k ^ 2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j, ∑ k, (D (i,j) k ^ 2 + D (i,k) j ^ 2) / 2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      linarith only [sq_nonneg (D (i,j) k - D (i,k) j)]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j k => D (i,k) j ^ 2)]
      ring

end Matrices

section Ratio

/-- A homogeneous inequality for the two contraction norms. Splitting the
nonnegative quadrant at a = 2b makes all the coefficients of the gap positive. -/
lemma cumulant_polynomial (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    135/2*b^3 + 95/2*a^3 + 165/2*a^2*b + 45*b^2*a ≤
      68 * (Real.sqrt (a^2 + 3/2*b^2))^3 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow 68, ← pow_mul, show 3*2 = 2*3 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rcases le_total (2*b) a with h | h
  · obtain ⟨c,hc,e⟩ : ∃ c : ℝ, 0 ≤ c ∧ a = 2*b+c := ⟨a-2*b,sub_nonneg.mpr h,by ring⟩
    rw [e]
    linarith only [show 0 ≤ 67047*b^6 + 155748*c*b^5 + 438906*c^2*b^4 +
      517266*c^3*b^3 + 293667*c^4*b^2 + 82302*c^5*b + 9471*c^6 by positivity]
  · obtain ⟨c,hc,e⟩ : ∃ c : ℝ, 0 ≤ c ∧ b = a/2+c := ⟨b-a/2,by linarith,by ring⟩
    rw [e]
    linarith only [show 0 ≤ 67047/64*a^6 + 45393/16*c*a^5 + 1203849/16*c^2*a^4 +
      277587/2*c^3*a^3 + 708777/4*c^4*a^2 + 108297*c^5*a + 44199*c^6 by positivity]

lemma cumulant_ratio {s h V A B U D T q r : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hh' : h ≤ s) (hs' : s ≤ (1/6)^2)
    (hT : T ≤ Real.sqrt h * h) (hV : V ≤ Real.sqrt s * s)
    (hA : A ≤ V) (hB : B ≤ Real.sqrt s * s) (hU : U ≤ Real.sqrt s * h)
    (hD : D ≤ s * Real.sqrt h)
    (h4 : q = 1296 * (s + 3/2*h))
    (h6 : r = 46656 * (135/2*T - 20*V + 45/2*B + 165/2*D + 45*U + 45*A)) :
    0 ≤ q ∧ q ≤ 90 ∧ r ≤ 68 * Real.sqrt q ^ 3 := by
  refine ⟨by linarith,by linarith,?_⟩
  have hp := cumulant_polynomial _ _ (Real.sqrt_nonneg s) (Real.sqrt_nonneg h)
  rw [show Real.sqrt h ^ 3 = Real.sqrt h * h by
        rw [pow_succ', Real.sq_sqrt hh],
      show Real.sqrt s ^ 3 = Real.sqrt s * s by
        rw [pow_succ', Real.sq_sqrt hs],
      Real.sq_sqrt hs, Real.sq_sqrt hh] at hp
  rw [h4, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1296),
      show Real.sqrt 1296 = 36 by norm_num]
  linarith only [hp,h6,hT,hV,hA,hB,hU,hD]

lemma mixed_contraction {I J : Type} [Fintype I] [Fintype J] (D U : Matrix I J ℝ)
    {s h : ℝ} (hs : 0 ≤ s)
    (hD : (∑ p, ∑ i, D p i ^ 2) ≤ Real.sqrt s * s)
    (hU : (∑ p, ∑ i, U p i ^ 2) ≤ Real.sqrt s * h) :
    (∑ p, ∑ i, D p i * U p i) ≤ s * Real.sqrt h := by
  refine (double_cauchy D U).trans ?_
  refine le_trans (mul_le_mul (Real.sqrt_le_sqrt hD) (Real.sqrt_le_sqrt hU)
    (by positivity) (by positivity)) ?_
  rw [← Real.sqrt_mul (by positivity), mul_mul_mul_comm, Real.mul_self_sqrt hs, ← mul_assoc,
    Real.sqrt_mul (mul_nonneg hs hs), Real.sqrt_mul_self hs]

set_option maxHeartbeats 2400000 in
lemma real_cumulants {I : Type} [Fintype I]
    (a : I → ℝ) (f : I → I → I → ℝ) :
    let μ := Measure.pi fun _ : I => gaussianReal 0 1
    let X := fun z : I → ℝ => (∑ i, a i * z i) +
        ∑ i, ∑ j, ∑ k, f i j k * z i * z j * z k
    let m := fun r : ℕ => ∫ z, (X z)^r ∂μ
    (∀ i, (∫ z, z i * X z ∂μ) = 0) → m 2 = 1 →
      0 ≤ m 4 - 3 ∧ m 4 - 3 ≤ 90 ∧
      m 6 - 15*m 4 + 30 ≤ 68 * Real.sqrt (m 4 - 3)^3 := by
  intro μ X m ho hn
  obtain ⟨H,h₀,hr⟩ := hermite_exists I
  obtain ⟨J,hJ,w,V,hw,hX⟩ := rank_wick_form h₀ hr a f ho
  let K := fun i j => dotProduct (V i) (V j)
  let A := fun P : J → J → J → J → J → J → ℝ =>
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, (w i * (w j * (w k * (w l * (w p * w q))))) * P i j k l p q
  let F : Matrix (I × I) I ℝ := fun p i => ∑ a, w a * V a p.1 * V a p.2 * V a i
  let G := F.transpose * F
  let T := F * F.transpose
  let S : Matrix (I × I) (I × I) ℝ := fun p q =>
    (T p q + T (p.1,q.1) (p.2,q.2) + T (p.1,q.2) (p.2,q.1)) / 3
  let D := F * G
  let U := S * F
  let b := F.transpose.mulVec (fun p => G p.1 p.2)
  let s := ∑ i, ∑ j, G i j ^ 2
  let h := ∑ p, ∑ q, S p q ^ 2
  let m₂ := 6*A (fun i j _ _ _ _ => K i j^3)
  let m₄ := 108*A (fun i j k l _ _ => K i j^3*K k l^3) +
        1944*A (fun i j k l _ _ => K i j^2*K i k*K j l*K k l^2) +
        1296*A (fun i j k l _ _ => K i j*K i k*K i l*K j k*K j l*K k l)
  let m₆ := 3240*A (fun i j k l p q => K i j^3*K k l^3*K p q^3) +
        174960*A (fun i j k l p q => K i j^3*K k l^2*K k p*K l q*K p q^2) +
        116640*A (fun i j k l p q => K i j^3*K k l*K k p*K k q*K l p*K l q*K p q) +
        1049760*A (fun i j k l p q => K i j^2*K i k*K j k*K k l*K l p*K l q*K p q^2) +
        2099520*A (fun i j k l p q => K i j^2*K i k*K j l*K k l*K k p*K l q*K p q^2) +
        699840*A (fun i j k l p q => K i j^2*K i k*K j l*K k p^2*K l q^2*K p q) +
        4199040*A (fun i j k l p q => K i j^2*K i k*K j l*K k p*K k q*K l p*K l q*K p q) +
        2799360*A (fun i j k l p q => K i j*K i k*K i l*K j k*K j p*K k q*K l p*K l q*K p q) +
        466560*A (fun i j k l p q => K i j*K i k*K i l*K j p*K j q*K k p*K k q*K l p*K l q)
  obtain ⟨e₂,e₄,e₆⟩ := wick_moments h₀ hr w V hw
  have hX' (z) : X z = ∑ i, w i * H 3 (V i) z := hX z
  have a₂ : m 2 = m₂ := by
    change (∫ z, X z ^ 2 ∂μ) = _
    simp_rw [hX']
    simpa only [m₂,K,A,pow_succ _ 2,sq,mul_assoc] using e₂
  have a₄ : m 4 = m₄ := by
    change (∫ z, X z ^ 4 ∂μ) = _
    simp_rw [hX']
    simpa only [m₄,K,A,pow_succ _ 2,sq,mul_assoc] using e₄
  have a₆ : m 6 = m₆ := by
    change (∫ z, X z ^ 6 ∂μ) = _
    simp_rw [hX']
    simpa only [m₆,K,A,pow_succ _ 2,sq,mul_assoc] using e₆
  obtain ⟨h2,h4,h6⟩ := tensor_cumulants w V hw
  change m₂ = 6 * G.trace at h2
  change m₄ - 3*(m₂)^2 = 1296 * (s + 3/2*h) at h4
  change m₆ - 15*m₄*m₂ + 30*(m₂)^3 = 46656 *
        (135/2 * (S*S*S).trace - 20 * (∑ p, ∑ i, D p i ^ 2) +
         45/2 * (∑ i, b i ^ 2) + 165/2 * (∑ p, ∑ i, D p i * U p i) +
         45 * (∑ p, ∑ i, U p i ^ 2) +
         45 * ∑ i, ∑ j, ∑ k, D (i,j) k * D (i,k) j) at h6
  rw [← a₂] at h2
  rw [← a₄, ← a₂] at h4
  rw [← a₆, ← a₄, ← a₂] at h6
  rw [hn, one_pow, mul_one] at h4
  rw [hn, mul_one, one_pow, mul_one] at h6
  have hs : 0 ≤ s := by unfold s; positivity
  have hh : 0 ≤ h := by unfold h; positivity
  have ht := gram_swap F
  have hhs : h ≤ s := (average_four_bound T).trans_eq ht
  have hss : s ≤ (1/6)^2 := (gram_trace_sq F).trans_eq
    (congrArg (fun x : ℝ => x^2) (show G.trace = 1/6 by linarith only [hn,h2]))
  have hb : (∑ i, b i ^ 2) ≤ Real.sqrt s * s := by
    have h' := gram_mulvec_bound F.transpose (fun p => G p.1 p.2)
    rw [Matrix.transpose_transpose, ht, Fintype.sum_prod_type] at h'
    exact h'
  have hd : (∑ p, ∑ i, D p i ^ 2) ≤ Real.sqrt s * s := gram_product_bound F G
  have hu : (∑ p, ∑ i, U p i ^ 2) ≤ Real.sqrt s * h := by
    have h' := gram_product_bound F.transpose S.transpose
    rw [Matrix.transpose_transpose, ht, ← Matrix.transpose_mul] at h'
    simp only [Matrix.transpose_apply] at h'
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => S j i ^ 2)] at h'
    exact h'
  exact cumulant_ratio hs hh hhs hss (trace_cube_bound S) hd (crossed_bound D) hb hu
    (mixed_contraction D U hs hd hu) h4 h6

lemma complex_from_cumulants (m n : ℝ) (ha : 0 ≤ 3/2*m - 3)
    (hb : 3/2*m - 3 ≤ 90)
    (hc : 5/2*n - 15*(3/2*m) + 30 ≤ 68 * Real.sqrt (3/2*m - 3)^3) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 31/4 ∧ m = 2 + x^2 ∧ n ≤ 6 + 9*x^2 + 50*x^3 := by
  let x := Real.sqrt (m-2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x ^ 2 = m - 2 := Real.sq_sqrt (by linarith)
  refine ⟨x,hx,?_,by linarith,?_⟩
  · exact le_of_sq_le_sq (by linarith) (by norm_num)
  rw [show 3/2*m - 3 = 3/2*(m - 2) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2),
    mul_pow] at hc
  have hroot : 68*Real.sqrt (3/2) ^ 3 ≤ (125 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, ← pow_mul, show 3*2 = 2*3 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [he, hc, mul_le_mul_of_nonneg_right hroot (pow_nonneg hx 3)]

end Ratio

section RealSplit

variable {n : ℕ} {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma unit_rotation (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (u : ℂ) (hu : ‖u‖ = 1) : MeasurePreserving (fun z : Fin n → ℂ => u • z) (Measure.pi fun _ : Fin n => γ) (Measure.pi fun _ : Fin n => γ) := by
  refine measurePreserving_pi (fun _ : Fin n => γ) (fun _ => γ)
    (f := fun _ z => u * z) fun _ => ?_
  refine ⟨by fun_prop, Measure.ext_of_charFun <| funext fun t => ?_⟩
  have hinner (z : ℂ) : ⟪u*z, t⟫_ℝ = ⟪z, conj u * t⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.inner_apply, map_mul (starRingEnd ℂ)]
    congr 1
    ring
  calc
    _ = charFun γ (conj u * t) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      simp_rw [hinner]
    _ = _ := by rw [gauss_fourier hg, gauss_fourier hg, norm_mul, Complex.norm_conj, hu, one_mul]

lemma complex_real_split (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) :
    MeasurePreserving (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
      (Measure.pi fun _ : Fin n => γ) (Measure.pi fun _ : Fin n × Bool => gaussianReal 0 1) := by
  let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
  let μ := (Measure.pi fun _ : Fin n => γ)
  have hm : Measurable g := by
    refine measurable_pi_iff.mpr (fun p => ?_)
    unfold g
    cases p with
    | mk i b => cases b <;> simp <;> fun_prop
  refine ⟨hm, (charFun_eq_pi_iff (ν := μ.map g)
    (μ := fun _ : Fin n × Bool => gaussianReal 0 1)).mp ?_⟩
  intro t
  let T : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i =>
    (⟨Real.sqrt 2 * t (i,true), Real.sqrt 2 * t (i,false)⟩ : ℂ)
  have hi (z : Fin n → ℂ) :
      ⟪WithLp.toLp 2 (g z), t⟫_ℝ = ⟪WithLp.toLp 2 z, T⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, real_inner_eq_re_inner ℂ (z i), RCLike.inner_apply]
    simp [g,T]
    ring
  have hn : ‖T‖^2 = 2 * ∑ p, (t p)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [T]
    nlinarith only [congrArg (fun u : ℝ => u * (t (i,true)^2 + t (i,false)^2))
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  calc
    _ = charFun (μ.map (WithLp.toLp 2)) T := by
      rw [Measure.map_map (by fun_prop) hm, charFun_apply,
        integral_map (by fun_prop) (by fun_prop), charFun_apply,
        integral_map (by fun_prop) (by fun_prop)]
      simp_rw [Function.comp_apply, hi]
    _ = _ := by
      rw [multigauss_fourier hg, ← Complex.ofReal_pow, hn]
      simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one,
        one_mul]
      congr 1
      ring_nf
      rw [Finset.sum_mul]

end RealSplit

section RealForms

variable {n : ℕ}

lemma real_coordinates (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
    ∃ A : (Fin n × Bool) → ℂ, ∀ z, L z = ∑ p, A p * (g z p : ℂ) := by
  intro g
  refine ⟨fun p => L (Pi.single p.1 1) * (if p.2 then 1 else Complex.I) / ↑(Real.sqrt 2), ?_⟩
  intro z
  rw [linear_expand, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [g, if_true, Bool.false_eq_true, if_false, Complex.ofReal_mul]
  have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  calc
    _ = L (Pi.single i 1) * ((↑(z i).re : ℂ) + (z i).im * Complex.I) := by
      rw [Complex.re_add_im]
    _ = _ := by field_simp

lemma cubic_coordinates {q : (Fin n → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) :
    let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
    ∃ (A : (Fin n × Bool) → ℂ) (F : (Fin n × Bool) → (Fin n × Bool) → (Fin n × Bool) → ℂ),
      ∀ z, q z = (∑ i, A i * ↑(g z i)) + ∑ i, ∑ j, ∑ k,
        F i j k * ↑(g z i) * ↑(g z j) * ↑(g z k) := by
  intro g
  induction hq using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,b,c,d,he⟩ := h
    obtain ⟨A,hA⟩ := real_coordinates a
    obtain ⟨B,hB⟩ := real_coordinates b
    obtain ⟨C,hC⟩ := real_coordinates c
    obtain ⟨D,hD⟩ := real_coordinates d
    refine ⟨A,fun i j k => B k * C j * conj (D i), fun z => ?_⟩
    rw [he, hA, hB, hC, hD, map_sum]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    dsimp only [g]
    ring
  | zero => exact ⟨0,0, by simp⟩
  | add q r _ _ hq hr =>
    obtain ⟨A,F,ha⟩ := hq
    obtain ⟨B,T,hb⟩ := hr
    refine ⟨A+B,F+T,fun z => ?_⟩
    simp only [Pi.add_apply,ha,hb,add_mul,Finset.sum_add_distrib]
    abel
  | smul c f _ ih =>
    obtain ⟨A,F,hA⟩ := ih
    refine ⟨c • A,c • F, fun z => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hA,mul_add,Finset.mul_sum,mul_assoc]

lemma real_form {q : (Fin n → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) :
    let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
    ∃ (a : (Fin n × Bool) → ℝ) (f : (Fin n × Bool) → (Fin n × Bool) → (Fin n × Bool) → ℝ),
      ∀ z, Real.sqrt 2 * (q z).re =
        (∑ i, a i * g z i) + ∑ i, ∑ j, ∑ k, f i j k * g z i * g z j * g z k := by
  intro g
  obtain ⟨A,F,h⟩ := cubic_coordinates hq
  refine ⟨fun i => Real.sqrt 2 * (A i).re,fun i j k => Real.sqrt 2 * (F i j k).re,fun z => ?_⟩
  rw [h]
  simp only [g,Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_add,Finset.mul_sum]
  simp only [mul_assoc]

end RealForms

section Circular

variable {n : ℕ} {q : (Fin n → ℂ) → ℂ}

lemma cubic_rotation (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) (u : ℂ) (hu : ‖u‖ = 1) (z : Fin n → ℂ) :
    q (u • z) = u * q z := by
  induction hq using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,b,c,d,he⟩ := h
    have he' : u * conj u = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      norm_num
    rw [he,he]
    simp only [map_smul,smul_eq_mul,map_mul]
    linear_combination u*b z*c z*conj (d z) * he'
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Pi.add_apply,ha,hb,mul_add]
  | smul c _ _ ha => simp only [Pi.smul_apply,smul_eq_mul,ha]; ring

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma real_cross (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (ho : ∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ z, conj (L z) * q z ∂(Measure.pi fun _ : Fin n => γ)) = 0)
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    (∫ z, Real.sqrt 2 * (L z).re * (Real.sqrt 2 * (q z).re) ∂(Measure.pi fun _ : Fin n => γ)) = 0 := by
  have hL := linear_mom hg L
  have hq' := cubic_mom hg hq
  have hA : Integrable (fun z => conj (L z) * q z) (Measure.pi fun _ : Fin n => γ) :=
    mom_integrable (mom_mul (fun i => (hL i).star) hq')
  have hB := mom_integrable (mom_mul hL hq')
  have hz : (∫ z, L z * q z ∂(Measure.pi fun _ : Fin n => γ)) = 0 := by
    have h := mp_integral (unit_rotation (n := n) hg Complex.I Complex.norm_I) hB.1
    have he (z) : L (Complex.I • z) * q (Complex.I • z) = -(L z * q z) := by
      rw [cubic_rotation hq _ Complex.norm_I, map_smul, smul_eq_mul, mul_mul_mul_comm,
        ← sq, Complex.I_sq, neg_one_mul]
    simp_rw [he, integral_neg] at h
    exact neg_eq_self.mp h
  have he (z) : Real.sqrt 2 * (L z).re * (Real.sqrt 2 * (q z).re) =
      (conj (L z) * q z + L z * q z).re := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [he]
  change (∫ z, RCLike.re (conj (L z) * q z + L z * q z) ∂(Measure.pi fun _ : Fin n => γ)) = 0
  rw [integral_re (hA.fun_add hB), integral_add hA hB, ho, hz, add_zero, map_zero]

lemma real_orthogonal (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (ho : ∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ z, conj (L z) * q z ∂(Measure.pi fun _ : Fin n => γ)) = 0) :
    let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
    ∀ p, (∫ z, g z p * (Real.sqrt 2 * (q z).re) ∂(Measure.pi fun _ : Fin n => γ)) = 0 := by
  intro g p
  rcases p with ⟨i,b⟩
  cases b
  · simpa [g, Complex.mul_re] using
      real_cross hg hq ho ((-Complex.I) • (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ))
  · exact real_cross hg hq ho (LinearMap.proj i)

lemma circular_moment (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (k : ℕ) (hk : k ≠ 0) (c : ℝ)
    (hs : ∀ x y : ℝ, (Real.sqrt 2 * x)^(2*k) + (Real.sqrt 2 * (-y))^(2*k) +
      (x-y)^(2*k) + (x+y)^(2*k) = 4*c * (x^2+y^2)^k) :
    (∫ z, (Real.sqrt 2 * (q z).re) ^ (2*k) ∂(Measure.pi fun _ : Fin n => γ)) =
    c * ∫ z, ‖q z‖ ^ (2*k) ∂(Measure.pi fun _ : Fin n => γ) := by
  let μ := (Measure.pi fun _ : Fin n => γ)
  let X := fun z => (Real.sqrt 2 * (q z).re) ^ (2*k)
  have hq' := cubic_meas hq
  have hx : Integrable X μ := by
    have hi := (mom_pow (cubic_mom hg hq) (2*k) (by omega)).const_mul (Real.sqrt 2 ^ (2*k))
    refine Integrable.mono' hi (by unfold X; fun_prop) (Eventually.of_forall fun z => ?_)
    simp only [X, norm_pow, norm_mul, Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)) _
  let u : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
  have hu : ‖u‖ = 1 := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [u]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [u]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hu' : ‖conj u‖ = 1 := by rw [Complex.norm_conj,hu]
  have m₁ := unit_rotation (n := n) hg Complex.I Complex.norm_I
  have m₂ := unit_rotation (n := n) hg u hu
  have m₃ := unit_rotation (n := n) hg (conj u) hu'
  have i₁ : Integrable (fun z => X (Complex.I • z)) μ := m₁.integrable_comp_of_integrable hx
  have i₂ : Integrable (fun z => X (u • z)) μ := m₂.integrable_comp_of_integrable hx
  have i₃ : Integrable (fun z => X (conj u • z)) μ := m₃.integrable_comp_of_integrable hx
  have hid (z : Fin n → ℂ) : X z + X (Complex.I • z) + X (u • z) + X (conj u • z) =
      4*c * ‖q z‖ ^ (2*k) := by
    unfold X
    rw [cubic_rotation hq _ Complex.norm_I,cubic_rotation hq _ hu,cubic_rotation hq _ hu',
      pow_mul ‖q z‖, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hi : (Complex.I * q z).re = -(q z).im := by simp
    have h₂ : Real.sqrt 2 * (u * q z).re = (q z).re - (q z).im := by
      simp only [u,Complex.mul_re]
      linear_combination ((q z).re - (q z).im)/2 * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h₃ : Real.sqrt 2 * (conj u * q z).re = (q z).re + (q z).im := by
      simp only [u,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      linear_combination ((q z).re + (q z).im)/2 * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [hi,h₂,h₃,hs]
    ring
  have hi : (∫ z, X z + X (Complex.I • z) + X (u • z) + X (conj u • z) ∂μ) =
      4*c * ∫ z, ‖q z‖ ^ (2*k) ∂μ := by
    simp_rw [hid, integral_const_mul]
  rw [integral_add ((hx.fun_add i₁).fun_add i₂) i₃, integral_add (hx.fun_add i₁) i₂,
    integral_add hx i₁, mp_integral m₁ hx.1, mp_integral m₂ hx.1, mp_integral m₃ hx.1] at hi
  change (∫ z, X z ∂μ) = _
  linarith only [hi]

end Circular

section Bridge

variable {n : ℕ} {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma normalized_moments (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    {q : (Fin n → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (ho : ∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ z, conj (L z) * q z ∂(Measure.pi fun _ : Fin n => γ)) = 0)
    (hn : (∫ z, ‖q z‖ ^ 2 ∂(Measure.pi fun _ : Fin n => γ)) = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 31 / 4 ∧
      (∫ z, ‖q z‖ ^ 4 ∂(Measure.pi fun _ : Fin n => γ)) = 2 + x ^ 2 ∧
      (∫ z, ‖q z‖ ^ 6 ∂(Measure.pi fun _ : Fin n => γ)) ≤ 6 + 9 * x ^ 2 + 50 * x ^ 3 := by
  let μ := (Measure.pi fun _ : Fin n × Bool => gaussianReal 0 1)
  let g := (fun (z : Fin n → ℂ) (p : Fin n × Bool) =>
      Real.sqrt 2 * (if p.2 then (z p.1).re else (z p.1).im))
  obtain ⟨a,f,he⟩ := real_form hq
  let X := fun z : Fin n × Bool → ℝ => (∑ i, a i * z i) +
    ∑ i, ∑ j, ∑ k, f i j k * z i * z j * z k
  have hX : Measurable X := by unfold X; fun_prop
  have e (z) : X (g z) = Real.sqrt 2 * (q z).re := (he z).symm
  have hp : MeasurePreserving g (Measure.pi fun _ : Fin n => γ) μ := complex_real_split hg
  have hor (i) : (∫ z, z i * X z ∂μ) = 0 := by
    rw [← mp_integral hp (f := fun z => z i * X z) (by fun_prop)]
    simp_rw [e]
    exact real_orthogonal hg hq ho i
  let m := fun r : ℕ => ∫ z, X z ^ r ∂μ
  have hm (k : ℕ) (hk : k ≠ 0) (c : ℝ)
      (h : ∀ x y : ℝ, (Real.sqrt 2 * x)^(2*k) + (Real.sqrt 2 * (-y))^(2*k) +
        (x-y)^(2*k) + (x+y)^(2*k) = 4*c * (x^2+y^2)^k) :
      m (2*k) = c * ∫ z, ‖q z‖ ^ (2*k) ∂(Measure.pi fun _ : Fin n => γ) := by
    unfold m
    rw [← mp_integral hp (f := fun z => X z ^ (2*k)) (by fun_prop)]
    simp_rw [e]
    exact circular_moment hg hq k hk c h
  have he₂ : m 2 = 1 := by
    have h := hm 1 (by decide) 1 (by
      intro x y
      simp only [pow_mul,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      ring)
    simpa only [mul_one,hn,one_mul] using h
  have he₄ : m 4 = 3/2 * ∫ z, ‖q z‖ ^ 4 ∂(Measure.pi fun _ : Fin n => γ) := by
    apply hm 2 (by decide) (3/2)
    intro x y
    simp only [pow_mul,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  have he₆ : m 6 = 5/2 * ∫ z, ‖q z‖ ^ 6 ∂(Measure.pi fun _ : Fin n => γ) := by
    apply hm 3 (by decide) (5/2)
    intro x y
    simp only [pow_mul,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  have H : 0 ≤ m 4 - 3 ∧ m 4 - 3 ≤ 90 ∧
      m 6 - 15*m 4 + 30 ≤ 68 * Real.sqrt (m 4 - 3)^3 :=
    real_cumulants a f hor he₂
  rw [he₄,he₆] at H
  exact complex_from_cumulants _ _ H.1 H.2.1 H.2.2

end Bridge

section Moments

/-- A pointwise version of the Cauchy-Schwarz estimate for the first moment. -/
lemma scalar_square (c y : ℝ) :
    (2*c^2) * y ≤ c^2 * (y^2 + 1) + 7/6 * y^6 + 7 * y^4 - 2*c * (y^4 - y^2) := by
  linarith only [sq_nonneg (c*(y-1) - y^2*(y+1)), sq_nonneg (y^2*(y-6))]

lemma scalar_quartic (x : ℝ) :
    7/6 * (6 + 9*x^2 + 50*x^3) + 7 * (2 + x^2) ≤ 25 * (1 + x^2)^2 := by
  linarith only [sq_nonneg (x^2 - 7*x/6 - 1/12), sq_nonneg (x - 35/38)]

lemma first_moment_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hi : Integrable Y μ) (h2 : Integrable (fun z => Y z ^ 2) μ)
    (h4 : Integrable (fun z => Y z ^ 4) μ) (h6 : Integrable (fun z => Y z ^ 6) μ)
    (x : ℝ) (hu : (∫ z, Y z ^ 2 ∂μ) = 1) (hv : (∫ z, Y z ^ 4 ∂μ) = 2 + x ^ 2)
    (hw : (∫ z, Y z ^ 6 ∂μ) ≤ 6 + 9 * x ^ 2 + 50 * x ^ 3) :
    (∫ z, Y z ∂μ) ≤ 49/50 := by
  let c := 25 * (1 + x^2)
  have i1 := (h2.fun_add (integrable_const (1 : ℝ))).const_mul (c^2)
  have i2 := h6.const_mul (7/6)
  have i3 := h4.const_mul 7
  have i4 := (h4.sub' h2).const_mul (2*c)
  have h := integral_mono (hi.const_mul (2*c^2)) (((i1.fun_add i2).fun_add i3).sub' i4)
    (fun z => scalar_square c (Y z))
  rw [integral_sub ((i1.fun_add i2).fun_add i3) i4, integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add h2 (integrable_const _), integral_sub h4 h2, hu, hv] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (1 + x^2)^2 by positivity)
  dsimp [c] at h
  linarith only [h, hw, scalar_quartic x]

variable {γ : Measure ℂ} [IsProbabilityMeasure γ] {n : ℕ}

lemma cubic_bounds (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    {q : (Fin n → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (ho : ∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ z, conj (L z) * q z ∂(Measure.pi fun _ : Fin n => γ)) = 0)
    (σ : ℝ) (hs : 0 ≤ σ) (hsq : (∫ z, ‖q z‖ ^ 2 ∂(Measure.pi fun _ : Fin n => γ)) = σ ^ 2) :
    let μ := (Measure.pi fun _ : Fin n => γ)
    (∫ z, ‖q z‖ ∂μ) ≤ 49/50 * σ ∧
      ∃ x : ℝ, 0 ≤ x ∧ x ≤ 31/4 ∧ (∫ z, ‖q z‖ ^ 4 ∂μ) = (2+x^2) * σ^4 ∧
        (∫ z, ‖q z‖ ^ 6 ∂μ) ≤ (6+9*x^2+50*x^3) * σ^6 := by
  intro μ
  obtain hs0 | hs0 := hs.eq_or_lt
  · subst σ
    have hzero : (fun z => ‖q z‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (mom_pow (cubic_mom hg hq) 2
        (by decide))).mp (by simpa using hsq)
    have hz : (fun z => ‖q z‖) =ᵐ[μ] 0 := by
      filter_upwards [hzero] with z h
      simpa using h
    have hp (k : ℕ) (hk : k ≠ 0) : (∫ z, ‖q z‖ ^ k ∂μ) = 0 := by
      rw [integral_congr_ae (show (fun z => ‖q z‖ ^ k) =ᵐ[μ] 0 by
        filter_upwards [hz] with z h
        change ‖q z‖ = 0 at h
        simp [h, hk])]
      simp
    refine ⟨by simp [integral_congr_ae hz], 0, le_rfl, by norm_num, ?_, ?_⟩
    · simp [hp 4 (by decide)]
    · simp [hp 6 (by decide)]
  let r : (Fin n → ℂ) → ℂ := ((σ : ℂ)⁻¹) • q
  have hr : r ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)} := Submodule.smul_mem _ _ hq
  have hr0 (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) : (∫ z, conj (L z) * r z ∂μ) = 0 := by
    simp only [r, Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (L _)) ((σ : ℂ)⁻¹)]
    rw [integral_const_mul, ho, mul_zero]
  have he (k : ℕ) : (∫ z, ‖q z‖ ^ k ∂μ) = (∫ z, ‖r z‖ ^ k ∂μ) * σ^k := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [r, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_of_nonneg hs, ← mul_pow]
    congr 1
    field_simp
  have hr2 : (∫ z, ‖r z‖ ^ 2 ∂μ) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hs0.ne')
    rw [← he, one_mul]
    exact hsq
  obtain ⟨x,hx,hx',h4,h6⟩ := normalized_moments hg hr hr0 hr2
  have hm := cubic_mom hg hr
  have hb := first_moment_bound (mom_integrable hm).norm (mom_pow hm 2 (by decide))
    (mom_pow hm 4 (by decide)) (mom_pow hm 6 (by decide)) x hr2 h4 h6
  refine ⟨?_, x, hx, hx', (he 4).trans (by rw [h4]), (he 6).le.trans ?_⟩
  · have e := he 1
    simp only [pow_one] at e
    rw [e]
    exact mul_le_mul_of_nonneg_right hb hs
  · exact mul_le_mul_of_nonneg_right h6 (by positivity)

end Moments

section Scalar

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma rot_mean_zero (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (f : ℂ → ℂ) (hf : Measurable f)
    (a : ℂ) (hne : a ≠ 1) (he : ∀ z, f (Complex.I * z) = a * f z) :
    (∫ z, f z ∂γ) = 0 := by
  have hrot : MeasurePreserving (fun z => Complex.I * z) γ γ := by
    refine ⟨by fun_prop, Measure.ext_of_charFun <| funext fun t => ?_⟩
    have hinner (z : ℂ) : ⟪Complex.I * z, t⟫_ℝ = ⟪z, -Complex.I * t⟫_ℝ := by
      rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
        RCLike.inner_apply, map_mul (starRingEnd ℂ), Complex.conj_I]
      congr 1
      ring
    calc
      _ = charFun γ (-Complex.I * t) := by
        rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
        simp_rw [hinner]
      _ = _ := by rw [gauss_fourier hg, gauss_fourier hg, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h := mp_integral hrot hf.aestronglyMeasurable
  simp_rw [he, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (a - 1) * (∫ z, f z ∂γ) = 0 by rw [sub_mul, h, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

lemma H_mom (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (k : ℕ) :
    MemLp (fun z => z * (z * conj z - 2)) (k : ℝ≥0∞) γ :=
  mom_mul (gauss_mom hg) (fun i =>
    (mom_mul (gauss_mom hg) (fun j => (gauss_mom hg j).star) i).sub (memLp_const 2)) k

lemma id_mean (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : (∫ z, z ∂γ) = 0 :=
  rot_mean_zero hg _ measurable_id Complex.I (by intro h; have hi := congrArg Complex.im h; simp at hi) (fun _ => rfl)

lemma sq_mean (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : (∫ z, z ^ 2 ∂γ) = 0 :=
  rot_mean_zero hg _ (by fun_prop) (-1) (by norm_num)
    (fun z => by rw [mul_pow, Complex.I_sq])

lemma H_mean (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : (∫ z, z * (z * conj z - 2) ∂γ) = 0 := by
  apply rot_mean_zero hg _ (by fun_prop) Complex.I (by intro h; have hi := congrArg Complex.im h; simp at hi)
  intro z
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_mul, Complex.norm_I, one_mul, mul_assoc]

end Scalar

section Radial

variable {γ : Measure ℂ}

lemma abs_sq_mean (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) : (∫ z, z * conj z ∂γ) = 1 := by
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
  rw [show (∫ z, ‖z‖ ^ 2 ∂γ) = 1 by simpa using radial_even hg 1, Complex.ofReal_one]

lemma H_variance (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) :
    (∫ z, ‖z * (z * conj z - 2)‖ ^ 2 ∂γ) = 2 := by
  have hp (z : ℂ) : ‖z * (z * conj z - 2)‖ ^ 2 =
      ‖z‖ ^ 6 - 4 * ‖z‖ ^ 4 + 4 * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hp]
  rw [integral_add ((radial_integrable hg 6).sub' ((radial_integrable hg 4).const_mul 4))
      ((radial_integrable hg 2).const_mul 4),
    integral_sub (radial_integrable hg 6) ((radial_integrable hg 4).const_mul 4),
    integral_const_mul, integral_const_mul, radial_even hg 3, radial_even hg 2, radial_even hg 1]
  norm_num [Nat.factorial]

variable [IsProbabilityMeasure γ]

lemma H_ortho (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (a b : ℂ) :
    (∫ z, conj (a*z+b) * (z * (z * conj z - 2)) ∂γ) = 0 := by
  have hp (z : ℂ) : conj (a*z+b) * (z * (z * conj z - 2)) =
      conj a * (↑(‖z‖^4 - 2 * ‖z‖^2 : ℝ) : ℂ) + conj b * (z * (z * conj z - 2)) := by
    have hs : (↑(‖z‖^2 : ℝ) : ℂ) = z * conj z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul, hs, Complex.ofReal_ofNat, map_add, map_mul]
    ring
  have hi := (radial_integrable hg 4).sub' ((radial_integrable hg 2).const_mul 2)
  have hi' : Integrable (fun z => (↑(‖z‖^4 - 2 * ‖z‖^2 : ℝ) : ℂ)) γ := hi.ofReal
  simp_rw [hp]
  rw [integral_add (hi'.const_mul _) ((mom_integrable (H_mom hg)).const_mul _),
    integral_const_mul, integral_const_mul, H_mean hg, integral_complex_ofReal,
    integral_sub (radial_integrable hg 4) ((radial_integrable hg 2).const_mul 2),
    integral_const_mul, radial_even hg 2, radial_even hg 1]
  norm_num [Nat.factorial]

lemma slice_mean (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (u a b c d e : ℂ) :
    (∫ z, u + (z * conj z - 1) * a + z^2 * b + z * c +
        z * (z * conj z - 2) * d + conj z * e ∂γ) = u := by
  have hi := gauss_mom hg
  have hc : ∀ i : ℕ, MemLp (fun z => conj z) (i : ℝ≥0∞) γ := fun i => (hi i).star
  have i1 := ((mom_integrable (mom_mul hi hc)).sub' (integrable_const 1)).mul_const a
  have i2 : Integrable (fun z => z^2 * b) γ := by
    simp only [sq]
    exact (mom_integrable (mom_mul hi hi)).mul_const b
  have i3 := (mom_integrable hi).mul_const c
  have i4 := (mom_integrable (H_mom hg)).mul_const d
  have i5 := (mom_integrable hc).mul_const e
  rw [integral_add (((((integrable_const u).fun_add i1).fun_add i2).fun_add i3).fun_add i4) i5,
    integral_add ((((integrable_const u).fun_add i1).fun_add i2).fun_add i3) i4,
    integral_add (((integrable_const u).fun_add i1).fun_add i2) i3,
    integral_add ((integrable_const u).fun_add i1) i2, integral_add (integrable_const _) i1]
  have hbar : (∫ z, conj z ∂γ) = 0 :=
    (integral_conj (f := fun z : ℂ => z)).trans (by rw [id_mean hg, map_zero])
  simp only [integral_mul_const, integral_sub (mom_integrable (mom_mul hi hc)) (integrable_const _),
    integral_const, probReal_univ, one_smul, id_mean hg, sq_mean hg, H_mean hg,
    abs_sq_mean hg, hbar, sub_self, zero_mul, add_zero]

end Radial

section Rotation

lemma unitary_map {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U x = y := by
  let f := LinearIsometry.toSpanSingleton ℂ E hx
  let g := LinearIsometry.toSpanSingleton ℂ E hy
  let T := g.comp f.equivRange.symm.toLinearIsometry
  refine ⟨T.extend.toLinearIsometryEquiv rfl, ?_⟩
  have hx1 : (f.equivRange 1 : E) = x := by
    change (1 : ℂ) • x = x
    exact one_smul _ _
  change T.extend x = y
  rw [← hx1, T.extend_apply]
  change g (f.equivRange.symm (f.equivRange 1)) = y
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact one_smul ℂ y

variable {n : ℕ}

lemma align_form (a : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ (U : EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+1))) (t : ℝ),
      0 ≤ t ∧ ∀ z, a (U z).ofLp = (t : ℂ) * z 0 := by
  let E := EuclideanSpace ℂ (Fin (n+1))
  let A : E →L[ℂ] ℂ :=
    (a.comp (WithLp.linearEquiv 2 ℂ _).toLinearMap).toContinuousLinearMap
  let y : E := (InnerProductSpace.toDual ℂ E).symm A
  have h (z : EuclideanSpace ℂ (Fin (n+1))) : a z.ofLp = ⟪y, z⟫_ℂ :=
    (InnerProductSpace.toDual_symm_apply (x := z) (y := A)).symm
  by_cases hy : y = 0
  · exact ⟨LinearIsometryEquiv.refl ℂ E, 0, le_rfl, fun z => by rw [h, hy]; simp⟩
  have hn := norm_ne_zero_iff.mpr hy
  let x := EuclideanSpace.single (0 : Fin (n+1)) (1 : ℂ)
  have hx : ‖x‖ = 1 := by simp [x]
  have hu : ‖(‖y‖ : ℂ)⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  obtain ⟨U,hU⟩ := unitary_map hx hu
  have hy' : y = U ((‖y‖ : ℂ) • x) := by
    rw [map_smul, hU, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn)]
  refine ⟨U, ‖y‖, norm_nonneg _, fun z => ?_⟩
  rw [h, show ⟪y, U z⟫_ℂ = ⟪(‖y‖ : ℂ) • x, z⟫_ℂ by
    rw [← U.inner_map_map ((‖y‖ : ℂ) • x) z, ← hy'], inner_smul_left, Complex.conj_ofReal]
  simp [x, EuclideanSpace.inner_single_left]

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma gaussian_split (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (a : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ (R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)) (t : ℝ),
      MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ) ∧
      0 ≤ t ∧ ∀ z w, a (R (z,w)) = (t : ℂ) * z := by
  obtain ⟨U,t,ht,hu⟩ := align_form a
  let V := WithLp.linearEquiv 2 ℂ (Fin (n+1) → ℂ)
  let A := Fin.consLinearEquiv ℂ (fun _ : Fin (n+1) => ℂ)
  let R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ) :=
    A.trans (V.symm.trans (U.toLinearEquiv.trans V))
  have hA : MeasurePreserving A (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ) := by
    have h := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => γ) 0)
    have hEq : ⇑A = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm := by
      funext x
      change @Fin.cons n (fun _ => ℂ) x.1 x.2 = @Fin.insertNth n (fun _ => ℂ) 0 x.1 x.2
      simp
    rw [hEq]
    exact h
  refine ⟨R,t,(gauss_rotation hg U).comp hA,ht,fun z w => ?_⟩
  exact hu (WithLp.toLp 2 (A (z,w)))

lemma split_linear (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) (R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)) :
    ∃ (v : ℂ) (B : (Fin n → ℂ) →ₗ[ℂ] ℂ), ∀ z w, L (R (z,w)) = v * z + B w := by
  refine ⟨L (R (1,0)), (L.comp R.toLinearMap).comp (LinearMap.inr ℂ _ _), fun z w => ?_⟩
  have h : (z,w) = z • ((1,0) : ℂ × (Fin n → ℂ)) + (0,w) := by simp
  rw [h, map_add, map_add, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

end Rotation

section Slice

variable {n : ℕ}

/-- Expanding a cubic about a distinguished coordinate. The two quadratic modes
have linear and conjugate-linear coefficients. The coefficient of H is constant. -/
lemma split_cubic (R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ))
    {q : (Fin (n+1) → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin (n+1) → ℂ) → ℂ |
      ∃ a b c d : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}) :
    ∃ u ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)},
    ∃ (A B : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c e : (Fin n → ℂ) → ℂ) (d : ℂ),
      ∀ z w, q (R (z,w)) =
        u w + (z * conj z - 1) * A w + z^2 * conj (B w) + z * c w +
        z * (z * conj z - 2) * d + conj z * e w := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨f,g,l,m,he⟩ := h
    obtain ⟨f₀,F,hf⟩ := split_linear f R
    obtain ⟨g₀,G,hg⟩ := split_linear g R
    obtain ⟨l₀,L,hl⟩ := split_linear l R
    obtain ⟨m₀,M,hm⟩ := split_linear m R
    let A := conj m₀ • (g₀ • L + l₀ • G)
    let B := conj (g₀*l₀) • M
    let d := g₀*l₀*conj m₀
    let u := (⇑(F + A)) + fun w => G w * L w * conj (M w)
    refine ⟨u, Submodule.add_mem _ (linear_in_cubics _) (product_in_cubics G L M),
      A, B, fun w => f₀ + (g₀ * L w + l₀ * G w) * conj (M w) + 2*d,
      fun w => G w * L w * conj m₀, d, fun z w => ?_⟩
    rw [he,hf,hg,hl,hm]
    simp only [u,A,B,d,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,map_add,map_mul,starRingEnd_self_apply]
    ring
  | zero =>
    refine ⟨0, Submodule.zero_mem _, 0, 0, 0, 0, 0, ?_⟩
    simp
  | add p q _ _ hp hq =>
    obtain ⟨u,hu,A,B,c,e,d,h⟩ := hp
    obtain ⟨u',hu',A',B',c',e',d',h'⟩ := hq
    refine ⟨u+u', Submodule.add_mem _ hu hu', A+A', B+B', c+c', e+e', d+d', fun z w => ?_⟩
    simp only [h,h',Pi.add_apply,LinearMap.add_apply,map_add]
    ring
  | smul r q _ ih =>
    obtain ⟨u,hu,A,B,c,e,d,h⟩ := ih
    refine ⟨r • u, Submodule.smul_mem _ r hu, r • A, conj r • B, r • c, r • e, r*d, fun z w => ?_⟩
    simp only [h, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]
    ring

end Slice

section Fiber

variable {n : ℕ} {γ : Measure ℂ}
variable {R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)}

lemma split_inverse (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ)) :
    MeasurePreserving R.symm (Measure.pi fun _ : Fin (n+1) => γ) (γ.prod (Measure.pi fun _ : Fin n => γ)) :=
  MeasurePreserving.symm R.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv hR

variable [IsProbabilityMeasure γ]

lemma split_fubini {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ))
    {f : (Fin (n+1) → ℂ) → G} (hf : Integrable f (Measure.pi fun _ : Fin (n+1) => γ)) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin (n+1) => γ)) = ∫ w, ∫ z, f (R (z,w)) ∂γ ∂(Measure.pi fun _ : Fin n => γ) := by
  rw [← mp_integral hR hf.1]
  exact integral_prod_symm _ (hR.integrable_comp_of_integrable hf)

lemma split_first (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ)) :
    MeasurePreserving (fun z => (R.symm z).1) (Measure.pi fun _ : Fin (n+1) => γ) γ :=
  measurePreserving_fst.comp (split_inverse hR)

lemma split_last (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ)) :
    MeasurePreserving (fun z => (R.symm z).2) (Measure.pi fun _ : Fin (n+1) => γ) (Measure.pi fun _ : Fin n => γ) :=
  measurePreserving_snd.comp (split_inverse hR)

lemma gauss_pairing {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ :=
  hf.star.integrable_mul hg

lemma fiber_pairing (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ))
    {q : (Fin (n+1) → ℂ) → ℂ} (hq : MemLp q 2 (Measure.pi fun _ : Fin (n+1) => γ))
    {u : (Fin n → ℂ) → ℂ} (hu : ∀ w, (∫ z, q (R (z,w)) ∂γ) = u w)
    {a : (Fin n → ℂ) → ℂ} (ha : MemLp a 2 (Measure.pi fun _ : Fin n => γ)) :
    (∫ y, conj (a (R.symm y).2) * q y ∂(Measure.pi fun _ : Fin (n+1) => γ)) =
    ∫ w, conj (a w) * u w ∂(Measure.pi fun _ : Fin n => γ) := by
  have hm : Integrable (fun y => conj (a (R.symm y).2) * q y) (Measure.pi fun _ : Fin (n+1) => γ) :=
    gauss_pairing (ha.comp_measurePreserving (split_last hR)) hq
  rw [split_fubini hR hm]
  simp_rw [LinearEquiv.symm_apply_apply, integral_const_mul, hu]

lemma residual_estimate (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ))
    {q : (Fin (n+1) → ℂ) → ℂ} (hq : MemLp q 2 (Measure.pi fun _ : Fin (n+1) => γ))
    {u : (Fin n → ℂ) → ℂ} (hu : ∀ w, (∫ z, q (R (z,w)) ∂γ) = u w)
    (hu2 : MemLp u 2 (Measure.pi fun _ : Fin n => γ))
    (ho : ∀ L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * q y ∂(Measure.pi fun _ : Fin (n+1) => γ)) = 0) :
    (∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, MemLp (⇑L) 2 (Measure.pi fun _ : Fin n => γ) →
      (∫ w, conj (L w) * u w ∂(Measure.pi fun _ : Fin n => γ)) = 0) ∧
    ‖hu2.toLp u‖ ≤ ‖hq.toLp q‖ := by
  constructor
  · intro L hL
    rw [← fiber_pairing hR hq hu hL]
    exact ho ((L.comp (LinearMap.snd ℂ ℂ _)).comp R.symm.toLinearMap)
  · let f : (Fin (n+1) → ℂ) → ℂ := fun y => u (R.symm y).2
    have hf : MemLp f 2 (Measure.pi fun _ : Fin (n+1) => γ) := hu2.comp_measurePreserving (split_last hR)
    let F := hf.toLp f
    let Q := hq.toLp q
    have hne : ‖F‖ ^ 2 = ‖hu2.toLp u‖ ^ 2 := by
      rw [l2_sq hf.coeFn_toLp, l2_sq hu2.coeFn_toLp]
      exact mp_integral (split_last hR) (l2_integrable_sq hu2.coeFn_toLp).1
    have hp : ⟪F,Q⟫_ℂ = (‖hu2.toLp u‖ : ℂ) ^ 2 := by
      have h' : ⟪hu2.toLp u, hu2.toLp u⟫_ℂ = (‖hu2.toLp u‖ : ℂ)^2 :=
        inner_self_eq_norm_sq_to_K _
      rw [l2_inner hf.coeFn_toLp hq.coeFn_toLp, ← h', l2_inner hu2.coeFn_toLp hu2.coeFn_toLp]
      exact fiber_pairing hR hq hu hu2
    have hsq := sq_nonneg ‖F-Q‖
    rw [norm_sub_sq (𝕜 := ℂ), hne, hp, ← Complex.ofReal_pow] at hsq
    change 0 ≤ ‖hu2.toLp u‖ ^ 2 - 2 * ‖hu2.toLp u‖ ^ 2 + ‖Q‖ ^ 2 at hsq
    change ‖hu2.toLp u‖ ≤ ‖Q‖
    nlinarith [norm_nonneg Q, norm_nonneg (hu2.toLp u)]

lemma H_direction (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ)) :
    let Z := (LinearMap.fst ℂ ℂ (Fin n → ℂ)).comp R.symm.toLinearMap
    let H := fun y => Z y * (Z y * conj (Z y) - 2)
    H ∈ Submodule.span ℂ {p : (Fin (n+1) → ℂ) → ℂ |
      ∃ a b c d : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)} ∧
    (∀ L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * H y ∂(Measure.pi fun _ : Fin (n+1) => γ)) = 0) ∧
    (∫ y, ‖H y‖ ^ 2 ∂(Measure.pi fun _ : Fin (n+1) => γ)) = 2 := by
  intro Z H
  have hH : H ∈ Submodule.span ℂ {p : (Fin (n+1) → ℂ) → ℂ |
      ∃ a b c d : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)} := by
    refine Submodule.subset_span ⟨(-2 : ℂ) • Z, Z,Z,Z,fun z => ?_⟩
    simp only [H, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨hH, ?_, ?_⟩
  · intro L
    obtain ⟨v,B,hB⟩ := split_linear L R
    rw [split_fubini hR (gauss_pairing (mom_sq (linear_mom hg L)) (mom_sq (cubic_mom hg hH)))]
    have hZ (z w) : Z (R (z,w)) = z := by
      change (R.symm (R (z,w))).1 = z
      rw [LinearEquiv.symm_apply_apply]
    simp_rw [hB, H, hZ, H_ortho hg, integral_zero]
  · exact (mp_integral (split_first hR) (mom_pow (H_mom hg) 2 (by decide)).1).trans (H_variance hg)

end Fiber

/- The lower envelope needed by the game is obtained by choosing among the nine
linear coefficients in the lower bound certificate. The internal endpoints may
be rounded to five decimal places. -/
set_option maxHeartbeats 1200000 in
lemma price_profile {t : ℝ} (ht : 297/5000 ≤ t) (ht' : t ≤ 9/10) :
    ∃ l C : ℝ, (l,C) ∈
    [(121848821/10^9,725232/10^6), (232185104/10^9,763066/10^6), (333426881/10^9,819956/10^6),
     (492185281/10^9,949376/10^6), (610085330/10^9,1082902/10^6), (697084166/10^9,1197266/10^6),
     (782190305/10^9,1325155/10^6), (833308193/10^9,1408200/10^6), (884543194/10^9,1495850/10^6)] ∧
    t^2 - 2*l*t + C ≤ 714285/1000000 := by
  by_cases h1 : t ≤ 16057/10^5
  · refine ⟨121848821/10^9, 725232/10^6, ?_, ?_⟩
    · exact List.Mem.head _
    · linarith only [ht, h1, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h1)]
  replace h1 := le_of_not_ge h1
  by_cases h2 : t ≤ 27787/10^5
  · refine ⟨232185104/10^9, 763066/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h1, h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  replace h2 := le_of_not_ge h2
  by_cases h3 : t ≤ 40760/10^5
  · refine ⟨333426881/10^9, 819956/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h2, h3, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]
  replace h3 := le_of_not_ge h3
  by_cases h4 : t ≤ 56984/10^5
  · refine ⟨492185281/10^9, 949376/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h3, h4, mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]
  replace h4 := le_of_not_ge h4
  by_cases h5 : t ≤ 66997/10^5
  · refine ⟨610085330/10^9, 1082902/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h4, h5, mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h5)]
  replace h5 := le_of_not_ge h5
  by_cases h6 : t ≤ 75135/10^5
  · refine ⟨697084166/10^9, 1197266/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h5, h6, mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]
  replace h6 := le_of_not_ge h6
  by_cases h7 : t ≤ 81201/10^5
  · refine ⟨782190305/10^9, 1325155/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h6, h7, mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr h7)]
  replace h7 := le_of_not_ge h7
  by_cases h8 : t ≤ 85537/10^5
  · refine ⟨833308193/10^9, 1408200/10^6, ?_, ?_⟩
    · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · linarith only [h7, h8, mul_nonneg (sub_nonneg.mpr h7) (sub_nonneg.mpr h8)]
  replace h8 := le_of_not_ge h8
  refine ⟨884543194/10^9, 1495850/10^6, ?_, ?_⟩
  · repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · linarith only [h8, ht', mul_nonneg (sub_nonneg.mpr h8) (sub_nonneg.mpr ht')]

section Price

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integrated_polynomial {u : Ω → ℂ} (hu : ∀ k : ℕ, MemLp u (k : ℝ≥0∞) μ)
    (σ x p₀ p₁ p₂ p₄ p₆ : ℝ) (hp₁ : 0 ≤ p₁) (hp₆ : 0 ≤ p₆)
    (h1 : (∫ w, ‖u w‖ ∂μ) ≤ 49/50 * σ) (h2 : (∫ w, ‖u w‖ ^ 2 ∂μ) = σ^2)
    (h4 : (∫ w, ‖u w‖ ^ 4 ∂μ) = (2+x^2)*σ^4)
    (h6 : (∫ w, ‖u w‖ ^ 6 ∂μ) ≤ (6+9*x^2+50*x^3)*σ^6)
    {f : Ω → ℝ} (hf : Integrable f μ)
    (hb : ∀ w, f w ≤ p₀ + p₁*‖u w‖ + p₂*‖u w‖^2 + p₄*‖u w‖^4 + p₆*‖u w‖^6) :
    (∫ w, f w ∂μ) ≤ p₀ + p₁*(49/50*σ) + p₂*σ^2 + p₄*((2+x^2)*σ^4) +
      p₆*((6+9*x^2+50*x^3)*σ^6) := by
  have i1 := (mom_integrable hu).norm.const_mul p₁
  have i2 := (mom_pow hu 2 (by decide)).const_mul p₂
  have i4 := (mom_pow hu 4 (by decide)).const_mul p₄
  have i6 := (mom_pow hu 6 (by decide)).const_mul p₆
  have i0 := integrable_const (μ := μ) p₀
  refine (integral_mono hf ((((i0.fun_add i1).fun_add i2).fun_add i4).fun_add i6) hb).trans ?_
  rw [integral_add (((i0.fun_add i1).fun_add i2).fun_add i4) i6,
    integral_add ((i0.fun_add i1).fun_add i2) i4, integral_add (i0.fun_add i1) i2,
    integral_add i0 i1, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h2, h4]
  linarith only [mul_le_mul_of_nonneg_left h1 hp₁, mul_le_mul_of_nonneg_left h6 hp₆]

lemma integrable_cost {L W S q J : Ω → ℂ}
    (hl : MemLp L 2 μ) (hw : MemLp W 2 μ) (hs : MemLp S 2 μ)
    (hq : MemLp q 2 μ) (hj : MemLp J 2 μ) :
    Integrable (fun y => ‖L y + W y‖ + ‖L y - W y‖ + ‖S y‖^2 - (37/50 : ℝ)*‖q y‖^2 -
        (conj (q y) * J y).re) μ := by
  have hi : Integrable (fun y => ‖L y + W y‖) μ :=
    (hl.add hw).norm.integrable (by norm_num)
  have hi' : Integrable (fun y => ‖L y - W y‖) μ :=
    (hl.sub hw).norm.integrable (by norm_num)
  exact (((hi.fun_add hi').fun_add hs.norm.integrable_sq).sub'
    (hq.norm.integrable_sq.const_mul _)).sub' (gauss_pairing hq hj).re

section Cubature

/-- Matching a finite family of integrals needs only signed weights.
The average belongs to the closed finite-dimensional span of the vectors
of point evaluations. -/
lemma signed_cubature {J : Type} [Fintype J] {ν : Measure ℂ} [IsFiniteMeasure ν]
    (F : ℂ → J → ℂ) (hf : ∀ i, Integrable (fun z => F z i) ν) :
    ∃ w : ℂ →₀ ℝ, ∀ i, (∑ z ∈ w.support, w z * F z i) = ∫ z, F z i ∂ν := by
  let S := Submodule.span ℝ (Set.range F)
  have hm : (∫ z, F z ∂ν) ∈ S := by
    by_cases hν : ν = 0
    · rw [hν,integral_zero_measure]
      exact S.zero_mem
    let _ : NeZero ν := ⟨hν⟩
    have hav := S.convex.average_mem S.closed_of_finiteDimensional
      (Eventually.of_forall fun z => Submodule.subset_span (Set.mem_range_self (f := F) z))
      (integrable_pi_iff.mpr hf)
    rw [← measure_smul_average]
    exact S.smul_mem _ hav
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨w,fun i => ?_⟩
  rw [← eval_integral hf i, ← hw]
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]

lemma match_cell {γ ν : Measure ℂ} [IsProbabilityMeasure γ] (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))) (hν : ν ≤ γ)
    (B : ℂ → ℝ) (hB : Integrable B γ) :
    ∃ w : ℂ →₀ ℝ,
      (∀ a b : ℕ, a+b ≤ 6 → (∑ z ∈ w.support, w z * z ^ a * conj z ^ b) =
        ∫ z, z^a * conj z^b ∂ν) ∧
      (∑ z ∈ w.support, w z * B z) = ∫ z, B z ∂ν := by
  let _ : IsFiniteMeasure ν := ⟨(hν Set.univ).trans_lt (measure_lt_top _ _)⟩
  let F := fun (z : ℂ) (j : Option (Fin 7 × Fin 7)) =>
    Option.elim j (B z : ℂ) (fun p => z^p.1.val * conj z^p.2.val)
  have hf : ∀ j, Integrable (fun z => F z j) ν := by
    intro j
    apply Integrable.mono_measure _ hν
    cases j with
    | none => exact hB.ofReal
    | some p =>
      change Integrable (fun z : ℂ => z^p.1.val * conj z^p.2.val) γ
      rw [← integrable_norm_iff (by fun_prop)]
      simp only [norm_mul, norm_pow, RCLike.norm_conj, ← pow_add]
      exact radial_integrable hg _
  obtain ⟨w,hw⟩ := signed_cubature F hf
  refine ⟨w, ?_, ?_⟩
  · intro a b h
    simpa only [F,Option.elim_some,mul_assoc] using
      hw (some (⟨a,by omega⟩,⟨b,by omega⟩))
  · have h := hw none
    simp only [F,Option.elim_none,integral_complex_ofReal] at h
    exact_mod_cast h

end Cubature

section PriceIntegrals

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma price_cost_integrable {L W S q J : ℂ → ℂ} (P Q : ℝ)
    (hl : MemLp L 2 γ) (hw : MemLp W 2 γ) (hs : MemLp S 2 γ)
    (hq : MemLp q 2 γ) (hj : MemLp J 2 γ) :
    Integrable (fun z => (P + ‖L z+W z‖^2/P + Q + ‖L z-W z‖^2/Q)/2 +
      ‖S z‖^2 - (37/50 : ℝ)*‖q z‖^2 - (conj (q z)*J z).re) γ := by
  have hp : Integrable (fun z => ‖L z + W z‖ ^ 2 / P) γ :=
    (hl.add hw).norm.integrable_sq.div_const P
  have hm : Integrable (fun z => ‖L z - W z‖ ^ 2 / Q) γ :=
    (hl.sub hw).norm.integrable_sq.div_const Q
  have hf := (((integrable_const P).fun_add hp).fun_add (integrable_const Q)).fun_add hm
  exact (((hf.div_const 2).fun_add hs.norm.integrable_sq).sub'
    (hq.norm.integrable_sq.const_mul _)).sub' (gauss_pairing hq hj).re

lemma price_modes (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (l β : ℝ) (r s v j k m u a b c d e : ℂ) :
    let ε := (37 / 50 : ℝ)
    let H := fun z : ℂ => z * (z * conj z - 2)
    let L := fun z : ℂ => l*z + β*H z
    let q := fun z : ℂ => u + (z*conj z-1)*a + z^2*b + z*c + H z*d + conj z*e
    let S := fun z : ℂ => r*a + s*conj b + v*z*d
    let J := fun z : ℂ => j*a + k*conj b + m*z*d
    let W := fun z : ℂ => ε*q z-S z
    MemLp L 2 γ ∧ MemLp W 2 γ ∧ MemLp S 2 γ ∧ MemLp q 2 γ ∧ MemLp J 2 γ := by
  intro ε H L q S J W
  have hz := gauss_mom hg
  have hz2 := mom_sq hz
  have hr := mom_mul hz (fun n => (hz n).star)
  have hh : MemLp H 2 γ := mom_sq (mom_mul hz (fun n => (hr n).sub (memLp_const (2 : ℂ))))
  have hb : MemLp (fun z : ℂ => z^2) 2 γ := by
    simp only [sq]
    exact mom_sq (mom_mul hz hz)
  have hS : MemLp S 2 γ :=
    (memLp_const (r*a+s*conj b)).add ((hz2.const_mul v).mul_const d)
  have hq : MemLp q 2 γ :=
    (((((memLp_const u).add (((mom_sq hr).sub (memLp_const (1 : ℂ))).mul_const a)).add
      (hb.mul_const b)).add (hz2.mul_const c)).add (hh.mul_const d)).add (hz2.star.mul_const e)
  exact ⟨(hz2.const_mul (l : ℂ)).add (hh.const_mul (β : ℂ)),
    (hq.const_mul (ε : ℂ)).sub hS,hS,hq,
    (memLp_const (j*a+k*conj b)).add ((hz2.const_mul m).mul_const d)⟩

lemma price_square_bound (t p : ℝ) (hp : 0 < p) : 2*t ≤ p + t^2/p := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  nlinarith [sq_nonneg (p-t)]

end PriceIntegrals

section PriceMatrix

/-- The six monomials have bidegrees 00, 11, 20, 10, 21, 01.
A sesquilinear pairing uses moments of total degree at most six. -/
lemma cell_gram (M : ℕ → ℕ → ℂ) (w : ℂ →₀ ℝ)
    (hm : ∀ a b : ℕ, a+b ≤ 6 →
      (∑ z ∈ w.support, w z * z ^ a * conj z ^ b) = M a b)
    (D : Fin 6 → ℕ × ℕ) (hd : ∀ j, (D j).1 + (D j).2 ≤ 3)
    (A B : Fin 6 → ℂ) :
    let E := fun (V : Fin 6 → ℂ) (z : ℂ) =>
      ∑ j, V j * z^(D j).1 * conj z^(D j).2
    (∑ j, ∑ k, conj (A j)*B k*M ((D j).2+(D k).1) ((D j).1+(D k).2)).re =
      ∑ z ∈ w.support, w z * (conj (E A z) * E B z).re := by
  intro E
  have h : (∑ z ∈ w.support, (w z : ℂ) * (conj (E A z) * E B z)) =
      ∑ j, ∑ k, conj (A j)*B k*M ((D j).2+(D k).1) ((D j).1+(D k).2) := by
    simp only [E,map_sum,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hm _ _ (by have := hd j; have := hd k; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [map_mul, map_pow, starRingEnd_self_apply, pow_add]
    ring
  simpa only [Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re h.symm

set_option maxHeartbeats 2000000 in
lemma cell_cost (M : ℕ → ℕ → ℂ) (w : ℂ →₀ ℝ)
    (hm : ∀ a b : ℕ, a+b ≤ 6 →
      (∑ z ∈ w.support, w z * z ^ a * conj z ^ b) = M a b)
    (ε P Q l β : ℝ) (r s v j k m u a b c d e : ℂ) :
    let D : Fin 6 → ℕ × ℕ := ![(0,0),(1,1),(2,0),(1,0),(2,1),(0,1)]
    let G := fun (A B : Fin 6 → ℂ) =>
      (∑ j, ∑ k, conj (A j)*B k*M ((D j).2+(D k).1) ((D j).1+(D k).2)).re
    let Z : Fin 6 → ℂ := ![0,0,0,l-2*β,β,0]
    let Y := ![u-a,a,b,c-2*d,d,e]
    let T := ![r*a+s*conj b,0,0,v*d,0,0]
    let K := ![j*a+k*conj b,0,0,m*d,0,0]
    let V := ε • Y - T
    let H := fun z : ℂ => z * (z * conj z - 2)
    let L := fun z : ℂ => l*z + β*H z
    let q := fun z : ℂ => u + (z*conj z-1)*a + z^2*b + z*c + H z*d + conj z*e
    let S := fun z : ℂ => r*a + s*conj b + v*z*d
    let J := fun z : ℂ => j*a + k*conj b + m*z*d
    let W := fun z : ℂ => ε*q z-S z
    (∑ z ∈ w.support, w z * ((P + ‖L z+W z‖^2/P + Q + ‖L z-W z‖^2/Q)/2 +
        ‖S z‖^2 - ε*‖q z‖^2 - (conj (q z)*J z).re)) =
      ((P+Q)*(M 0 0).re + G (Z+V) (Z+V)/P + G (Z-V) (Z-V)/Q)/2 +
        G T T - ε*G Y Y - G Y K := by
  intro D G Z Y T K V H L q S J W
  let E := fun (A : Fin 6 → ℂ) (z : ℂ) => ∑ j, A j * z^(D j).1 * conj z^(D j).2
  have hd (t) : (D t).1 + (D t).2 ≤ 3 := by fin_cases t <;> decide
  have hg (A B) : G A B = ∑ z ∈ w.support, w z * (conj (E A z) * E B z).re :=
    cell_gram M w hm D hd A B
  have hn (A) : G A A = ∑ z ∈ w.support, w z * ‖E A z‖^2 := by
    simp only [hg, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h0 : (M 0 0).re = ∑ z ∈ w.support, w z := by
    rw [← hm _ _ (by decide)]
    simp [Complex.re_sum]
  have hZ (z) : E Z z = L z := by
    simp [E,Z,D,Fin.sum_univ_succ,L,H]
    ring
  have hY (z) : E Y z = q z := by
    simp [E,Y,D,Fin.sum_univ_succ,q,H]
    ring
  have hT (z) : E T z = S z := by
    simp [E,T,D,Fin.sum_univ_succ,S]
    ring
  have hK (z) : E K z = J z := by
    simp [E,K,D,Fin.sum_univ_succ,J]
    ring
  have hV (z) : E V z = W z := by
    unfold W
    rw [← hY, ← hT]
    simp only [E,V,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,sub_mul,
      Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  have hplus (z) : E (Z+V) z = L z + W z := by
    rw [← hZ, ← hV]
    simp only [E,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have hminus (z) : E (Z-V) z = L z - W z := by
    rw [← hZ, ← hV]
    simp only [E,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [h0,hn,hn,hn,hn,hg]
  simp only [hplus,hminus,hT,hY,hK,Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

end PriceMatrix

section RotatePrice

variable {γ : Measure ℂ} [IsProbabilityMeasure γ]

lemma single_rotation (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ => u*z) γ γ := by
  refine ⟨by fun_prop, Measure.ext_of_charFun <| funext fun t => ?_⟩
  have hinner (z : ℂ) : ⟪u*z, t⟫_ℝ = ⟪z, conj u * t⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.inner_apply, map_mul (starRingEnd ℂ)]
    congr 1
    ring
  calc
    _ = charFun γ (conj u * t) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      simp_rw [hinner]
    _ = _ := by rw [gauss_fourier hg, gauss_fourier hg, norm_mul, Complex.norm_conj, hu, one_mul]

set_option maxHeartbeats 1200000 in
lemma real_residual (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (ε l β : ℝ) (r s v j k m u : ℂ) (C : ℝ) :
    let H := fun z : ℂ => z * (z * conj z - 2)
    let L := fun z : ℂ => l*z + β*H z
    let q := fun (u a b c d e z : ℂ) =>
      u + (z*conj z-1)*a + z^2*b + z*c + H z*d + conj z*e
    let S := fun (a b d z : ℂ) => r*a + s*conj b + v*z*d
    let J := fun (a b d z : ℂ) => j*a + k*conj b + m*z*d
    let W := fun (u a b c d e z : ℂ) => ε*q u a b c d e z-S a b d z
    let F := fun (u a b c d e z : ℂ) =>
      ‖L z+W u a b c d e z‖+‖L z-W u a b c d e z‖+‖S a b d z‖^2-
        ε*‖q u a b c d e z‖^2-(conj (q u a b c d e z)*J a b d z).re
    (∀ a b c d e, (∫ z, F ‖u‖ a b c d e z ∂γ) ≤ C) →
      ∀ a b c d e, (∫ z, F u a b c d e z ∂γ) ≤ C := by
  intro H L q S J W F ht a b c d e
  obtain ⟨ρ,hρ,hu⟩ : ∃ ρ : ℂ, ‖ρ‖ = 1 ∧ u = ρ * (‖u‖ : ℂ) := by
    by_cases h : u = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h
    exact ⟨u / (‖u‖ : ℂ), by simp [hn], (div_mul_cancel₀ u (show (‖u‖ : ℂ) ≠ 0 by exact_mod_cast hn)).symm⟩
  have hρ' : ρ * conj ρ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hρ]
    norm_num
  have hi (z) : H (ρ*z) = ρ*H z := by
    unfold H
    rw [map_mul,mul_mul_mul_comm ρ z (conj ρ) (conj z),hρ',one_mul,mul_assoc]
  have hL (z) : L (ρ*z) = ρ*L z := by unfold L; rw [hi]; ring
  have hq (z) : q u a b c d e (ρ*z) =
      ρ * q ‖u‖ (conj ρ*a) (ρ*b) c d (conj ρ^2*e) z := by
    unfold q
    rw [hi,map_mul,mul_mul_mul_comm ρ z (conj ρ) (conj z),hρ',one_mul]
    linear_combination hu - ((z*conj z-1)*a + conj ρ*conj z*e)*hρ'
  have hS (z) : S a b d (ρ*z) = ρ*S (conj ρ*a) (ρ*b) d z := by
    unfold S
    rw [map_mul (starRingEnd ℂ) ρ b]
    linear_combination -(r*a+s*conj b)*hρ'
  have hJ (z) : J a b d (ρ*z) = ρ*J (conj ρ*a) (ρ*b) d z := by
    unfold J
    rw [map_mul (starRingEnd ℂ) ρ b]
    linear_combination -(j*a+k*conj b)*hρ'
  have hW (z) : W u a b c d e (ρ*z) =
      ρ*W ‖u‖ (conj ρ*a) (ρ*b) c d (conj ρ^2*e) z := by
    unfold W
    rw [hq,hS]
    ring
  have he (z) : F u a b c d e (ρ*z) =
      F ‖u‖ (conj ρ*a) (ρ*b) c d (conj ρ^2*e) z := by
    unfold F
    rw [hL,hW,hS,hq,hJ,← mul_add,← mul_sub,map_mul (starRingEnd ℂ) ρ,
      mul_mul_mul_comm (conj ρ) _ ρ, mul_comm (conj ρ) ρ,hρ',one_mul]
    simp only [norm_mul,hρ,one_mul]
  have hmeas : AEStronglyMeasurable (F u a b c d e) γ := by
    unfold F L W q S H J
    fun_prop
  rw [← mp_integral (single_rotation hg ρ hρ) hmeas]
  simp_rw [he]
  exact ht _ _ _ _ _

end RotatePrice

lemma angular_cell (p q : ℝ) (hp : p ≤ q) (a b : ℕ) :
    (∫ θ in Set.Ico p q, Complex.exp (θ*Complex.I)^a *
      conj (Complex.exp (θ*Complex.I))^b) =
    let κ := ((a:ℂ)-b)*Complex.I
    if κ = 0 then ((q-p:ℝ) : ℂ) else
      (Complex.exp (κ*q)-Complex.exp (κ*p))/κ := by
  let κ := ((a:ℂ)-b)*Complex.I
  change _ = if κ = 0 then ((q-p:ℝ) : ℂ) else (Complex.exp (κ*q)-Complex.exp (κ*p))/κ
  have h (θ : ℝ) : Complex.exp (θ*Complex.I)^a * conj (Complex.exp (θ*Complex.I))^b =
      Complex.exp (κ * θ) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold κ
    congr 1
    ring
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
  simp_rw [h]
  split_ifs with hk
  · simp [hk,intervalIntegral.integral_const,Complex.real_smul]
  · exact integral_exp_mul_complex hk

set_option maxHeartbeats 1200000 in
lemma price_from_quadrature (h1 : H1) (h2 : H2) :
  let γ := (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))
  let ε := (37 / 50 : ℝ)
  ∀ l C : ℝ, (l,C) ∈
    [(121848821/10^9,725232/10^6), (232185104/10^9,763066/10^6), (333426881/10^9,819956/10^6),
     (492185281/10^9,949376/10^6), (610085330/10^9,1082902/10^6), (697084166/10^9,1197266/10^6),
     (782190305/10^9,1325155/10^6), (833308193/10^9,1408200/10^6), (884543194/10^9,1495850/10^6)] →
  ∀ σ x : ℝ, 0 ≤ σ → σ ≤ 49/50 → 0 ≤ x → x ≤ 31/4 →
    ∃ (β p₀ p₁ p₂ p₄ p₆ : ℝ) (r s v j k m : ℂ),
      0 ≤ p₁ ∧ 0 ≤ p₆ ∧
      2*β^2/ε +
        (p₀ + p₁*(49/50*σ) + p₂*σ^2 + p₄*((2+x^2)*σ^4) +
         p₆*((6+9*x^2+50*x^3)*σ^6)) ≤ C ∧
      ∀ u a b c d e : ℂ,
        let H := fun z : ℂ => z * (z * conj z - 2)
        let L := fun z : ℂ => l * z + β * H z
        let q := fun z : ℂ =>
          u + (z * conj z - 1) * a + z^2 * b + z * c + H z * d + conj z * e
        let S := fun z : ℂ => r * a + s * conj b + v * z * d
        let J := fun z : ℂ => j * a + k * conj b + m * z * d
        let W := fun z : ℂ => ε * q z - S z
        (∫ z, ‖L z + W z‖ + ‖L z - W z‖ + ‖S z‖^2 - ε*‖q z‖^2 -
          (conj (q z) * J z).re ∂γ) ≤
          p₀ + p₁*‖u‖ + p₂*‖u‖^2 + p₄*‖u‖^4 + p₆*‖u‖^6 := by
  intro γ ε l C hl σ x hs hs' hx hx'
  obtain ⟨β,p₀,p₁,p₂,p₄,p₆,r,s,v,j,k,m,hp₁,hp₆,hbound,hweight⟩ :=
    h2 l C hl σ x hs hs' hx hx'
  refine ⟨β,p₀,p₁,p₂,p₄,p₆,r,s,v,j,k,m,hp₁,hp₆,hbound,?_⟩
  intro u
  let _ : IsProbabilityMeasure γ := gauss_probability rfl
  refine real_residual (γ := γ) rfl ε l β r s v j k m u
    (p₀ + p₁*‖u‖ + p₂*‖u‖^2 + p₄*‖u‖^4 + p₆*‖u‖^6) ?_
  intro a b c d e
  obtain ⟨N,M,h,hM,hh,P,Q,hP,hQ,hcert⟩ := hweight ‖u‖ (norm_nonneg _)
  obtain ⟨μ,hμ,hadd,hmom⟩ := h1 N M h hM hh
  let I := Fin (N+1) × Fin M
  let H := fun z : ℂ => z * (z * conj z - 2)
  let L := fun z : ℂ => l*z + β*H z
  let q := fun z : ℂ => (‖u‖ : ℂ) + (z*conj z-1)*a + z^2*b + z*c + H z*d + conj z*e
  let S := fun z : ℂ => r*a + s*conj b + v*z*d
  let J := fun z : ℂ => j*a + k*conj b + m*z*d
  let W := fun z : ℂ => ε*q z-S z
  let B := fun (i : I) (z : ℂ) => (P i + ‖L z+W z‖^2/P i + Q i + ‖L z-W z‖^2/Q i)/2 +
    ‖S z‖^2 - ε*‖q z‖^2 - (conj (q z)*J z).re
  obtain ⟨hl',hw',hs'',hq',hj'⟩ := price_modes (γ := γ) rfl l β r s v j k m ‖u‖ a b c d e
  have hB (i : I) : Integrable (B i) γ :=
    price_cost_integrable (P i) (Q i) hl' hw' hs'' hq' hj'
  choose w hm hw using fun i : I => match_cell (γ := γ) rfl (hμ i) (B i) (hB i)
  have hh' := hcert a b c d e
  have hi := integrable_cost hl' hw' hs'' hq' hj'
  rw [hadd _ hi]
  refine le_trans ?_ hh'
  refine Finset.sum_le_sum fun i _ => ?_
  refine (integral_mono (hi.mono_measure (hμ i)) ((hB i).mono_measure (hμ i)) ?_).trans ?_
  · intro z
    change ‖L z+W z‖+‖L z-W z‖+‖S z‖^2-ε*‖q z‖^2-(conj (q z)*J z).re ≤ B i z
    unfold B
    linarith only [price_square_bound ‖L z+W z‖ (P i) (hP i),price_square_bound ‖L z-W z‖ (Q i) (hQ i)]
  rw [← hw i]
  let R := if i.1.val = N then Set.Ici (i.1.val*h) else Set.Ico (i.1.val*h) ((i.1.val+1)*h)
  let t := 2*Real.pi/M
  let M₀ := fun (a b : ℕ) =>
    let p := -Real.pi+i.2.val*t
    let q := -Real.pi+(i.2.val+1)*t
    let κ := ((a:ℂ)-b)*Complex.I
    ((∫ r in R, r^(a+b+1)*Real.exp (-r^2)/Real.pi) : ℝ) *
      (if κ = 0 then ((q-p:ℝ) : ℂ) else (Complex.exp (κ*q)-Complex.exp (κ*p))/κ)
  have hc (a b : ℕ) (hab : a+b ≤ 6) :
      (∑ z ∈ (w i).support, w i z * z^a * conj z^b) = M₀ a b := by
    refine ((hm i a b hab).trans (hmom i a b hab)).trans ?_
    have hθ : -Real.pi+i.2.val*t ≤ -Real.pi+(i.2.val+1)*t := by
      have ht : 0 < t := by unfold t; positivity
      linarith
    exact congrArg (fun x : ℂ => (((∫ r in R, r^(a+b+1)*Real.exp (-r^2)/Real.pi) : ℝ) : ℂ) * x)
      (angular_cell _ _ hθ a b)
  exact (cell_cost M₀ (w i) hc
    ε (P i) (Q i) l β r s v j k m ‖u‖ a b c d e).le

variable {n : ℕ} {γ : Measure ℂ} [IsProbabilityMeasure γ]
variable {R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)}

lemma correction (R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)) (A B : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (r s v d : ℂ) :
    ∃ S : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z w,
      S (R (z,w)) = r * A w + s * B w + v * z * d := by
  let C : (ℂ × (Fin n → ℂ)) →ₗ[ℂ] ℂ :=
    (r • A + s • B).comp (LinearMap.snd ℂ _ _) + (v*d) • LinearMap.fst ℂ _ _
  refine ⟨C.comp R.symm.toLinearMap, fun z w => ?_⟩
  change C (R.symm (R (z,w))) = _
  rw [LinearEquiv.symm_apply_apply]
  change r * A w + s * B w + (v*d)*z = _
  ring

set_option maxHeartbeats 800000 in
lemma lifted_price (h1 : H1) (h2 : H2) (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (hR : MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ))
    {q : (Fin (n+1) → ℂ) → ℂ} (hq : q ∈ Submodule.span ℂ {p : (Fin (n+1) → ℂ) → ℂ |
      ∃ a b c d : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)})
    (ho : ∀ L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * q y ∂(Measure.pi fun _ : Fin (n+1) => γ)) = 0)
    (hsmall : (∫ y, ‖q y‖ ^ 2 ∂(Measure.pi fun _ : Fin (n+1) => γ)) ≤ (49/50 : ℝ)^2)
    (t : ℝ) (ht : 297/5000 ≤ t) (ht' : t ≤ 9/10) :
    let Z := (LinearMap.fst ℂ ℂ (Fin n → ℂ)).comp R.symm.toLinearMap
    let H := fun y => Z y * (Z y * conj (Z y) - 2)
    ∃ (l β : ℝ) (S J : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ),
      let L := fun y => l * Z y + β * H y
      let W := fun y => ((37/50 : ℝ) : ℂ) * q y - S y
      t^2 - 2*l*t + 2*β^2/(37/50) +
        (∫ y, ‖L y + W y‖ + ‖L y - W y‖ + ‖S y‖^2 - (37/50 : ℝ)*‖q y‖^2 -
        (conj (q y) * J y).re ∂(Measure.pi fun _ : Fin (n+1) => γ)) ≤ 714285/1000000 := by
  intro Z H
  obtain ⟨u,hu,A,B,c,e,d,hqR⟩ := split_cubic R hq
  have hu' (w) : (∫ z, q (R (z,w)) ∂γ) = u w := by
    simp_rw [hqR]
    exact slice_mean hg _ _ _ _ _ _
  have hqm := mom_sq (cubic_mom hg hq)
  have hum := mom_sq (cubic_mom hg hu)
  obtain ⟨huo,hun⟩ := residual_estimate hR hqm hu' hum ho
  let σ := ‖hum.toLp u‖
  have hs : 0 ≤ σ := norm_nonneg _
  have hs' : σ ≤ 49/50 := by
    rw [← l2_sq hqm.coeFn_toLp] at hsmall
    exact hun.trans (by nlinarith [norm_nonneg (hqm.toLp q)])
  have he : (∫ w, ‖u w‖ ^ 2 ∂(Measure.pi fun _ : Fin n => γ)) = σ^2 := (l2_sq hum.coeFn_toLp).symm
  obtain ⟨hm1,x,hx,hx',hm4,hm6⟩ :=
    cubic_bounds hg hu (fun L => huo L (mom_sq (linear_mom hg L))) σ hs he
  obtain ⟨l,C,hl,hC⟩ := price_profile ht ht'
  have h2' := price_from_quadrature h1 h2 l C hl σ x hs hs' hx hx'
  rw [← hg] at h2'
  obtain ⟨β,p₀,p₁,p₂,p₄,p₆,r,s,v,j,k,m,hp₁,hp₆,hbound,hprice⟩ := h2'
  obtain ⟨S,hS⟩ := correction R A B r s v d
  obtain ⟨J,hJ⟩ := correction R A B j k m d
  refine ⟨l,β,S,J,?_⟩
  intro L W
  have hZm := mom_sq (linear_mom hg Z)
  have hHm : MemLp H 2 (Measure.pi fun _ : Fin (n+1) => γ) := mom_sq (cubic_mom hg (H_direction hg hR).1)
  have hLm : MemLp L 2 (Measure.pi fun _ : Fin (n+1) => γ) := (hZm.const_mul _).add (hHm.const_mul _)
  have hSm := mom_sq (linear_mom hg S)
  have hWm : MemLp W 2 (Measure.pi fun _ : Fin (n+1) => γ) := (hqm.const_mul _).sub hSm
  have hi := integrable_cost hLm hWm hSm hqm (mom_sq (linear_mom hg J))
  rw [split_fubini hR hi]
  refine le_trans (add_le_add_right ?_ _) (show t^2 - 2*l*t + 2*β^2/(37/50) +
    (p₀ + p₁*(49/50*σ) + p₂*σ^2 + p₄*((2+x^2)*σ^4) +
      p₆*((6+9*x^2+50*x^3)*σ^6)) ≤ 714285/1000000 from by linarith only [hbound,hC])
  refine integrated_polynomial (cubic_mom hg hu) σ x p₀ p₁ p₂ p₄ p₆ hp₁ hp₆ hm1 he hm4 hm6
    (hR.integrable_comp_of_integrable hi).integral_prod_right (fun w => ?_)
  have hZ (z w) : Z (R (z,w)) = z := by
    change (R.symm (R (z,w))).1 = z
    rw [LinearEquiv.symm_apply_apply]
  simpa only [Function.comp_apply,L,W,H,hZ,hqR,hS,hJ,starRingEnd_self_apply] using
    hprice (u w) (A w) (conj (B w)) (c w) d (e w)

end Price

section Quadratic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma linear_price (Q : Submodule ℂ E) [Q.HasOrthogonalProjection]
    (H h : E) (hH : H ∈ Q) (hH2 : ‖H‖^2 = 2) (β : ℝ) :
    -(37/50 : ℝ) * ‖Q.starProjection h‖^2 ≤
      2*β*(⟪H,h⟫_ℂ).re + 2*β^2/(37/50) := by
  let c : ℝ := -β / (37/50)
  have h := proj_estimate Q h ((c : ℂ) • H) (Q.smul_mem _ hH)
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, norm_smul, mul_pow, hH2,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  dsimp only [c] at h
  linarith

lemma dual_estimate (P Q : Submodule ℂ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (ho : Q ≤ Pᗮ) (h k Z H S J : E)
    (hS : S ∈ P) (hJ : J ∈ P) (hH : H ∈ Q) (hH2 : ‖H‖^2 = 2)
    (t l β : ℝ) (ht : ‖P.starProjection h‖ = t) (hz : (⟪Z,h⟫_ℂ).re = t) :
    let q := Q.starProjection k
    let L := (l : ℂ) • Z + (β : ℂ) • H
    let W := ((37/50 : ℝ) : ℂ) • q - S
    (⟪h + k, (P.starProjection - (37/50 : ℂ) • Q.starProjection) (h - k)⟫_ℂ).re ≤
      t^2 - 2*l*t + 2*β^2/(37/50) +
      ((⟪L+W,h+k⟫_ℂ).re + (⟪L-W,h-k⟫_ℂ).re + ‖S‖^2 -
        (37/50 : ℝ)*‖q‖^2 - (⟪q,J⟫_ℂ).re) := by
  intro q L W
  have hj : ⟪q,J⟫_ℂ = 0 := (P.mem_orthogonal' q).mp (ho (proj_in Q k)) J hJ
  have hl : (⟪L,h⟫_ℂ).re = l*t + β*(⟪H,h⟫_ℂ).re := by
    simp only [L, inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, hz]
  have hw : (⟪W,k⟫_ℂ).re = (37/50 : ℝ)*‖q‖^2 - (⟪S,k⟫_ℂ).re := by
    dsimp only [W, q]
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul,
      proj_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hboth : (⟪L+W,h+k⟫_ℂ).re + (⟪L-W,h-k⟫_ℂ).re =
      2*(⟪L,h⟫_ℂ).re + 2*(⟪W,k⟫_ℂ).re := by
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, Complex.add_re,
      Complex.sub_re]
    ring
  rw [signed_proj_cross, ht, hboth, hl, hw, hj, Complex.zero_re]
  dsimp only [q]
  linarith only [proj_estimate P k S hS, linear_price Q H h hH hH2 β]

end Quadratic

section DualIntegral

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma two_witnesses {A B : Ω → ℂ} {a b : Lp ℂ 2 μ} (ha : a =ᵐ[μ] A) (hb : b =ᵐ[μ] B) :
    (⇑(a+b) =ᵐ[μ] fun z => A z + B z) ∧ (⇑(a-b) =ᵐ[μ] fun z => A z - B z) :=
  ⟨(Lp.coeFn_add a b).trans (ha.add hb), (Lp.coeFn_sub a b).trans (ha.sub hb)⟩

lemma smul_witness {A : Ω → ℂ} {a : Lp ℂ 2 μ} (ha : a =ᵐ[μ] A) (c : ℂ) :
    ⇑(c • a) =ᵐ[μ] fun z => c * A z := by
  filter_upwards [ha, Lp.coeFn_smul c a] with z hz he
  rw [he, Pi.smul_apply, smul_eq_mul, hz]

variable [IsProbabilityMeasure μ]

lemma pairing_le {A : Ω → ℂ} {a f : Lp ℂ 2 μ} (ha : a =ᵐ[μ] A)
    (hf : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1) :
    (⟪a,f⟫_ℂ).re ≤ ∫ z, ‖A z‖ ∂μ := by
  have hA := (Lp.memLp a).ae_eq ha
  rw [l2_inner ha (EventuallyEq.refl _ _)]
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  refine integral_mono_ae (gauss_pairing hA (Lp.memLp f)).norm
    (hA.norm.integrable (by norm_num)) ?_
  filter_upwards [hf] with z hz
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) hz

lemma cost_compare {L W S q J : Ω → ℂ} {l w s a j : Lp ℂ 2 μ}
    (hl : l =ᵐ[μ] L) (hw : w =ᵐ[μ] W) (hs : s =ᵐ[μ] S) (ha : a =ᵐ[μ] q) (hj : j =ᵐ[μ] J)
    {f g : Lp ℂ 2 μ} (hf : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1) (hg : ∀ᵐ z ∂μ, ‖g z‖ ≤ 1) :
    (⟪l+w,f⟫_ℂ).re + (⟪l-w,g⟫_ℂ).re + ‖s‖^2 -
        (37/50 : ℝ)*‖a‖^2 - (⟪a,j⟫_ℂ).re ≤
    ∫ y, ‖L y + W y‖ + ‖L y - W y‖ + ‖S y‖^2 - (37/50 : ℝ)*‖q y‖^2 -
        (conj (q y) * J y).re ∂μ := by
  obtain ⟨hp,hm⟩ := two_witnesses hl hw
  have i1 := (((Lp.memLp (l+w)).ae_eq hp).norm.integrable (by norm_num))
  have i2 := (((Lp.memLp (l-w)).ae_eq hm).norm.integrable (by norm_num))
  have i3 := l2_integrable_sq hs
  have i4 := (l2_integrable_sq ha).const_mul (37/50)
  have ij := gauss_pairing ((Lp.memLp a).ae_eq ha) ((Lp.memLp j).ae_eq hj)
  have i5 : Integrable (fun z => (conj (q z) * J z).re) μ := ij.re
  have hre : (∫ z, (conj (q z) * J z).re ∂μ) = (⟪a,j⟫_ℂ).re := by
    rw [l2_inner ha hj]
    exact integral_re ij
  rw [integral_sub (((i1.fun_add i2).fun_add i3).sub' i4) i5,
    integral_sub ((i1.fun_add i2).fun_add i3) i4,
    integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul,
    ← l2_sq hs, ← l2_sq ha, hre]
  linarith only [pairing_le hp hf, pairing_le hm hg]

end DualIntegral

section Projections

variable {γ : Measure ℂ} [IsProbabilityMeasure γ] {n : ℕ}
variable {P Q : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin n => γ))}

lemma third_space (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (hp : ∀ v, v ∈ P ↔ ∃ a : (Fin n → ℂ) →ₗ[ℂ] ℂ, v =ᵐ[(Measure.pi fun _ : Fin n => γ)] ⇑a) :
    ∃ Q : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin n => γ)),
      FiniteDimensional ℂ Q ∧ Q ≤ Pᗮ ∧
      ∀ v, v ∈ Q ↔ ∃ q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)},
        (∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * q y ∂(Measure.pi fun _ : Fin n => γ)) = 0) ∧
        v =ᵐ[(Measure.pi fun _ : Fin n => γ)] q := by
  let V := Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)}
  have hV : FiniteDimensional ℂ V := cubics_finite n
  obtain ⟨W,hW,hw⟩ := lift_functions (μ := (Measure.pi fun _ : Fin n => γ)) V
    (fun _ h => mom_sq (cubic_mom hg h))
  refine ⟨W ⊓ Pᗮ, Submodule.finiteDimensional_inf_left _ _, inf_le_right, fun v => ?_⟩
  rw [Submodule.mem_inf, hw, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨⟨q,hq,he⟩,ho⟩
    refine ⟨q,hq,fun L => ?_,he⟩
    have hL := mom_sq (linear_mom hg L)
    rw [← l2_inner hL.coeFn_toLp he]
    exact ho _ ((hp _).mpr ⟨L,hL.coeFn_toLp⟩)
  · rintro ⟨q,hq,ho,he⟩
    refine ⟨⟨q,hq,he⟩,fun u hu => ?_⟩
    obtain ⟨L,hL⟩ := (hp _).mp hu
    rw [l2_inner hL he, ho]

lemma first_lift (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (hp : ∀ v, v ∈ P ↔ ∃ a : (Fin n → ℂ) →ₗ[ℂ] ℂ, v =ᵐ[(Measure.pi fun _ : Fin n => γ)] ⇑a)
    (a : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    ∃ v ∈ P, v =ᵐ[(Measure.pi fun _ : Fin n => γ)] ⇑a := by
  have hi := mom_sq (linear_mom hg a)
  exact ⟨hi.toLp _, (hp _).mpr ⟨a, hi.coeFn_toLp⟩, hi.coeFn_toLp⟩

lemma cubic_small [Q.HasOrthogonalProjection] (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (hq : ∀ v, v ∈ Q ↔ ∃ q ∈ Submodule.span ℂ {p : (Fin n → ℂ) → ℂ |
      ∃ a b c d : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)},
      (∀ L : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * q y ∂(Measure.pi fun _ : Fin n => γ)) = 0) ∧
      v =ᵐ[(Measure.pi fun _ : Fin n => γ)] q)
    (k : Lp ℂ 2 (Measure.pi fun _ : Fin n => γ)) (hk : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => γ), ‖k z‖ ≤ 1) :
    ‖Q.starProjection k‖ ≤ 49/50 := by
  obtain ⟨q, hq',ho,he⟩ := (hq _).mp (proj_in Q k)
  have hsq := l2_sq he
  have h := (cubic_bounds hg hq' ho _ (norm_nonneg _) hsq.symm).1
  have hl := (pairing_le he hk).trans h
  rw [proj_sq, ← Complex.ofReal_pow, Complex.ofReal_re] at hl
  nlinarith [norm_nonneg (Q.starProjection k)]

end Projections


section Align

variable {γ : Measure ℂ} [IsProbabilityMeasure γ] {n : ℕ}

lemma align_projection (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (P : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin (n+1) => γ))) [P.HasOrthogonalProjection]
    (hp : ∀ v, v ∈ P ↔ ∃ a : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, v =ᵐ[(Measure.pi fun _ : Fin (n+1) => γ)] ⇑a)
    (h : Lp ℂ 2 (Measure.pi fun _ : Fin (n+1) => γ)) (hh : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n+1) => γ), ‖h z‖ ≤ 1) :
    ∃ (R : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n+1) → ℂ)) (Z : Lp ℂ 2 (Measure.pi fun _ : Fin (n+1) => γ)),
      MeasurePreserving R (γ.prod (Measure.pi fun _ : Fin n => γ)) (Measure.pi fun _ : Fin (n+1) => γ) ∧
      (Z =ᵐ[(Measure.pi fun _ : Fin (n+1) => γ)] fun y => (R.symm y).1) ∧
      (⟪Z,h⟫_ℂ).re = ‖P.starProjection h‖ ∧ ‖P.starProjection h‖ ≤ 9/10 := by
  obtain ⟨a,ha⟩ := (hp _).mp (proj_in P h)
  obtain ⟨R,t,hR,ht,halign⟩ := gaussian_split hg a
  let z := (LinearMap.fst ℂ ℂ (Fin n → ℂ)).comp R.symm.toLinearMap
  obtain ⟨Z,hZ,hZe⟩ := first_lift hg hp z
  have hZ2 : ‖Z‖^2 = 1 := by
    rw [l2_sq hZe]
    exact (mp_integral (split_first hR) (radial_integrable hg 2).1).trans
      (by simpa using radial_even hg 1)
  have hz : ‖Z‖ = 1 := by nlinarith [norm_nonneg Z]
  have he : P.starProjection h = (t : ℂ) • Z := by
    apply Lp.ext
    refine ha.trans (EventuallyEq.trans ?_ (smul_witness hZe (t : ℂ)).symm)
    refine Eventually.of_forall fun y => ?_
    obtain ⟨⟨x,w⟩,rfl⟩ := R.surjective y
    change a (R (x,w)) = (t : ℂ) * (R.symm (R (x,w))).1
    rw [halign, LinearEquiv.symm_apply_apply]
  have he' : (⟪Z,h⟫_ℂ).re = ‖P.starProjection h‖ := by
    have hs : ⟪Z,Z⟫_ℂ = (‖Z‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [← proj_inner P h Z hZ, he, inner_smul_right, hs, hz, norm_smul,
      Complex.norm_of_nonneg ht, hz]
    simp
  refine ⟨R,Z,hR,hZe,he',?_⟩
  rw [← he']
  exact (pairing_le hZe hh).trans
    ((mp_integral (split_first hR) ((mom_integrable (gauss_mom hg)).norm.1)).le.trans
      (radial_first hg))

end Align

section Game

lemma split_test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Lp ℂ 2 μ) (hf : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1) (hg : ∀ᵐ z ∂μ, ‖g z‖ ≤ 1) :
    ∃ h k : Lp ℂ 2 μ, f = h+k ∧ g = h-k ∧
      (∀ᵐ z ∂μ, ‖h z‖ ≤ 1) ∧ (∀ᵐ z ∂μ, ‖k z‖ ≤ 1) := by
  let c := (2 : ℂ)⁻¹
  have hc : ‖c‖ = (2 : ℝ)⁻¹ := by simp [c]
  refine ⟨c • (f+g), c • (f-g), ?_, ?_, ?_, ?_⟩
  · dsimp only [c]
    module
  · dsimp only [c]
    module
  · filter_upwards [hf,hg,Lp.coeFn_smul c (f+g),Lp.coeFn_add f g] with z hf' hg' hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, norm_smul, hc]
    linarith [norm_add_le (f z) (g z)]
  · filter_upwards [hf,hg,Lp.coeFn_smul c (f-g),Lp.coeFn_sub f g] with z hf' hg' hs ha
    rw [hs, Pi.smul_apply, ha, Pi.sub_apply, norm_smul, hc]
    linarith [norm_sub_le (f z) (g z)]

variable {γ : Measure ℂ} [IsProbabilityMeasure γ] {n : ℕ}

set_option maxHeartbeats 900000 in
lemma game_le (h1 : H1) (h2 : H2) (hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)))
    (P Q : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin (n+1) => γ))) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (ho : Q ≤ Pᗮ)
    (hp : ∀ v, v ∈ P ↔ ∃ a : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, v =ᵐ[(Measure.pi fun _ : Fin (n+1) => γ)] ⇑a)
    (hq : ∀ v, v ∈ Q ↔ ∃ q ∈ Submodule.span ℂ {p : (Fin (n+1) → ℂ) → ℂ |
      ∃ a b c d : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, p z = a z + b z * c z * conj (d z)},
      (∀ L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ, (∫ y, conj (L y) * q y ∂(Measure.pi fun _ : Fin (n+1) => γ)) = 0) ∧
      v =ᵐ[(Measure.pi fun _ : Fin (n+1) => γ)] q)
    (f g : Lp ℂ 2 (Measure.pi fun _ : Fin (n+1) => γ))
    (hf : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n+1) => γ), ‖f z‖ ≤ 1)
    (hg' : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n+1) => γ), ‖g z‖ ≤ 1) :
    (⟪f, (P.starProjection - (37/50 : ℂ) • Q.starProjection) g⟫_ℂ).re ≤ 714285/1000000 := by
  obtain ⟨h,k,rfl,rfl,hh,hk⟩ := split_test f g hf hg'
  have hsmall := cubic_small hg hq k hk
  by_cases ht : ‖P.starProjection h‖ < 297/5000
  · rw [signed_proj_cross]
    nlinarith [sq_nonneg ‖P.starProjection k‖, sq_nonneg ‖Q.starProjection h‖,
      norm_nonneg (Q.starProjection k), norm_nonneg (P.starProjection h)]
  obtain ⟨R,Z,hR,hZe,hZ,ht'⟩ := align_projection hg P hp h hh
  obtain ⟨q,hq',hoq,hqe⟩ := (hq _).mp (proj_in Q k)
  have hsq : (∫ y, ‖q y‖ ^ 2 ∂(Measure.pi fun _ : Fin (n+1) => γ)) ≤ (49/50 : ℝ)^2 := by
    rw [← l2_sq hqe]
    exact pow_le_pow_left₀ (norm_nonneg _) hsmall 2
  obtain ⟨l,β,S,J,hprice⟩ := lifted_price h1 h2 hg hR hq' hoq hsq _
    (le_of_not_gt ht) ht'
  obtain ⟨s,hs,hse⟩ := first_lift hg hp S
  obtain ⟨j,hj,hje⟩ := first_lift hg hp J
  let z := (LinearMap.fst ℂ ℂ (Fin n → ℂ)).comp R.symm.toLinearMap
  let H := fun y => z y * (z y * conj (z y) - 2)
  have hZe' : Z =ᵐ[(Measure.pi fun _ : Fin (n+1) => γ)] ⇑z := hZe
  obtain ⟨hH,hoH,hH2⟩ := H_direction hg hR
  have hi : MemLp H 2 (Measure.pi fun _ : Fin (n+1) => γ) := mom_sq (cubic_mom hg hH)
  have hmem : hi.toLp H ∈ Q := (hq _).mpr ⟨H,hH,hoH,hi.coeFn_toLp⟩
  have hnorm : ‖hi.toLp H‖^2 = 2 := (l2_sq hi.coeFn_toLp).trans hH2
  have hl := (two_witnesses (smul_witness hZe' (l : ℂ))
    (smul_witness hi.coeFn_toLp (β : ℂ))).1
  have hw := (two_witnesses (smul_witness hqe ((37/50 : ℝ) : ℂ)) hse).2
  refine (dual_estimate P Q ho h k Z (hi.toLp H) s j hs hj hmem hnorm _ l β rfl hZ).trans ?_
  exact (add_le_add_right (cost_compare hl hw hse hqe hje hf hg') _).trans hprice

end Game

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_aist_complex_grothendieck_constant_R2.H3 := by
  intro h1 h2
  let γ := (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))
  have hg : γ = (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := rfl
  let _ : IsProbabilityMeasure γ := gauss_probability hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 10000000 ≤ n+1 := ⟨9999999, le_rfl⟩
  let d := n+1
  let μ := Measure.pi fun _ : Fin d => γ
  obtain ⟨P,hPf,hp⟩ := first_space hg d
  obtain ⟨Q,hQf,ho,hq⟩ := third_space hg hp
  let _ : CompleteSpace P := FiniteDimensional.complete ℂ P
  let _ : CompleteSpace Q := FiniteDimensional.complete ℂ Q
  let X := fun z : Fin d → ℂ => (Real.sqrt d)⁻¹ •
    (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin d))
  have hX : Measurable X := by unfold X; fun_prop
  have hd : (10000000 : ℝ) ≤ d := by exact_mod_cast hn
  obtain ⟨hi,hv⟩ := gauss_concentration hg (show 0 < d from Nat.succ_pos _)
  have hbound : (∫ z, (‖X z‖ ^ 2 - 1) ^ 2 ∂μ) ≤ 1 / 10000000 :=
    hv.le.trans (one_div_le_one_div_of_le (by norm_num) hd)
  let y := EuclideanSpace.single (0 : Fin (n+1)) (1 : ℂ)
  refine finite_witness P Q ho X hX y (by simp [y]) hi hbound ?_
    (game_le h1 h2 hg P Q ho hp hq)
  intro i
  let A : (Fin d → ℂ) →ₗ[ℂ] ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • LinearMap.proj i
  obtain ⟨w,hw,he⟩ := first_lift hg hp A
  refine ⟨w,hw,he.trans (Eventually.of_forall fun z => ?_)⟩
  change (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * z i = ((Real.sqrt d)⁻¹ : ℝ) • z i
  rw [Complex.real_smul]

end OMA.R_aist_complex_grothendieck_constant_R2_H3_R1
