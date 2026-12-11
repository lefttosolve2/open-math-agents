import OMAStatements.S_mo_416015

open MeasureTheory Filter Topology
open scoped ComplexConjugate

/-!
# Proof of MO 416015: `L¹(𝕋)_+` is not norm closed in `L¹(𝕋)`

Proof outline:
1. Establish Fourier coefficient identities on `L¹(𝕋)`:
   `fourierCoeff (invol f) k = conj (fourierCoeff f k)` and
   `fourierCoeff (conv f g) k = fourierCoeff f k * fourierCoeff g k`,
   hence `fourierCoeff (conv (invol f) f) k = ‖fourierCoeff f k‖ ^ 2`.
2. Define the partial sums `S_M = ∑_{m=1}^M (1/m) • fourierLp 1 (3^m)` and show
   `S_M = conv (invol h_M) h_M ∈ positiveCone`. Using `L²`-orthogonality and `‖·‖₁ ≤ ‖·‖₂`
   on the probability space `(𝕋, haarAddCircle)`, prove `S_M` is Cauchy in `L¹(𝕋)`, hence
   converges in `L¹(𝕋)` to a limit `g ∈ closure positiveCone` with `fourierCoeff g (3^m) = 1/m`
   (`m ≥ 1`) and `fourierCoeff g k = 0` otherwise.
3. For any `M` and sign choice `ε : Fin M → Bool`, build the nonnegative trigonometric Riesz
   product `R_ε(x) = ∏_{m=0}^{M-1} (1 + ε_m Re(e_{3^{m+1}}(x))) ≥ 0`. Prove balanced ternary
   uniqueness to deduce `∫ R_ε = 1` and, for any `f ∈ L¹(𝕋)` whose Fourier coefficients vanish
   off `{3^r | r ≥ 1}`, the exact pointwise convolution identity
   `(f * R_ε)(x) = (1/2) ∑_{m=0}^{M-1} ε_m fourierCoeff f (3^{m+1}) e_{3^{m+1}}(x)`,
   yielding `∫ ‖P_{f,ε}(x)‖ ≤ ‖f‖₁`.
4. Prove the elementary complex Khintchine inequality `∑ |z_m|² ≤ 3 (E_ε |∑ ε_m z_m|)²` via
   `E[|S|⁴] ≤ 3 (E[|S|²])²` and two finite-sum Cauchy-Schwarz inequalities.
5. If `g = ∑_{j=1}^n conv (invol (f j)) (f j)`, applying Steps 3 and 4 to each `f j` and summing
   gives `∑_{m=1}^M 1/m ≤ 12 ∑_j ‖f j‖₁²` for all `M`, contradicting divergence of the harmonic
   series.
-/

namespace OMA.P_mo_416015

open OMA.S_mo_416015

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Section 1: Basic character, involution, convolution, and Fourier identities -/

private lemma q1 (f : L1Circle) : Integrable (f : Torus → ℂ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

private lemma q2 (k : ℤ) (x y : Torus) :
    fourier (T := (1 : ℝ)) k (x + y) =
      fourier (T := (1 : ℝ)) k x * fourier (T := (1 : ℝ)) k y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma q3 (k : ℤ) (x : Torus) :
    fourier (T := (1 : ℝ)) k (-x) = fourier (T := (1 : ℝ)) (-k) x := by
  simp only [fourier_apply, smul_neg, neg_smul]

private lemma q4 (k : ℤ) (x y : Torus) :
    fourier (T := (1 : ℝ)) k (x - y) =
      fourier (T := (1 : ℝ)) k x * fourier (T := (1 : ℝ)) (-k) y := by
  rw [sub_eq_add_neg, q2, q3]

private lemma q5 (k : ℤ) (x : Torus) :
    ‖fourier (T := (1 : ℝ)) k x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma q6 (k : ℤ) (x : Torus) :
    star (fourier (T := (1 : ℝ)) k x) = fourier (T := (1 : ℝ)) (-k) x := by
  exact (fourier_neg (T := (1 : ℝ)) (n := k) (x := x)).symm

private lemma q7 (k : ℤ) :
    ∫ t : Torus, fourier (T := (1 : ℝ)) k t ∂μ = if k = 0 then (1 : ℂ) else 0 := by
  have h1 : ∫ t : Torus, fourier (T := (1 : ℝ)) k t ∂μ =
      fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) k) 0 := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
  rw [h1, fourierCoeff_fourier]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private lemma q8 (f : L1Circle) :
    (invol f : Torus → ℂ) =ᵐ[μ] fun x : Torus => star ((f : Torus → ℂ) (-x)) := by
  unfold invol
  exact MemLp.coeFn_toLp _

private lemma q9 (f g : L1Circle) :
    (conv f g : Torus → ℂ) =ᵐ[μ]
      convolution (f : Torus → ℂ) (g : Torus → ℂ) (ContinuousLinearMap.mul ℝ ℂ) μ := by
  unfold conv
  exact MemLp.coeFn_toLp _

private lemma q10 (f : L1Circle) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (invol f : Torus → ℂ) k =
      star (fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k) := by
  rw [fourierCoeff_congr_ae (q8 f)]
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_neg_eq_self (fun t : Torus =>
    fourier (T := (1 : ℝ)) (-k) t * star ((f : Torus → ℂ) (-t))) μ]
  have hpoint : ∀ t : Torus,
      fourier (T := (1 : ℝ)) (-k) (-t) * star ((f : Torus → ℂ) (- -t)) =
        star (fourier (T := (1 : ℝ)) (-k) t * (f : Torus → ℂ) t) := by
    intro t
    rw [neg_neg, q3, neg_neg, star_mul', q6, neg_neg]
  simp_rw [hpoint]
  exact integral_conj

private lemma q11 (f g : L1Circle) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (conv f g : Torus → ℂ) k =
      fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k *
        fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k := by
  rw [fourierCoeff_congr_ae (q9 f g)]
  simp only [fourierCoeff, smul_eq_mul, convolution_def, ContinuousLinearMap.mul_apply']
  have hpush : ∀ x : Torus,
      fourier (T := (1 : ℝ)) (-k) x * ∫ y : Torus, (f : Torus → ℂ) y * (g : Torus → ℂ) (x - y) ∂μ =
        ∫ y : Torus,
          (fourier (T := (1 : ℝ)) (-k) y * (f : Torus → ℂ) y) *
            (fourier (T := (1 : ℝ)) (-k) (x - y) * (g : Torus → ℂ) (x - y)) ∂μ := by
    intro x
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hsplit : fourier (T := (1 : ℝ)) (-k) x =
        fourier (T := (1 : ℝ)) (-k) y * fourier (T := (1 : ℝ)) (-k) (x - y) := by
      have hx : x = y + (x - y) := (add_sub_cancel y x).symm
      conv_lhs => rw [hx]
      exact q2 (-k) y (x - y)
    rw [hsplit]
    ring
  simp_rw [hpush]
  have hint_prod : Integrable (fun p : Torus × Torus =>
      (fourier (T := (1 : ℝ)) (-k) p.2 * (f : Torus → ℂ) p.2) *
        (fourier (T := (1 : ℝ)) (-k) (p.1 - p.2) * (g : Torus → ℂ) (p.1 - p.2))) (μ.prod μ) := by
    have hbase := (q1 f).convolution_integrand (ContinuousLinearMap.mul ℝ ℂ)
      (q1 g)
    have hmeas : AEStronglyMeasurable (fun p : Torus × Torus =>
        (fourier (T := (1 : ℝ)) (-k) p.2 * (f : Torus → ℂ) p.2) *
          (fourier (T := (1 : ℝ)) (-k) (p.1 - p.2) * (g : Torus → ℂ) (p.1 - p.2))) (μ.prod μ) := by
      have h1 : AEStronglyMeasurable (fun p : Torus × Torus =>
          fourier (T := (1 : ℝ)) (-k) p.1) (μ.prod μ) :=
        ((fourier (T := (1 : ℝ)) (-k)).continuous.comp continuous_fst).aestronglyMeasurable
      have h2 := hbase.aestronglyMeasurable
      refine (h1.mul h2).congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Pi.mul_apply, ContinuousLinearMap.mul_apply']
      have hp : p.1 = p.2 + (p.1 - p.2) := (add_sub_cancel p.2 p.1).symm
      have hsplit : fourier (T := (1 : ℝ)) (-k) p.1 =
          fourier (T := (1 : ℝ)) (-k) p.2 * fourier (T := (1 : ℝ)) (-k) (p.1 - p.2) := by
        conv_lhs => rw [hp]
        exact q2 (-k) p.2 (p.1 - p.2)
      rw [hsplit]
      ring
    refine hbase.norm.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    simp only [ContinuousLinearMap.mul_apply', norm_mul, q5, one_mul]
    exact le_rfl
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ y : Torus,
      ∫ x : Torus,
        (fourier (T := (1 : ℝ)) (-k) y * (f : Torus → ℂ) y) *
          (fourier (T := (1 : ℝ)) (-k) (x - y) * (g : Torus → ℂ) (x - y)) ∂μ =
      (fourier (T := (1 : ℝ)) (-k) y * (f : Torus → ℂ) y) *
        ∫ z : Torus, fourier (T := (1 : ℝ)) (-k) z * (g : Torus → ℂ) z ∂μ := by
    intro y
    rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self
      (fun z : Torus => fourier (T := (1 : ℝ)) (-k) z * (g : Torus → ℂ) z) y
  simp_rw [hinner]
  exact integral_mul_const _ _

private lemma q12 (f : L1Circle) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (conv (invol f) f : Torus → ℂ) k =
      (((‖fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k‖ ^ 2 : ℝ) : ℂ)) := by
  rw [q11, q10]
  change starRingEnd ℂ _ * _ = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow]

private lemma q13 {ι : Type*} (s : Finset ι) (f : ι → L1Circle) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) ((∑ j ∈ s, f j : L1Circle) : Torus → ℂ) k =
      ∑ j ∈ s, fourierCoeff (T := (1 : ℝ)) (f j : Torus → ℂ) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 μ)]
    simp [fourierCoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [fourierCoeff_congr_ae (Lp.coeFn_add (f a) (∑ j ∈ s, f j))]
    rw [fourierCoeff.add (q1 (f a)) (q1 (∑ j ∈ s, f j)), Pi.add_apply, ih]

private lemma q14 (f g : L1Circle) (k : ℤ) :
    ‖fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k -
        fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k‖ ≤ ‖f - g‖ := by
  have hsub : fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k -
      fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k =
      ∫ t : Torus, fourier (T := (1 : ℝ)) (-k) t * ((f - g : L1Circle) : Torus → ℂ) t ∂μ := by
    have hcoe := Lp.coeFn_sub f g
    simp only [fourierCoeff]
    rw [← integral_sub ((q1 f).fourier_smul (-k)) ((q1 g).fourier_smul (-k))]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with t ht
    rw [ht, Pi.sub_apply, smul_eq_mul, smul_eq_mul, mul_sub]
  rw [hsub, L1.norm_eq_integral_norm]
  calc ‖∫ t : Torus, fourier (T := (1 : ℝ)) (-k) t * ((f - g : L1Circle) : Torus → ℂ) t ∂μ‖
      ≤ ∫ t : Torus, ‖fourier (T := (1 : ℝ)) (-k) t * ((f - g : L1Circle) : Torus → ℂ) t‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : Torus, ‖((f - g : L1Circle) : Torus → ℂ) t‖ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, q5, one_mul]

private lemma q15 {S : ℕ → L1Circle} {g : L1Circle}
    (hS : Tendsto S atTop (nhds g)) (k : ℤ) :
    Tendsto (fun M => fourierCoeff (T := (1 : ℝ)) (S M : Torus → ℂ) k)
      atTop (nhds (fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k)) := by
  rw [Metric.tendsto_atTop] at hS ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hS ε hε
  refine ⟨N, fun M hM => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (q14 (S M) g k) (by simpa [dist_eq_norm] using hN M hM)

/-! ### Section 2: Lacunary limit element `g ∈ closure positiveCone` -/

private abbrev q16 (k : ℤ) : L1Circle :=
  fourierLp (T := (1 : ℝ)) 1 k

private lemma q17 (f g : L1Circle) : invol (f + g) = invol f + invol g := by
  apply Lp.ext
  have hadd := Lp.coeFn_add f g
  have hadd_neg : (fun x : Torus => ((f + g : L1Circle) : Torus → ℂ) (-x)) =ᵐ[μ]
      fun x : Torus => (f : Torus → ℂ) (-x) + (g : Torus → ℂ) (-x) := by
    have hmp : MeasurePreserving (fun x : Torus => -x) μ μ := Measure.measurePreserving_neg μ
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hadd] with x hx
    simpa only [Function.comp_apply, Pi.add_apply] using hx
  filter_upwards [q8 (f + g), q8 f, q8 g,
    Lp.coeFn_add (invol f) (invol g), hadd_neg] with x hx1 hx2 hx3 hx4 hxn
  rw [hx1, hx4, Pi.add_apply, hx2, hx3, hxn, star_add]

private lemma q18 (c : ℂ) (f : L1Circle) : invol (c • f) = star c • invol f := by
  apply Lp.ext
  have hsmul := Lp.coeFn_smul c f
  have hsmul_neg : (fun x : Torus => ((c • f : L1Circle) : Torus → ℂ) (-x)) =ᵐ[μ]
      fun x : Torus => c * (f : Torus → ℂ) (-x) := by
    have hmp : MeasurePreserving (fun x : Torus => -x) μ μ := Measure.measurePreserving_neg μ
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hsmul] with x hx
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [q8 (c • f), q8 f,
    Lp.coeFn_smul (star c) (invol f), hsmul_neg] with x hx1 hx2 hx3 hxn
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2, hxn, star_mul']

private lemma q19 (k : ℤ) : invol (q16 k) = q16 k := by
  apply Lp.ext
  have hf := coeFn_fourierLp (T := (1 : ℝ)) 1 k
  have hf_neg : (fun x : Torus => (q16 k : Torus → ℂ) (-x)) =ᵐ[μ]
      fun x : Torus => fourier (T := (1 : ℝ)) k (-x) := by
    have hmp : MeasurePreserving (fun x : Torus => -x) μ μ := Measure.measurePreserving_neg μ
    exact hmp.quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [q8 (q16 k), hf, hf_neg] with x hx1 hxf hxfn
  rw [hx1, hxf, hxfn, q3, q6, neg_neg]

private lemma q20 {f g h : L1Circle}
    (hh : ∀ᵐ x ∂μ, (h : Torus → ℂ) x =
      ∫ y : Torus, (f : Torus → ℂ) y * (g : Torus → ℂ) (x - y) ∂μ) :
    conv f g = h := by
  apply Lp.ext
  filter_upwards [q9 f g, hh] with x hx1 hx2
  rw [hx1, hx2, convolution_def]
  rfl

private lemma q21 (k m : ℤ) :
    conv (q16 k) (q16 m) = if k = m then q16 k else 0 := by
  apply q20
  have hk := coeFn_fourierLp (T := (1 : ℝ)) 1 k
  have hm := coeFn_fourierLp (T := (1 : ℝ)) 1 m
  have hconv : ∀ x : Torus,
      ∫ y : Torus, (q16 k : Torus → ℂ) y * (q16 m : Torus → ℂ) (x - y) ∂μ =
        (if k = m then (1 : ℂ) else 0) * fourier (T := (1 : ℝ)) m x := by
    intro x
    have hmp : MeasurePreserving (fun y : Torus => x - y) μ μ :=
      Measure.measurePreserving_sub_left μ x
    have hm_sub : (fun y : Torus => (q16 m : Torus → ℂ) (x - y)) =ᵐ[μ]
        fun y : Torus => fourier (T := (1 : ℝ)) m (x - y) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hm
    have hEq : ∫ y : Torus, (q16 k : Torus → ℂ) y * (q16 m : Torus → ℂ) (x - y) ∂μ =
        ∫ y : Torus, fourier (T := (1 : ℝ)) k y * fourier (T := (1 : ℝ)) m (x - y) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hk, hm_sub] with y hyk hym
      rw [hyk, hym]
    rw [hEq]
    have hpoint : ∀ y : Torus,
        fourier (T := (1 : ℝ)) k y * fourier (T := (1 : ℝ)) m (x - y) =
          fourier (T := (1 : ℝ)) (k - m) y * fourier (T := (1 : ℝ)) m x := by
      intro y
      rw [q4, sub_eq_add_neg, fourier_add]
      ring
    simp_rw [hpoint, integral_mul_const, q7, sub_eq_zero]
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte]
    filter_upwards [hk] with x hxk
    rw [hxk, hconv x]
    simp
  · simp only [hkm, ↓reduceIte]
    filter_upwards [Lp.coeFn_zero ℂ 1 μ] with x hx0
    rw [hx0, hconv x]
    simp [hkm]

private lemma q22 (f₁ f₂ g : L1Circle) :
    conv (f₁ + f₂) g = conv f₁ g + conv f₂ g := by
  apply Lp.ext
  have hex1 := (q1 f₁).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ)
    (q1 g)
  have hex2 := (q1 f₂).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ)
    (q1 g)
  have hadd := Lp.coeFn_add f₁ f₂
  filter_upwards [q9 (f₁ + f₂) g, q9 f₁ g, q9 f₂ g,
    Lp.coeFn_add (conv f₁ g) (conv f₂ g), hex1, hex2] with x hx1 hx2 hx3 hx4 hce1 hce2
  rw [hx1, hx4, Pi.add_apply, hx2, hx3, convolution_def, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hInt1 : Integrable (fun y : Torus => (f₁ : Torus → ℂ) y * (g : Torus → ℂ) (x - y)) μ :=
    hce1.integrable
  have hInt2 : Integrable (fun y : Torus => (f₂ : Torus → ℂ) y * (g : Torus → ℂ) (x - y)) μ :=
    hce2.integrable
  rw [← integral_add hInt1 hInt2]
  refine integral_congr_ae ?_
  filter_upwards [hadd] with y hy
  simp only [hy, Pi.add_apply, add_mul]

private lemma q23 (f g₁ g₂ : L1Circle) :
    conv f (g₁ + g₂) = conv f g₁ + conv f g₂ := by
  apply Lp.ext
  have hex1 := (q1 f).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ)
    (q1 g₁)
  have hex2 := (q1 f).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ)
    (q1 g₂)
  have hadd := Lp.coeFn_add g₁ g₂
  filter_upwards [q9 f (g₁ + g₂), q9 f g₁, q9 f g₂,
    Lp.coeFn_add (conv f g₁) (conv f g₂), hex1, hex2] with x hx1 hx2 hx3 hx4 hce1 hce2
  rw [hx1, hx4, Pi.add_apply, hx2, hx3, convolution_def, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hInt1 : Integrable (fun y : Torus => (f : Torus → ℂ) y * (g₁ : Torus → ℂ) (x - y)) μ :=
    hce1.integrable
  have hInt2 : Integrable (fun y : Torus => (f : Torus → ℂ) y * (g₂ : Torus → ℂ) (x - y)) μ :=
    hce2.integrable
  rw [← integral_add hInt1 hInt2]
  have hmp : MeasurePreserving (fun y : Torus => x - y) μ μ :=
    Measure.measurePreserving_sub_left μ x
  have hadd_sub := hmp.quasiMeasurePreserving.ae_eq_comp hadd
  refine integral_congr_ae ?_
  filter_upwards [hadd_sub] with y hy
  simp only [Function.comp_apply, Pi.add_apply] at hy
  rw [hy, mul_add]

private lemma q24 (c : ℂ) (f g : L1Circle) :
    conv (c • f) g = c • conv f g := by
  apply Lp.ext
  have hsmul := Lp.coeFn_smul c f
  filter_upwards [q9 (c • f) g, q9 f g, Lp.coeFn_smul c (conv f g)] with
    x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2, convolution_def, convolution_def,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsmul] with y hy
  simp only [ContinuousLinearMap.mul_apply', hy, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma q25 (c : ℂ) (f g : L1Circle) :
    conv f (c • g) = c • conv f g := by
  apply Lp.ext
  have hsmul := Lp.coeFn_smul c g
  filter_upwards [q9 f (c • g), q9 f g, Lp.coeFn_smul c (conv f g)] with
    x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2, convolution_def, convolution_def,
    ← integral_const_mul]
  have hmp : MeasurePreserving (fun y : Torus => x - y) μ μ :=
    Measure.measurePreserving_sub_left μ x
  have hsmul_sub := hmp.quasiMeasurePreserving.ae_eq_comp hsmul
  refine integral_congr_ae ?_
  filter_upwards [hsmul_sub] with y hy
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hy
  simp only [ContinuousLinearMap.mul_apply', hy]
  ring

private lemma q26 (g : L1Circle) : conv 0 g = 0 := by
  have h := q24 0 0 g
  simpa using h

private lemma q27 (f : L1Circle) : conv f 0 = 0 := by
  have h := q25 0 f 0
  simpa using h

private lemma q28 {ι : Type*} (s : Finset ι) (f : ι → L1Circle) (g : L1Circle) :
    conv (∑ i ∈ s, f i) g = ∑ i ∈ s, conv (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q26]
  | insert a s ha ih => rw [Finset.sum_insert ha, q22, ih, Finset.sum_insert ha]

private lemma q29 {ι : Type*} (s : Finset ι) (f : L1Circle) (g : ι → L1Circle) :
    conv f (∑ i ∈ s, g i) = ∑ i ∈ s, conv f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q27]
  | insert a s ha ih => rw [Finset.sum_insert ha, q23, ih, Finset.sum_insert ha]

private lemma q30 {ι : Type*} (s : Finset ι) (f : ι → L1Circle) :
    invol (∑ i ∈ s, f i) = ∑ i ∈ s, invol (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := q18 0 0
    simpa using h
  | insert a s ha ih => rw [Finset.sum_insert ha, q17, ih, Finset.sum_insert ha]

private def q31 (M : ℕ) : L1Circle :=
  ∑ m ∈ Finset.Icc 1 M, ((1 / (m : ℝ) : ℝ) : ℂ) • q16 (3 ^ m : ℤ)

private lemma q32 (M : ℕ) : q31 M ∈ positiveCone := by
  let h : L1Circle :=
    ∑ m ∈ Finset.Icc 1 M, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) • q16 (3 ^ m : ℤ)
  refine ⟨1, fun _ => h, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hinvol : invol h = h := by
    simp only [h, q30]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [q18, q19, Complex.star_def, Complex.conj_ofReal]
  rw [hinvol]
  symm
  simp only [h, q28]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [q24, q29, Finset.smul_sum]
  rw [Finset.sum_eq_single m]
  · rw [q25, q21, if_pos rfl, smul_smul]
    congr 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
  · intro r _ hrm
    rw [q25, q21]
    have hpow : ((3 ^ m : ℤ) ≠ (3 ^ r : ℤ)) := by
      intro heq
      have hnat : 3 ^ m = 3 ^ r := Int.ofNat.inj heq
      exact hrm ((Nat.pow_right_injective (by norm_num : 2 ≤ 3) hnat).symm)
    simp [hpow]
  · intro hm'; exact False.elim (hm' hm)

private lemma q33 {s : Finset ℕ} (c : ℕ → ℂ) :
    ‖∑ m ∈ s, c m • q16 (3 ^ m : ℤ)‖ ≤
      Real.sqrt (∑ m ∈ s, ‖c m‖ ^ 2) := by
  let fL1 : L1Circle := ∑ m ∈ s, c m • q16 (3 ^ m : ℤ)
  let fL2 : Lp ℂ 2 μ := ∑ m ∈ s, c m • fourierLp (T := (1 : ℝ)) 2 (3 ^ m : ℤ)
  have hae : (fL1 : Torus → ℂ) =ᵐ[μ] (fL2 : Torus → ℂ) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [fL1, fL2, Finset.sum_empty]
      exact (Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ 2 μ).symm
    | insert a s ha ih =>
      simp only [fL1, fL2, Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • q16 (3 ^ a : ℤ)) _,
        Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) 2 (3 ^ a : ℤ)) _,
        Lp.coeFn_smul (c a) (q16 (3 ^ a : ℤ)),
        Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) 2 (3 ^ a : ℤ)),
        coeFn_fourierLp (T := (1 : ℝ)) 1 (3 ^ a : ℤ),
        coeFn_fourierLp (T := (1 : ℝ)) 2 (3 ^ a : ℤ), ih] with
        x h1 h2 h3 h4 h5 h6 hih
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, hih]
  have hle : ‖fL1‖ ≤ ‖fL2‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have heq : eLpNorm (fL1 : Torus → ℂ) 1 μ = eLpNorm (fL2 : Torus → ℂ) 1 μ :=
      eLpNorm_congr_ae hae
    rw [heq]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top fL2)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
        (Lp.aestronglyMeasurable fL2))
  have hnorm2 : ‖fL2‖ ^ 2 = ∑ m ∈ s, ‖c m‖ ^ 2 := by
    have horth : Orthonormal ℂ (fun m : ℕ => fourierLp (T := (1 : ℝ)) 2 (3 ^ m : ℤ)) := by
      refine (orthonormal_fourier (T := (1 : ℝ))).comp (fun m : ℕ => (3 ^ m : ℤ)) ?_
      intro a b hab
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Int.ofNat.inj hab)
    have hre : (inner ℂ fL2 fL2).re = ‖fL2‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖fL2‖ : ℂ) ^ 2).re = ‖fL2‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre]
    simp only [fL2, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · rw [inner_self_eq_norm_sq_to_K, horth.1 m]
      change (c m * (starRingEnd ℂ (c m) * ((1 : ℝ) : ℂ) ^ 2)).re = ‖c m‖ ^ 2
      rw [Complex.ofReal_one, one_pow, mul_one, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    · intro r _ hrm
      simp [horth.2 hrm]
    · intro hm'; exact False.elim (hm' hm)
  calc ‖fL1‖ ≤ ‖fL2‖ := hle
    _ = Real.sqrt (‖fL2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg fL2)).symm
    _ = Real.sqrt (∑ m ∈ s, ‖c m‖ ^ 2) := by rw [hnorm2]

private lemma q34 :
    ∃ g : L1Circle,
      g ∈ closure positiveCone ∧
      (∀ m : ℕ, 1 ≤ m →
        fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) (3 ^ m : ℤ) =
          ((1 / (m : ℝ) : ℝ) : ℂ)) ∧
      (∀ k : ℤ, (∀ m : ℕ, 1 ≤ m → k ≠ (3 ^ m : ℤ)) →
        fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k = 0) := by
  have hsumm : Summable (fun m : ℕ => (1 / (m : ℝ)) ^ 2) := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    refine h.congr fun m => ?_
    rw [one_div_pow]
  have hcauchy_real : CauchySeq (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), (1 / (m : ℝ)) ^ 2) :=
    hsumm.hasSum.tendsto_sum_nat.cauchySeq.comp_tendsto (tendsto_add_atTop_nat 1)
  have hcauchy : CauchySeq q31 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hcauchy_real
    obtain ⟨N, hN⟩ := hcauchy_real (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
    · rw [dist_comm]
      exact this M₂ hM₂ M₁ hM₁ (le_of_not_ge hle)
    rw [dist_eq_norm]
    have hdiff : q31 M₂ - q31 M₁ =
        ∑ m ∈ Finset.Ioc M₁ M₂, ((1 / (m : ℝ) : ℝ) : ℂ) • q16 (3 ^ m : ℤ) := by
      simp only [q31]
      have hsub : Finset.Icc 1 M₁ ⊆ Finset.Icc 1 M₂ := Finset.Icc_subset_Icc_right hle
      have hsdiff : Finset.Icc 1 M₂ \ Finset.Icc 1 M₁ = Finset.Ioc M₁ M₂ := by
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]
    rw [← norm_neg, neg_sub, hdiff]
    have hbound := q33 (s := Finset.Ioc M₁ M₂)
      (fun m => ((1 / (m : ℝ) : ℝ) : ℂ))
    have hsq_le : ∑ m ∈ Finset.Ioc M₁ M₂, ‖((1 / (m : ℝ) : ℝ) : ℂ)‖ ^ 2 < ε ^ 2 := by
      have hsum_eq : ∑ m ∈ Finset.Ioc M₁ M₂, ‖((1 / (m : ℝ) : ℝ) : ℂ)‖ ^ 2 =
          (∑ m ∈ Finset.range (M₂ + 1), (1 / (m : ℝ)) ^ 2) -
            (∑ m ∈ Finset.range (M₁ + 1), (1 / (m : ℝ)) ^ 2) := by
        have hrsub : Finset.range (M₁ + 1) ⊆ Finset.range (M₂ + 1) :=
          Finset.range_mono (by omega)
        have hrsdiff : Finset.range (M₂ + 1) \ Finset.range (M₁ + 1) = Finset.Ioc M₁ M₂ := by
          ext m
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
          omega
        rw [← Finset.sum_sdiff hrsub, hrsdiff, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hsum_eq]
      have hdist := hN M₂ hM₂ M₁ hM₁
      rw [Real.dist_eq] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    calc ‖∑ m ∈ Finset.Ioc M₁ M₂, ((1 / (m : ℝ) : ℝ) : ℂ) • q16 (3 ^ m : ℤ)‖
        ≤ Real.sqrt (∑ m ∈ Finset.Ioc M₁ M₂, ‖((1 / (m : ℝ) : ℝ) : ℂ)‖ ^ 2) := hbound
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq_le
      _ = ε := Real.sqrt_sq hε.le
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, mem_closure_of_tendsto hg (Filter.Eventually.of_forall q32),
    ?_, ?_⟩
  · intro m hm
    have hlim := q15 hg (3 ^ m : ℤ)
    have hev : ∀ᶠ M in atTop,
        fourierCoeff (T := (1 : ℝ)) (q31 M : Torus → ℂ) (3 ^ m : ℤ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop m] with M hM
      simp only [q31]
      rw [q13, Finset.sum_eq_single m]
      · rw [fourierCoeff_congr_ae (Lp.coeFn_smul _ _), fourierCoeff.const_smul,
          fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 1 (3 ^ m : ℤ)),
          fourierCoeff_fourier]
        simp
      · intro r _ hrm
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul _ _), fourierCoeff.const_smul,
          fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 1 (3 ^ r : ℤ)),
          fourierCoeff_fourier]
        have hpow : (3 ^ m : ℤ) ≠ (3 ^ r : ℤ) := fun heq =>
          hrm ((Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Int.ofNat.inj heq)).symm)
        simp [Pi.single_eq_of_ne hpow]
      · intro hm'; exact False.elim (hm' (Finset.mem_Icc.mpr ⟨hm, hM⟩))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  · intro k hk
    have hlim := q15 hg k
    have hzero : ∀ M : ℕ,
        fourierCoeff (T := (1 : ℝ)) (q31 M : Torus → ℂ) k = 0 := by
      intro M
      simp only [q31]
      rw [q13]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [fourierCoeff_congr_ae (Lp.coeFn_smul _ _), fourierCoeff.const_smul,
        fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 1 (3 ^ r : ℤ)),
        fourierCoeff_fourier]
      have hne : k ≠ (3 ^ r : ℤ) := hk r (Finset.mem_Icc.mp hr).1
      simp [Pi.single_eq_of_ne hne]
    simp_rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Section 3: Balanced ternary uniqueness and Riesz products -/

private def q35 (b : Bool) : ℝ := if b then 1 else -1

private lemma q36 (b : Bool) : q35 b ^ 2 = 1 := by
  cases b <;> norm_num [q35]

private lemma q37 (b : Bool) : q35 (!b) = -q35 b := by
  cases b <;> norm_num [q35]

private lemma q38 (b : Bool) : |q35 b| = 1 := by
  cases b <;> norm_num [q35]

private def q39 (d : Fin 3) : ℤ :=
  match d with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

private lemma q40 : Function.Injective q39 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [q39]

private lemma q41 (d : Fin 3) : |q39 d| ≤ 1 := by
  fin_cases d <;> norm_num [q39]

private def q42 {M : ℕ} (a : Fin M → Fin 3) : ℤ :=
  ∑ m : Fin M, q39 (a m) * (3 ^ (m.1 + 1) : ℤ)

private lemma q43 {M : ℕ} (a : Fin (M + 1) → Fin 3) :
    q42 a = q39 (a 0) * 3 + 3 * q42 (fun m : Fin M => a m.succ) := by
  simp only [q42, Fin.sum_univ_succ, Fin.val_zero, zero_add, pow_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ']
  ring

private lemma q44 {M : ℕ} : Function.Injective (q42 (M := M)) := by
  induction M with
  | zero =>
    intro a b _
    ext m
    exact Fin.elim0 m
  | succ M ih =>
    intro a b hab
    rw [q43, q43] at hab
    have hdiv3 : (3 : ℤ) ∣ q39 (a 0) - q39 (b 0) := by
      have hdiv_sub : (3 : ℤ) ∣ q42 (fun m : Fin M => b m.succ) -
          q42 (fun m : Fin M => a m.succ) := by
        refine dvd_sub ?_ ?_
        · refine Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        · refine Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      obtain ⟨q, hq⟩ := hdiv_sub
      refine ⟨q, ?_⟩
      linarith
    have h0 : a 0 = b 0 := by
      have hda := q41 (a 0)
      have hdb := q41 (b 0)
      obtain ⟨q, hq⟩ := hdiv3
      have hq0 : q = 0 := by
        have hlt : |q39 (a 0) - q39 (b 0)| ≤ 2 := by
          calc |q39 (a 0) - q39 (b 0)|
              ≤ |q39 (a 0)| + |q39 (b 0)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add hda hdb
            _ = 2 := by norm_num
        rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hlt
        have hq_nn : 0 ≤ |q| := abs_nonneg q
        have habsq : |q| = 0 := by omega
        exact abs_eq_zero.mp habsq
      rw [hq0, mul_zero] at hq
      exact q40 (sub_eq_zero.mp hq)
    have htail : (fun m : Fin M => a m.succ) = (fun m : Fin M => b m.succ) := by
      apply ih
      rw [h0] at hab
      linarith
    ext1 m
    exact Fin.cases h0 (fun j => congrFun htail j) m

private lemma q45 {M : ℕ} (a : Fin M → Fin 3) :
    2 * |q42 a| + 3 ≤ (3 ^ (M + 1) : ℤ) := by
  induction M with
  | zero =>
    simp [q42]
  | succ M ih =>
    rw [q43]
    have hih := ih (fun m : Fin M => a m.succ)
    have hda := q41 (a 0)
    have htri : |q39 (a 0) * 3 + 3 * q42 (fun m : Fin M => a m.succ)| ≤
        3 + 3 * |q42 (fun m : Fin M => a m.succ)| := by
      calc |q39 (a 0) * 3 + 3 * q42 (fun m : Fin M => a m.succ)|
          ≤ |q39 (a 0) * 3| + |3 * q42 (fun m : Fin M => a m.succ)| := abs_add_le _ _
        _ = |q39 (a 0)| * 3 + 3 * |q42 (fun m : Fin M => a m.succ)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
        _ ≤ 1 * 3 + 3 * |q42 (fun m : Fin M => a m.succ)| := by linarith
        _ = 3 + 3 * |q42 (fun m : Fin M => a m.succ)| := by ring
    have hpow : (3 ^ (M + 1 + 1) : ℤ) = 3 * (3 ^ (M + 1) : ℤ) := by
      rw [pow_succ']
    linarith

private lemma q46 {M : ℕ} (a : Fin M → Fin 3) :
    q42 a = 0 ↔ a = fun _ => 0 := by
  constructor
  · intro h
    apply q44
    rw [h]
    simp [q42, q39]
  · rintro rfl
    simp [q42, q39]

private lemma q47 {M : ℕ} (a : Fin M → Fin 3) (r : ℕ) (hr1 : 1 ≤ r) :
    q42 a = (3 ^ r : ℤ) ↔
      ∃ hrM : r ≤ M, a = Function.update (fun _ : Fin M => (0 : Fin 3)) ⟨r - 1, by omega⟩ 1 := by
  constructor
  · intro h
    have hrM : r ≤ M := by
      by_contra hgt
      push Not at hgt
      have hlt := q45 a
      have hpow_le : (3 ^ (M + 1) : ℤ) ≤ (3 ^ r : ℤ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega)
      have hpos : (0 : ℤ) < (3 ^ r : ℤ) := pow_pos (by norm_num : (0 : ℤ) < 3) r
      have habs : |q42 a| = (3 ^ r : ℤ) := by
        rw [h, abs_of_pos hpos]
      linarith
    refine ⟨hrM, ?_⟩
    apply q44
    rw [h]
    simp only [q42]
    rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin M)]
    · simp only [Function.update_self, q39, one_mul]
      congr 1
      omega
    · intro m _ hm
      simp [Function.update_of_ne hm, q39]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · rintro ⟨hrM, rfl⟩
    simp only [q42]
    rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin M)]
    · simp only [Function.update_self, q39, one_mul]
      congr 1
      omega
    · intro m _ hm
      simp [Function.update_of_ne hm, q39]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

private def q48 {M : ℕ} (ε : Fin M → Bool) (m : Fin M) (d : Fin 3) : ℂ :=
  match d with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ((q35 (ε m) / 2 : ℝ) : ℂ)
  | ⟨2, _⟩ => ((q35 (ε m) / 2 : ℝ) : ℂ)

private def q49 {M : ℕ} (ε : Fin M → Bool) (x : Torus) : ℂ :=
  ∏ m : Fin M,
    ∑ d : Fin 3, q48 ε m d * fourier (T := (1 : ℝ)) (q39 d * (3 ^ (m.1 + 1) : ℤ)) x

private lemma q50 {M : ℕ} (ε : Fin M → Bool) (x : Torus) :
    q49 ε x =
      ∑ a : Fin M → Fin 3,
        (∏ m : Fin M, q48 ε m (a m)) *
          fourier (T := (1 : ℝ)) (q42 a) x := by
  unfold q49
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have hprod_fourier : ∀ (s : Finset (Fin M)) (f : Fin M → ℤ),
      ∏ m ∈ s, fourier (T := (1 : ℝ)) (f m) x = fourier (T := (1 : ℝ)) (∑ m ∈ s, f m) x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, Finset.sum_insert hm, ih, fourier_add]
  exact hprod_fourier Finset.univ (fun m => q39 (a m) * (3 ^ (m.1 + 1) : ℤ))

private lemma q51 {M : ℕ} (ε : Fin M → Bool) (x : Torus) :
    ∃ r : ℝ, 0 ≤ r ∧ q49 ε x = (r : ℂ) := by
  have hfactor : ∀ m : Fin M, ∃ r : ℝ, 0 ≤ r ∧
      (∑ d : Fin 3, q48 ε m d *
        fourier (T := (1 : ℝ)) (q39 d * (3 ^ (m.1 + 1) : ℤ)) x) = (r : ℂ) := by
    intro m
    let z : ℂ := fourier (T := (1 : ℝ)) (3 ^ (m.1 + 1) : ℤ) x
    refine ⟨1 + q35 (ε m) * z.re, ?_, ?_⟩
    · have hz : |z.re| ≤ 1 := by
        calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          _ = 1 := q5 _ _
      have hmul : |q35 (ε m) * z.re| ≤ 1 := by
        rw [abs_mul, q38, one_mul]
        exact hz
      linarith [(abs_le.mp hmul).1]
    · rw [Fin.sum_univ_three]
      simp only [q48, q39, zero_mul, fourier_zero, one_mul, neg_mul, fourier_neg]
      have hsum : z + starRingEnd ℂ z = (2 * z.re : ℂ) := by
        rw [Complex.add_conj]
        push_cast
        rfl
      have heq : (1 : ℂ) + ((q35 (ε m) / 2 : ℝ) : ℂ) * z +
          ((q35 (ε m) / 2 : ℝ) : ℂ) * starRingEnd ℂ z =
          ((1 + q35 (ε m) * z.re : ℝ) : ℂ) := by
        calc (1 : ℂ) + ((q35 (ε m) / 2 : ℝ) : ℂ) * z +
              ((q35 (ε m) / 2 : ℝ) : ℂ) * starRingEnd ℂ z
            = 1 + ((q35 (ε m) / 2 : ℝ) : ℂ) * (z + starRingEnd ℂ z) := by ring
          _ = 1 + ((q35 (ε m) / 2 : ℝ) : ℂ) * (2 * (z.re : ℂ)) := by rw [hsum]
          _ = ((1 + q35 (ε m) * z.re : ℝ) : ℂ) := by push_cast; ring
      exact heq
  choose r hr_nn hr_eq using hfactor
  refine ⟨∏ m : Fin M, r m, Finset.prod_nonneg fun m _ => hr_nn m, ?_⟩
  unfold q49
  simp_rw [hr_eq, Complex.ofReal_prod]

private lemma q52 {M : ℕ} (ε : Fin M → Bool) :
    Continuous (q49 ε) := by
  unfold q49
  refine continuous_finsetProd _ fun m _ => continuous_finsetSum _ fun d _ => ?_
  exact continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous

private lemma q53 {M : ℕ} (ε : Fin M → Bool) :
    ∫ x : Torus, q49 ε x ∂μ = 1 := by
  simp_rw [q50]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single (fun _ : Fin M => (0 : Fin 3))]
    · rw [integral_const_mul, (q46 _).mpr rfl, q7, if_pos rfl]
      simp [q48]
    · intro a _ ha
      rw [integral_const_mul, q7]
      have hne : q42 a ≠ 0 := fun h0 => ha ((q46 a).mp h0)
      simp [hne]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · intro a _
    exact (continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma q54 {M : ℕ} (ε : Fin M → Bool) :
    ∫ x : Torus, ‖q49 ε x‖ ∂μ = 1 := by
  have hpoint : ∀ x : Torus, ‖q49 ε x‖ = (q49 ε x).re := by
    intro x
    obtain ⟨r, hr, hrx⟩ := q51 ε x
    rw [hrx, Complex.norm_real, Real.norm_of_nonneg hr, Complex.ofReal_re]
  simp_rw [hpoint]
  have hint : Integrable (q49 ε) μ :=
    (q52 ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  change ∫ x : Torus, (q49 ε x).re ∂μ = (∫ x : Torus, q49 ε x ∂μ).re at hre
  rw [hre, q53, Complex.one_re]

private lemma q55 {M : ℕ} (ε : Fin M → Bool) (f : L1Circle)
    (hsupp : ∀ k : ℤ, (∀ r : ℕ, 1 ≤ r → k ≠ (3 ^ r : ℤ)) →
      fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k = 0)
    (x : Torus) :
    ∫ y : Torus, (f : Torus → ℂ) y * q49 ε (x - y) ∂μ =
      (1 / 2 : ℂ) * ∑ m : Fin M,
        (q35 (ε m) : ℂ) *
          fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ) *
          fourier (T := (1 : ℝ)) (3 ^ (m.1 + 1) : ℤ) x := by
  have h1 : ∀ y : Torus,
      (f : Torus → ℂ) y * q49 ε (x - y) =
        ∑ a : Fin M → Fin 3,
          ((∏ m : Fin M, q48 ε m (a m)) * fourier (T := (1 : ℝ)) (q42 a) x) *
            (fourier (T := (1 : ℝ)) (-(q42 a)) y * (f : Torus → ℂ) y) := by
    intro y
    rw [q50, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [q4]
    ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · have hterm : ∀ a : Fin M → Fin 3,
        ∫ y : Torus,
          ((∏ m : Fin M, q48 ε m (a m)) * fourier (T := (1 : ℝ)) (q42 a) x) *
            (fourier (T := (1 : ℝ)) (-(q42 a)) y * (f : Torus → ℂ) y) ∂μ =
        (∏ m : Fin M, q48 ε m (a m)) *
          fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (q42 a) *
          fourier (T := (1 : ℝ)) (q42 a) x := by
      intro a
      rw [integral_const_mul]
      change _ * fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (q42 a) = _
      ring
    simp_rw [hterm]
    let emb : Fin M → (Fin M → Fin 3) := fun m => Function.update (fun _ => 0) m 1
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ heq
      have h1 := congrFun heq m₁
      by_contra hne
      simp [emb, Function.update_of_ne hne] at h1
    let S_emb : Finset (Fin M → Fin 3) := Finset.univ.image emb
    rw [← Finset.sum_subset (Finset.subset_univ S_emb)]
    · rw [Finset.sum_image (fun m₁ _ m₂ _ h => hemb_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hts : q42 (emb m) = (3 ^ (m.1 + 1) : ℤ) := by
        refine (q47 (emb m) (m.1 + 1) (Nat.succ_pos m.1)).mpr ⟨by omega, ?_⟩
        ext i
        simp [emb]
      have hprod : ∏ r : Fin M, q48 ε r (emb m r) = ((q35 (ε m) / 2 : ℝ) : ℂ) := by
        rw [Finset.prod_eq_single m]
        · simp [emb, q48]
        · intro r _ hrm
          simp [emb, Function.update_of_ne hrm, q48]
        · intro hm; exact False.elim (hm (Finset.mem_univ m))
      rw [hts, hprod]
      push_cast
      ring
    · intro a _ ha
      have hfc0 : fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (q42 a) = 0 := by
        refine hsupp (q42 a) fun r hr1 heq => ?_
        obtain ⟨hrM, rfl⟩ := (q47 a r hr1).mp heq
        exact ha (Finset.mem_image.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      rw [hfc0, mul_zero, zero_mul]
  · intro a _
    exact ((q1 f).fourier_smul (-(q42 a))).const_mul _

/-! ### Section 4: Elementary complex Khintchine inequality -/

private def q56 {M : ℕ} (F : (Fin M → Bool) → ℝ) : ℝ :=
  ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε : Fin M → Bool, F ε

private lemma q57 {M : ℕ} (m : Fin M) {E : Type*}
    [AddCommGroup E] [Module ℚ E]
    (F : (Fin M → Bool) → E)
    (hflip : ∀ ε : Fin M → Bool, F (Function.update ε m (!ε m)) = -F ε) :
    ∑ ε : Fin M → Bool, F ε = 0 := by
  let flip : (Fin M → Bool) → (Fin M → Bool) := fun ε => Function.update ε m (!ε m)
  have hinv : ∀ ε, flip (flip ε) = ε := by
    intro ε
    ext i
    by_cases hi : i = m
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hsum : ∑ ε : Fin M → Bool, F ε = ∑ ε : Fin M → Bool, F (flip ε) := by
    refine Finset.sum_bij (fun ε _ => flip ε) (fun _ _ => Finset.mem_univ _)
      (fun ε₁ _ ε₂ _ h => by rw [← hinv ε₁, ← hinv ε₂, h])
      (fun ε _ => ⟨flip ε, Finset.mem_univ _, hinv ε⟩) (fun ε _ => by rw [hinv])
  have hneg : ∑ ε : Fin M → Bool, F (flip ε) = -(∑ ε : Fin M → Bool, F ε) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ε _ => hflip ε
  have h2 : (2 : ℚ) • (∑ ε : Fin M → Bool, F ε) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hsum.trans hneg)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma q58 (w : ℂ) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']

private lemma q59 {M : ℕ} (z : Fin M → ℂ) :
    q56 (fun ε : Fin M → Bool => ‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖ ^ 2) =
      ∑ m : Fin M, ‖z m‖ ^ 2 := by
  have hnorm : ∀ ε : Fin M → Bool,
      ((‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : Fin M, ∑ r : Fin M,
          ((q35 (ε m) * q35 (ε r) : ℝ) : ℂ) * (z m * starRingEnd ℂ (z r)) := by
    intro ε
    rw [q58]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hC : ((∑ ε : Fin M → Bool, ‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖ ^ 2 : ℝ) : ℂ) =
      ((2 ^ M : ℕ) : ℂ) * ∑ m : Fin M, ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ m : Fin M,
        ∑ ε : Fin M → Bool, ∑ r : Fin M,
          ((q35 (ε m) * q35 (ε r) : ℝ) : ℂ) * (z m * starRingEnd ℂ (z r)) =
        ((2 ^ M : ℕ) : ℂ) * ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
      intro m
      rw [Finset.sum_comm, Finset.sum_eq_single m]
      · have hsq : ∀ ε : Fin M → Bool,
            ((q35 (ε m) * q35 (ε m) : ℝ) : ℂ) * (z m * starRingEnd ℂ (z m)) =
              ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
          intro ε
          have h1 : q35 (ε m) * q35 (ε m) = 1 := by rw [← sq, q36]
          rw [h1, Complex.ofReal_one, one_mul, ← q58]
        simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
      · intro r _ hrm
        refine q57 m _ fun ε => ?_
        simp only [Function.update_self, Function.update_of_ne hrm, q37, neg_mul,
          Complex.ofReal_neg, neg_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ m))
    simp_rw [hswap, ← Finset.mul_sum]
  have hR := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at hR
  unfold q56
  rw [hR, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma q60 {M : ℕ} (z : Fin M → ℂ) :
    q56 (fun ε : Fin M → Bool => ‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖ ^ 4) ≤
      3 * (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by
  let S : (Fin M → Bool) → ℂ := fun ε => ∑ m : Fin M, (q35 (ε m) : ℂ) * z m
  have hexpand : ∀ ε : Fin M → Bool,
      ((‖S ε‖ ^ 4 : ℝ) : ℂ) =
        ∑ p : Fin M × Fin M × Fin M × Fin M,
          ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ) *
            (z p.1 * starRingEnd ℂ (z p.2.1) * z p.2.2.1 * starRingEnd ℂ (z p.2.2.2)) := by
    intro ε
    have h4 : ((‖S ε‖ ^ 4 : ℝ) : ℂ) = (S ε * starRingEnd ℂ (S ε)) * (S ε * starRingEnd ℂ (S ε)) := by
      calc ((‖S ε‖ ^ 4 : ℝ) : ℂ) = ((‖S ε‖ ^ 2 * ‖S ε‖ ^ 2 : ℝ) : ℂ) := by congr 1; ring
        _ = ((‖S ε‖ ^ 2 : ℝ) : ℂ) * ((‖S ε‖ ^ 2 : ℝ) : ℂ) := Complex.ofReal_mul _ _
        _ = _ := by rw [q58]
    have hS2 : S ε * starRingEnd ℂ (S ε) =
        ∑ a : Fin M, ∑ b : Fin M,
          ((q35 (ε a) * q35 (ε b) : ℝ) : ℂ) * (z a * starRingEnd ℂ (z b)) := by
      simp only [S, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [h4, hS2]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.ofReal_mul]
    ring
  let paired : Finset (Fin M × Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun p =>
      (p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2) ∨
      (p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1) ∨
      (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2)
  have hvanish : ∀ p : Fin M × Fin M × Fin M × Fin M, p ∉ paired →
      ∑ ε : Fin M → Bool,
        ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ) = 0 := by
    intro ⟨a, b, c, d⟩ hp
    simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hp
    rcases hp with ⟨h1, h2, h3⟩
    have hex_odd : ∃ m : Fin M,
        (if a = m then (1 : ℕ) else 0) + (if b = m then 1 else 0) +
        (if c = m then 1 else 0) + (if d = m then 1 else 0) = 1 ∨
        (if a = m then (1 : ℕ) else 0) + (if b = m then 1 else 0) +
        (if c = m then 1 else 0) + (if d = m then 1 else 0) = 3 := by
      by_cases hab : a = b
      · refine ⟨c, ?_⟩
        have hcd : c ≠ d := h1 hab
        by_cases hac : a = c
        · right; subst hab; subst hac; simp [hcd.symm]
        · have hbc : b ≠ c := fun h => hac (hab.trans h)
          left; simp [hac, hbc, hcd.symm]
      · by_cases hac : a = c
        · refine ⟨b, ?_⟩
          have hbd : b ≠ d := h3 hac
          by_cases hcb : c = b
          · exact False.elim (hab (hac.trans hcb))
          · left; simp [hab, hcb, hbd.symm]
        · by_cases had : a = d
          · refine ⟨b, ?_⟩
            have hbc : b ≠ c := h2 had
            have hdb : d ≠ b := fun h => hab (had.trans h)
            left; simp [hab, hbc.symm, hdb]
          · refine ⟨a, ?_⟩
            left; simp [Ne.symm hab, Ne.symm hac, Ne.symm had]
    obtain ⟨m, hm⟩ := hex_odd
    refine q57 m _ fun ε => ?_
    have hstep : ∀ i : Fin M,
        q35 (Function.update ε m (!ε m) i) = (if i = m then -1 else 1) * q35 (ε i) := by
      intro i
      by_cases hi : i = m
      · subst hi; simp [q37]
      · simp [hi]
    simp_rw [hstep]
    have hsign_prod :
        (if a = m then (-1 : ℝ) else 1) * (if b = m then -1 else 1) *
        (if c = m then -1 else 1) * (if d = m then -1 else 1) = -1 := by
      by_cases ha : a = m <;> by_cases hb : b = m <;> by_cases hc : c = m <;> by_cases hd : d = m <;>
        simp_all
    have hreal :
        ((if a = m then (-1 : ℝ) else 1) * q35 (ε a)) *
        ((if b = m then -1 else 1) * q35 (ε b)) *
        ((if c = m then -1 else 1) * q35 (ε c)) *
        ((if d = m then -1 else 1) * q35 (ε d)) =
        -(q35 (ε a) * q35 (ε b) * q35 (ε c) * q35 (ε d)) := by
      calc _ = ((if a = m then (-1 : ℝ) else 1) * (if b = m then -1 else 1) *
                (if c = m then -1 else 1) * (if d = m then -1 else 1)) *
                (q35 (ε a) * q35 (ε b) * q35 (ε c) * q35 (ε d)) := by ring
        _ = (-1) * (q35 (ε a) * q35 (ε b) * q35 (ε c) * q35 (ε d)) := by rw [hsign_prod]
        _ = _ := by ring
    rw [hreal, Complex.ofReal_neg]
  have hsum_eq :
      ((∑ ε : Fin M → Bool, ‖S ε‖ ^ 4 : ℝ) : ℂ) =
        ∑ p ∈ paired,
          (∑ ε : Fin M → Bool,
            ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)) *
          (z p.1 * starRingEnd ℂ (z p.2.1) * z p.2.2.1 * starRingEnd ℂ (z p.2.2.2)) := by
    rw [Complex.ofReal_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ paired)]
    intro p _ hp
    rw [hvanish p hp, zero_mul]
  have hnorm_le :
      ∑ ε : Fin M → Bool, ‖S ε‖ ^ 4 ≤
        ((2 ^ M : ℕ) : ℝ) * ∑ p ∈ paired, ‖z p.1‖ * ‖z p.2.1‖ * ‖z p.2.2.1‖ * ‖z p.2.2.2‖ := by
    have hnn : 0 ≤ ∑ ε : Fin M → Bool, ‖S ε‖ ^ 4 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ ε : Fin M → Bool, ‖S ε‖ ^ 4
        = ‖((∑ ε : Fin M → Bool, ‖S ε‖ ^ 4 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ p ∈ paired,
            (∑ ε : Fin M → Bool,
              ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)) *
            (z p.1 * starRingEnd ℂ (z p.2.1) * z p.2.2.1 * starRingEnd ℂ (z p.2.2.2))‖ := by
          rw [hsum_eq]
      _ ≤ ∑ p ∈ paired,
            ‖(∑ ε : Fin M → Bool,
              ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)) *
            (z p.1 * starRingEnd ℂ (z p.2.1) * z p.2.2.1 * starRingEnd ℂ (z p.2.2.2))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ paired,
            ((2 ^ M : ℕ) : ℝ) * (‖z p.1‖ * ‖z p.2.1‖ * ‖z p.2.2.1‖ * ‖z p.2.2.2‖) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ‖∑ ε : Fin M → Bool,
                  ((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)‖
              ≤ ∑ ε : Fin M → Bool,
                  ‖((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)‖ :=
                norm_sum_le _ _
            _ = ((2 ^ M : ℕ) : ℝ) := by
                have h1 : ∀ ε : Fin M → Bool,
                    ‖((q35 (ε p.1) * q35 (ε p.2.1) * q35 (ε p.2.2.1) * q35 (ε p.2.2.2) : ℝ) : ℂ)‖ = 1 := by
                  intro ε
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                    q38, q38, q38, q38]
                  norm_num
                simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = ((2 ^ M : ℕ) : ℝ) * ∑ p ∈ paired, ‖z p.1‖ * ‖z p.2.1‖ * ‖z p.2.2.1‖ * ‖z p.2.2.2‖ := by
          rw [Finset.mul_sum]
  let E1 : Finset (Fin M × Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun p => p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2
  let E2 : Finset (Fin M × Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun p => p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1
  let E3 : Finset (Fin M × Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2
  have hsub : paired ⊆ E1 ∪ (E2 ∪ E3) := by
    intro p hp
    simp only [paired, E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    exact hp
  let w : Fin M × Fin M × Fin M × Fin M → ℝ :=
    fun p => ‖z p.1‖ * ‖z p.2.1‖ * ‖z p.2.2.1‖ * ‖z p.2.2.2‖
  have hw_nn : ∀ p, 0 ≤ w p := fun p => by positivity
  have hsq_prod : (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 =
      ∑ q : Fin M × Fin M, ‖z q.1‖ ^ 2 * ‖z q.2‖ ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  have hsum_E1 : ∑ p ∈ E1, w p = (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by
    rw [hsq_prod]
    symm
    refine Finset.sum_bij (fun q _ => (q.1, q.1, q.2, q.2))
      (fun q _ => by simp [E1])
      (fun q₁ _ q₂ _ h => Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.2.1) h))
      (fun p hp => by
        simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.1, p.2.2.1), Finset.mem_univ _, ?_⟩
        ext <;> simp [hp.1, hp.2])
      (fun q _ => by simp only [w]; ring)
  have hsum_E2 : ∑ p ∈ E2, w p = (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by
    rw [hsq_prod]
    symm
    refine Finset.sum_bij (fun q _ => (q.1, q.2, q.2, q.1))
      (fun q _ => by simp [E2])
      (fun q₁ _ q₂ _ h => Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h))
      (fun p hp => by
        simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.1, p.2.1), Finset.mem_univ _, ?_⟩
        ext <;> simp [hp.1, hp.2])
      (fun q _ => by simp only [w]; ring)
  have hsum_E3 : ∑ p ∈ E3, w p = (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by
    rw [hsq_prod]
    symm
    refine Finset.sum_bij (fun q _ => (q.1, q.2, q.1, q.2))
      (fun q _ => by simp [E3])
      (fun q₁ _ q₂ _ h => Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h))
      (fun p hp => by
        simp only [E3, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.1, p.2.1), Finset.mem_univ _, ?_⟩
        ext <;> simp [hp.1, hp.2])
      (fun q _ => by simp only [w]; ring)
  have hsum_union : ∀ A B : Finset (Fin M × Fin M × Fin M × Fin M),
      ∑ p ∈ A ∪ B, w p ≤ (∑ p ∈ A, w p) + ∑ p ∈ B, w p := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    have hnn : 0 ≤ ∑ p ∈ A ∩ B, w p := Finset.sum_nonneg fun p _ => hw_nn p
    linarith
  have hpaired_le : ∑ p ∈ paired, w p ≤ 3 * (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by
    calc ∑ p ∈ paired, w p
        ≤ ∑ p ∈ E1 ∪ (E2 ∪ E3), w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw_nn p)
      _ ≤ (∑ p ∈ E1, w p) + ∑ p ∈ E2 ∪ E3, w p := hsum_union E1 (E2 ∪ E3)
      _ ≤ (∑ p ∈ E1, w p) + ((∑ p ∈ E2, w p) + ∑ p ∈ E3, w p) :=
          add_le_add le_rfl (hsum_union E2 E3)
      _ = 3 * (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := by rw [hsum_E1, hsum_E2, hsum_E3]; ring
  unfold q56
  have hpos : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
  calc ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε : Fin M → Bool, ‖S ε‖ ^ 4
      ≤ ((2 ^ M : ℕ) : ℝ)⁻¹ * (((2 ^ M : ℕ) : ℝ) * ∑ p ∈ paired, w p) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hpos.le)
    _ = ∑ p ∈ paired, w p := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ 3 * (∑ m : Fin M, ‖z m‖ ^ 2) ^ 2 := hpaired_le

private lemma q61 {M : ℕ} (z : Fin M → ℂ) :
    ∑ m : Fin M, ‖z m‖ ^ 2 ≤
      3 * (q56 (fun ε : Fin M → Bool => ‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖)) ^ 2 := by
  let X : (Fin M → Bool) → ℝ := fun ε => ‖∑ m : Fin M, (q35 (ε m) : ℂ) * z m‖
  have hX_nn : ∀ ε, 0 ≤ X ε := fun ε => norm_nonneg _
  let E1 : ℝ := q56 X
  let E2 : ℝ := q56 (fun ε => X ε ^ 2)
  let E3 : ℝ := q56 (fun ε => X ε ^ 3)
  let E4 : ℝ := q56 (fun ε => X ε ^ 4)
  have hE2_eq : E2 = ∑ m : Fin M, ‖z m‖ ^ 2 := q59 z
  have hE4_le : E4 ≤ 3 * E2 ^ 2 := by
    rw [hE2_eq]
    exact q60 z
  have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : Fin M → Bool => Real.sqrt (X ε))
      (fun ε : Fin M → Bool => X ε * Real.sqrt (X ε))
    have hlhs : ∑ ε : Fin M → Bool, Real.sqrt (X ε) * (X ε * Real.sqrt (X ε)) =
        ∑ ε : Fin M → Bool, X ε ^ 2 := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hsq : Real.sqrt (X ε) * Real.sqrt (X ε) = X ε := Real.mul_self_sqrt (hX_nn ε)
      calc Real.sqrt (X ε) * (X ε * Real.sqrt (X ε))
          = X ε * (Real.sqrt (X ε) * Real.sqrt (X ε)) := by ring
        _ = X ε * X ε := by rw [hsq]
        _ = X ε ^ 2 := (sq _).symm
    have hr1 : ∑ ε : Fin M → Bool, Real.sqrt (X ε) ^ 2 = ∑ ε : Fin M → Bool, X ε :=
      Finset.sum_congr rfl fun ε _ => Real.sq_sqrt (hX_nn ε)
    have hr2 : ∑ ε : Fin M → Bool, (X ε * Real.sqrt (X ε)) ^ 2 = ∑ ε : Fin M → Bool, X ε ^ 3 := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [mul_pow, Real.sq_sqrt (hX_nn ε)]
      ring
    rw [hlhs, hr1, hr2] at h
    have hpos : (0 : ℝ) ≤ (((2 ^ M : ℕ) : ℝ)⁻¹) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h hpos
    simpa only [E1, E2, E3, q56, mul_pow, ← mul_assoc] using
      (by linarith : (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 2) ^ 2 ≤
        (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε) * (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 3))
  have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : Fin M → Bool => X ε)
      (fun ε : Fin M → Bool => X ε ^ 2)
    have hlhs : ∑ ε : Fin M → Bool, X ε * X ε ^ 2 = ∑ ε : Fin M → Bool, X ε ^ 3 :=
      Finset.sum_congr rfl fun ε _ => by ring
    have hr2 : ∑ ε : Fin M → Bool, (X ε ^ 2) ^ 2 = ∑ ε : Fin M → Bool, X ε ^ 4 :=
      Finset.sum_congr rfl fun ε _ => by ring
    rw [hlhs, hr2] at h
    have hpos : (0 : ℝ) ≤ (((2 ^ M : ℕ) : ℝ)⁻¹) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h hpos
    have : (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 3) ^ 2 ≤
        (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 2) * (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 4) := by
      calc (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 3) ^ 2
          = (((2 ^ M : ℕ) : ℝ)⁻¹) ^ 2 * (∑ ε, X ε ^ 3) ^ 2 := by ring
        _ ≤ (((2 ^ M : ℕ) : ℝ)⁻¹) ^ 2 * ((∑ ε, X ε ^ 2) * ∑ ε, X ε ^ 4) := hmul
        _ = (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 2) * (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ ε, X ε ^ 4) := by
            ring
    exact this
  rw [← hE2_eq]
  by_cases hE20 : E2 = 0
  · rw [hE20]; positivity
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne (by rw [hE2_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hE20)
    have hE1_nn : 0 ≤ E1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => hX_nn ε)
    have hE3_nn : 0 ≤ E3 := mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => pow_nonneg (hX_nn ε) 3)
    have h4 : E2 ^ 4 ≤ 3 * E1 ^ 2 * E2 ^ 3 := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = E1 ^ 2 * E3 ^ 2 := by ring
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE4_le hE2_pos.le) (sq_nonneg _)
        _ = 3 * E1 ^ 2 * E2 ^ 3 := by ring
    have hpow_pos : 0 < E2 ^ 3 := pow_pos hE2_pos 3
    nlinarith

/-! ### Section 5: Lacunary `L¹` coefficient bound and main disproof -/

private lemma q62 {M : ℕ} (f : L1Circle)
    (hsupp : ∀ k : ℤ, (∀ r : ℕ, 1 ≤ r → k ≠ (3 ^ r : ℤ)) →
      fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) k = 0) :
    ∑ m : Fin M, ‖fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ)‖ ^ 2 ≤
      12 * ‖f‖ ^ 2 := by
  let P : (Fin M → Bool) → Torus → ℂ := fun ε x =>
    (1 / 2 : ℂ) * ∑ m : Fin M,
      (q35 (ε m) : ℂ) *
        fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ) *
        fourier (T := (1 : ℝ)) (3 ^ (m.1 + 1) : ℤ) x
  have hP_int_le : ∀ ε : Fin M → Bool, ∫ x : Torus, ‖P ε x‖ ∂μ ≤ ‖f‖ := by
    intro ε
    have hP_eq : ∀ x : Torus, P ε x = ∫ y : Torus, (f : Torus → ℂ) y * q49 ε (x - y) ∂μ :=
      fun x => (q55 ε f hsupp x).symm
    have hbound : ∀ x : Torus,
        ‖P ε x‖ ≤ ∫ y : Torus, ‖(f : Torus → ℂ) y‖ * ‖q49 ε (x - y)‖ ∂μ := by
      intro x
      rw [hP_eq x]
      calc ‖∫ y : Torus, (f : Torus → ℂ) y * q49 ε (x - y) ∂μ‖
          ≤ ∫ y : Torus, ‖(f : Torus → ℂ) y * q49 ε (x - y)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : Torus, ‖(f : Torus → ℂ) y‖ * ‖q49 ε (x - y)‖ ∂μ := by
            simp_rw [norm_mul]
    have hint_R : Integrable (q49 ε) μ :=
      (q52 ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_prod : Integrable (fun p : Torus × Torus =>
        ‖(f : Torus → ℂ) p.2‖ * ‖q49 ε (p.1 - p.2)‖) (μ.prod μ) := by
      have h := (q1 f).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        hint_R.norm
      simpa only [ContinuousLinearMap.mul_apply'] using h
    have hP_cont : Continuous (P ε) := by
      refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
      exact continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous
    have hint_P : Integrable (fun x : Torus => ‖P ε x‖) μ :=
      hP_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ x : Torus, ‖P ε x‖ ∂μ
        ≤ ∫ x : Torus, ∫ y : Torus, ‖(f : Torus → ℂ) y‖ * ‖q49 ε (x - y)‖ ∂μ ∂μ :=
          integral_mono hint_P hint_prod.integral_prod_left hbound
      _ = ∫ y : Torus, ∫ x : Torus, ‖(f : Torus → ℂ) y‖ * ‖q49 ε (x - y)‖ ∂μ ∂μ :=
          integral_integral_swap hint_prod
      _ = ∫ y : Torus, ‖(f : Torus → ℂ) y‖ * (∫ z : Torus, ‖q49 ε z‖ ∂μ) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [integral_const_mul]
          congr 1
          exact integral_sub_right_eq_self (fun z : Torus => ‖q49 ε z‖) y
      _ = ‖f‖ := by
          rw [q54]
          simp only [mul_one]
          exact (L1.norm_eq_integral_norm f).symm
  let C : ℝ := ∑ m : Fin M, ‖fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ)‖ ^ 2
  have hpoint_kh : ∀ x : Torus,
      Real.sqrt ((1 / 4 : ℝ) * C) ≤ Real.sqrt 3 * q56 (fun ε : Fin M → Bool => ‖P ε x‖) := by
    intro x
    let z : Fin M → ℂ := fun m =>
      (1 / 2 : ℂ) * fourierCoeff (T := (1 : ℝ)) (f : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ) *
        fourier (T := (1 : ℝ)) (3 ^ (m.1 + 1) : ℤ) x
    have hP_z : ∀ ε : Fin M → Bool, P ε x = ∑ m : Fin M, (q35 (ε m) : ℂ) * z m := by
      intro ε
      simp only [P, z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hz_sum : ∑ m : Fin M, ‖z m‖ ^ 2 = (1 / 4 : ℝ) * C := by
      simp only [C, z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, norm_mul, q5, mul_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      ring
    have hkh := q61 z
    rw [hz_sum] at hkh
    simp_rw [← hP_z] at hkh
    have havg_nn : 0 ≤ q56 (fun ε : Fin M → Bool => ‖P ε x‖) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc Real.sqrt ((1 / 4 : ℝ) * C)
        ≤ Real.sqrt (3 * (q56 (fun ε : Fin M → Bool => ‖P ε x‖)) ^ 2) :=
          Real.sqrt_le_sqrt hkh
      _ = Real.sqrt 3 * q56 (fun ε : Fin M → Bool => ‖P ε x‖) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq havg_nn]
  have hint_avg : Integrable (fun x : Torus => q56 (fun ε : Fin M → Bool => ‖P ε x‖)) μ := by
    unfold q56
    refine (integrable_finsetSum _ fun ε _ => ?_).const_mul _
    have hP_cont : Continuous (P ε) := by
      refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
      exact continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous
    exact hP_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_step : Real.sqrt ((1 / 4 : ℝ) * C) ≤ Real.sqrt 3 * ‖f‖ := by
    calc Real.sqrt ((1 / 4 : ℝ) * C)
        = ∫ _x : Torus, Real.sqrt ((1 / 4 : ℝ) * C) ∂μ := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x : Torus, Real.sqrt 3 * q56 (fun ε : Fin M → Bool => ‖P ε x‖) ∂μ :=
          integral_mono (integrable_const _) (hint_avg.const_mul _) hpoint_kh
      _ = Real.sqrt 3 * ∫ x : Torus, q56 (fun ε : Fin M → Bool => ‖P ε x‖) ∂μ :=
          integral_const_mul _ _
      _ = Real.sqrt 3 * q56 (fun ε : Fin M → Bool => ∫ x : Torus, ‖P ε x‖ ∂μ) := by
          congr 1
          unfold q56
          rw [integral_const_mul, integral_finsetSum]
          intro ε _
          have hP_cont : Continuous (P ε) := by
            refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
            exact continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous
          exact hP_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ ≤ Real.sqrt 3 * q56 (fun _ : Fin M → Bool => ‖f‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          unfold q56
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => hP_int_le ε) (by positivity)
      _ = Real.sqrt 3 * ‖f‖ := by
          congr 1
          unfold q56
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (1 / 4 : ℝ) * C ≤ 3 * ‖f‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hint_step 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    exact h1
  linarith

private lemma main_proof : ¬ IsClosed positiveCone := by
  intro hclosed
  obtain ⟨g, hg_cl, hg_pow, hg_zero⟩ := q34
  have hg_mem : g ∈ positiveCone := hclosed.closure_eq ▸ hg_cl
  rcases hg_mem with ⟨n, f, hg_eq⟩
  have hcoeff : ∀ k : ℤ,
      fourierCoeff (T := (1 : ℝ)) (g : Torus → ℂ) k =
        ∑ j : Fin n, (((‖fourierCoeff (T := (1 : ℝ)) (f j : Torus → ℂ) k‖ ^ 2 : ℝ) : ℂ)) := by
    intro k
    rw [hg_eq, q13]
    refine Finset.sum_congr rfl fun j _ => q12 (f j) k
  have hsupp : ∀ j : Fin n, ∀ k : ℤ, (∀ r : ℕ, 1 ≤ r → k ≠ (3 ^ r : ℤ)) →
      fourierCoeff (T := (1 : ℝ)) (f j : Torus → ℂ) k = 0 := by
    intro j k hk
    have h0 := hcoeff k
    rw [hg_zero k hk] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at hre
    have hj0 : ‖fourierCoeff (T := (1 : ℝ)) (f j : Torus → ℂ) k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hre.symm j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  have hharm_bdd : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, (1 / ((m + 1 : ℕ) : ℝ)) ≤ 12 * ∑ j : Fin n, ‖f j‖ ^ 2 := by
    intro M
    have h1 : ∑ m ∈ Finset.range M, (1 / ((m + 1 : ℕ) : ℝ)) =
        ∑ m : Fin M, ∑ j : Fin n,
          ‖fourierCoeff (T := (1 : ℝ)) (f j : Torus → ℂ) (3 ^ (m.1 + 1) : ℤ)‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) M]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc := hcoeff (3 ^ (m.1 + 1) : ℤ)
      rw [hg_pow (m.1 + 1) (Nat.succ_pos m.1)] at hc
      have hre := congrArg Complex.re hc
      simpa only [Complex.ofReal_re, Complex.re_sum] using hre
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => q62 (f j) (hsupp j)
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨M, hM⟩ := htend (12 * ∑ j : Fin n, ‖f j‖ ^ 2 + 1)
  have hge := hM M le_rfl
  have hle := hharm_bdd M
  push_cast at hle
  linarith

end

end OMA.P_mo_416015

theorem OMA.solution : type_of% @OMA.S_mo_416015.main :=
  OMA.P_mo_416015.main_proof
