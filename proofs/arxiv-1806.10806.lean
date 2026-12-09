import OMAStatements.S_arxiv_1806_10806

/-!
The weighted geometric step is a positive mixture of weighted harmonic means.
The kernel has total mass one and first moment equal to the geometric weight.
A quadratic-form comparison at two vectors reflected around their midpoint
is preserved by harmonic minimization. Integration and induction then give
the comparison for the geometric mean of the list.

Weighted harmonic means are monotone in each argument by order reversal of
the positive inverse. The positive mixture and the recursion preserve this
monotonicity, so the infimum of the regularized quadratic forms is their
limit as the diagonal shift decreases to zero. On positive invertible inputs,
continuity of inversion and the functional calculus recovers the unshifted mean.
-/

open Filter Set MeasureTheory Real
open scoped Ring Topology NNReal InnerProductSpace

noncomputable section

universe v
namespace AlzerOperator
open OMA.S_arxiv_1806_10806

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma star_mul_mul_nonneg_of_nonneg {a : A} (ha : 0 ≤ a) (x : A) :
    0 ≤ star x * a * x :=
  star_left_conjugate_nonneg ha x

/-- Weighted quadratic minimization inequality for paired operator means. The two test
vectors are reflected around their midpoint. -/
def Paired (c a a' d : A) : Prop :=
  ∀ x y : A,
    star (x - y) * a * (x - y) + star x * d * x + (star x * c * y + star y * c * x)
      ≤ star (x + y) * a' * (x + y)

private lemma paired_leaf {a a' : A} (h : a ≤ a') : Paired (a + a') a a' (a' - a) := by
  intro x y
  rw [← sub_nonneg]
  convert star_mul_mul_nonneg_of_nonneg (sub_nonneg.mpr h) y using 1
  simp only [star_add, star_sub]
  noncomm_ring

private def harmonic (s : ℝ) (a b : A) : A :=
  Ring.inverse (s • Ring.inverse a + (1 - s) • Ring.inverse b)

private lemma strict_harmonic {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) : IsStrictlyPositive (harmonic s a b) := by
  have h₁ : IsStrictlyPositive (s • Ring.inverse a) := ha.ringInverse.smul hs
  exact (h₁.add_nonneg (smul_nonneg (sub_nonneg.mpr ht.le) hb.ringInverse.nonneg)).ringInverse

private def quad (a x : A) : A := star x * a * x

private lemma q_reflect {a : A} (ha : 0 ≤ a) (u c : A) :
    star u * (a * c) + star (a * c) * u ≤ quad a u + quad a c := by
  rw [← sub_nonneg]
  have hsa := IsSelfAdjoint.of_nonneg ha
  convert star_left_conjugate_nonneg ha (u - c) using 1
  simp only [quad, star_mul, star_sub, hsa.star_eq]
  noncomm_ring

private lemma harmonic_split {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) (z : A) :
    ∃ u v : A, s • u + (1 - s) • v = z ∧
      s • quad a u + (1 - s) • quad b v = quad (harmonic s a b) z ∧
      ∀ u' v', s • u' + (1 - s) • v' = z →
        quad (harmonic s a b) z ≤ s • quad a u' + (1 - s) • quad b v' := by
  let h := harmonic s a b
  let d := h * z
  let u := Ring.inverse a * d
  let v := Ring.inverse b * d
  have hh := strict_harmonic ha hb hs ht
  have hu : a * u = d := by simp [u, ← mul_assoc, Ring.mul_inverse_cancel _ ha.isUnit]
  have hv : b * v = d := by simp [v, ← mul_assoc, Ring.mul_inverse_cancel _ hb.isUnit]
  have hz : s • u + (1 - s) • v = z := by
    dsimp [u, v, d]
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, ← mul_assoc]
    dsimp [h, harmonic]
    rw [Ring.mul_inverse_cancel _ ((ha.ringInverse.smul hs).add_nonneg
      (smul_nonneg (sub_nonneg.mpr ht.le) hb.ringInverse.nonneg)).isUnit, one_mul]
  have q : ∀ a u : A, IsSelfAdjoint a → a * u = d → quad a u = star d * u := by
    intro a u hsa hdu
    rw [← hdu, star_mul, hsa.star_eq, quad]
  have hsh : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh.nonneg
  have hq : s • quad a u + (1 - s) • quad b v = quad h z := by
    calc
      _ = s • (star d * u) + (1 - s) • (star d * v) := by
        rw [q a u (IsSelfAdjoint.of_nonneg ha.nonneg) hu,
          q b v (IsSelfAdjoint.of_nonneg hb.nonneg) hv]
      _ = star d * (s • u + (1 - s) • v) := by simp only [mul_add, mul_smul_comm]
      _ = _ := by rw [hz]; simp [d, quad, hsh.star_eq]
  refine ⟨u, v, hz, hq, ?_⟩
  intro u' v' hz'
  have h₁ := q_reflect ha.nonneg u' u
  have h₂ := q_reflect hb.nonneg v' v
  rw [hu] at h₁
  rw [hv] at h₂
  have hsum := add_le_add (smul_le_smul_of_nonneg_left h₁ hs.le)
    (smul_le_smul_of_nonneg_left h₂ (sub_nonneg.mpr ht.le))
  have hr : star z * d + star d * z = quad h z + quad h z := by
    simp [d, quad, mul_assoc, hsh.star_eq]
  have hl : s • (star u' * d + star d * u') + (1 - s) • (star v' * d + star d * v') =
      star z * d + star d * z := by
    rw [← hz']
    simp only [star_add, star_smul, star_trivial, smul_add, add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
    abel
  rw [hl, hr] at hsum
  simp only [smul_add] at hsum
  have he : (s • quad a u' + s • quad a u) + ((1 - s) • quad b v' + (1 - s) • quad b v) =
      s • quad a u' + (1 - s) • quad b v' + quad h z := by rw [← hq]; abel
  rw [he] at hsum
  exact le_of_add_le_add_right hsum

private lemma paired_harmonic {c a a' d b b' e : A} (ha : Paired c a a' d) (hb : Paired c b b' e)
    (ha₀ : IsStrictlyPositive a) (ha₁ : IsStrictlyPositive a')
    (hb₀ : IsStrictlyPositive b) (hb₁ : IsStrictlyPositive b')
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    Paired c (harmonic s a b) (harmonic s a' b') (s • d + (1 - s) • e) := by
  intro x y
  obtain ⟨u, v, hp, he, _⟩ := harmonic_split ha₁ hb₁ hs ht (x + y)
  obtain ⟨_, _, _, _, hmin⟩ := harmonic_split ha₀ hb₀ hs ht (x - y)
  have hdiff : s • (u - x) + (1 - s) • (v - x) = y := by
    linear_combination (norm := module) hp
  have hm : s • (x - (u - x)) + (1 - s) • (x - (v - x)) = x - y := by
    linear_combination (norm := module) -hdiff
  have h₁ := ha x (u - x)
  have h₂ := hb x (v - x)
  rw [add_sub_cancel] at h₁ h₂
  have hsum := add_le_add (smul_le_smul_of_nonneg_left h₁ hs.le)
    (smul_le_smul_of_nonneg_left h₂ (sub_nonneg.mpr ht.le))
  change _ ≤ s • quad a' u + (1 - s) • quad b' v at hsum
  rw [he] at hsum
  have hterm : s • (star x * c * (u - x) + star (u - x) * c * x) +
      (1 - s) • (star x * c * (v - x) + star (v - x) * c * x) = star x * c * y + star y * c * x := by
    rw [← hdiff]
    simp only [star_add, star_smul, star_trivial, smul_add, add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
    abel
  calc
    quad (harmonic s a b) (x - y) + quad (s • d + (1 - s) • e) x +
        (star x * c * y + star y * c * x)
      ≤ (s • quad a (x - (u - x)) + (1 - s) • quad b (x - (v - x))) +
          quad (s • d + (1 - s) • e) x + (star x * c * y + star y * c * x) :=
        add_le_add_left (add_le_add_left (hmin _ _ hm) _) _
    _ ≤ quad (harmonic s a' b') (x + y) := by
      rw [← hterm]
      simp only [quad, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at hsum ⊢
      convert hsum using 1
      abel

private def weight (p t : ℝ) : ℝ := Real.rpowIntegrand₀₁ p t 1
private def harmonicWeight (t : ℝ) : ℝ := t / (t + 1)

private lemma scalar_moments {p : ℝ} (hp : p ∈ Ioo 0 1) (μ : Measure ℝ)
    (hμ : ∀ x ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ p = ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t x ∂μ) :
    IntegrableOn (weight p) (Ioi 0) μ ∧ (∫ t in Ioi 0, weight p t ∂μ) = 1 ∧
    IntegrableOn (fun t => weight p t * harmonicWeight t) (Ioi 0) μ ∧
    (∫ t in Ioi 0, weight p t * harmonicWeight t ∂μ) = p := by
  have hweight := (hμ 1 (by norm_num)).1
  have htotal : (∫ t in Ioi 0, weight p t ∂μ) = 1 := by
    simpa [weight] using (hμ 1 (by norm_num)).2.symm
  let ν := μ.restrict (Ioi 0)
  let F (x t : ℝ) := weight p t * ((t + 1) * x / (t + x))
  let F' (x t : ℝ) := weight p t * ((t + 1) * t / (t + x) ^ 2)
  have hpos : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hEq (x : ℝ) (hx : 0 < x) :
      F x =ᵐ[ν] (fun t => Real.rpowIntegrand₀₁ p t x) := by
    filter_upwards [hpos] with t ht
    dsimp [F, weight]
    rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le zero_le_one,
      Real.rpowIntegrand₀₁_eq_pow_div hp ht.le hx.le]
    field_simp
  have hs : Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
  have hmeas : ∀ᶠ x in 𝓝 (1 : ℝ), AEStronglyMeasurable (F x) ν := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change 0 < x at hx
    exact (hμ x hx.le).1.aestronglyMeasurable.congr (hEq x hx).symm
  have hzero : Integrable (F 1) ν := hweight.congr (hEq 1 zero_lt_one).symm
  have hF'meas : AEStronglyMeasurable (F' 1) ν := by
    dsimp [F']
    exact hweight.aestronglyMeasurable.mul
      ((show Measurable (fun t : ℝ => (t + 1) * t / (t + 1) ^ 2) by fun_prop).aestronglyMeasurable)
  have hderiv : ∀ᵐ t ∂ν, ∀ x ∈ Ioi (1 / 2 : ℝ), HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [hpos] with t ht x hx
    have htx : 0 < t + x := by simp only [mem_Ioi] at hx; linarith
    have a := (((hasDerivAt_id x).const_mul (t + 1)).div ((hasDerivAt_id x).const_add t) htx.ne').const_mul (weight p t)
    have he : F' x t = weight p t * (((t + 1) * 1 * (t + id x) - (t + 1) * id x * 1) /
        (t + id x) ^ 2) := by
      dsimp [F', id]
      congr 1
      congr 1
      ring
    rw [he]
    exact a
  have hbound : ∀ᵐ t ∂ν, ∀ x ∈ Ioi (1 / 2 : ℝ), ‖F' x t‖ ≤ 2 * weight p t := by
    filter_upwards [hpos] with t ht x hx
    have htx : 0 < t + x := by simp only [mem_Ioi] at hx; linarith
    have hw : 0 ≤ weight p t := by
      rw [weight, Real.rpowIntegrand₀₁_eq_pow_div hp ht.le zero_le_one]
      positivity
    rw [Real.norm_of_nonneg (show 0 ≤ F' x t by dsimp [F']; positivity)]
    dsimp [F']
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [div_le_iff₀ (sq_pos_of_pos htx)]
    have h₁ : t ≤ t + x := by simp only [mem_Ioi] at hx; linarith
    have h₂ : t + 1 ≤ 2 * (t + x) := by simp only [mem_Ioi] at hx; linarith
    nlinarith [mul_le_mul h₂ h₁ ht.le (by positivity : 0 ≤ 2 * (t + x))]
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hmeas hzero hF'meas hbound (hweight.const_mul 2) hderiv
  have hdiff : HasDerivAt (fun x : ℝ => x ^ p) (∫ t, F' 1 t ∂ν) 1 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change 0 < x at hx
    rw [(hμ x hx.le).2, integral_congr_ae (hEq x hx)]
  have hstd : HasDerivAt (fun x : ℝ => x ^ p) p 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero))
  have hform : F' 1 =ᵐ[ν] (fun t => weight p t * harmonicWeight t) := by
    filter_upwards [hpos] with t ht
    dsimp [F', harmonicWeight]
    field_simp
  exact ⟨hweight, htotal, hi.congr hform, (integral_congr_ae hform).symm.trans (hdiff.unique hstd)⟩

private lemma step_strict (p : ℝ≥0) (hp : p ≠ 0) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (step p a b) := by
  have hx := (CFC.isStrictlyPositive_conjSqrt_iff (Ring.inverse b) a hb.ringInverse).mpr ha
  exact (CFC.isStrictlyPositive_conjSqrt_iff b _ hb).mpr (hx.nnrpow _ _ hp)

private lemma integrate_cfc {p : ℝ≥0} (hp : p ∈ Ioo 0 1) (μ : Measure ℝ)
    (hμ : ∀ x ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ (p : ℝ) = ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t x ∂μ)
    (a : A) (ha : 0 ≤ a) :
    IntegrableOn (fun t => cfcₙ (Real.rpowIntegrand₀₁ p t) a) (Ioi 0) μ ∧
      a ^ p = ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₀₁ p t) a ∂μ := by
  nontriviality A
  have hp' : (p : ℝ) ∈ Ioo 0 1 := by exact_mod_cast hp
  let f t := Real.rpowIntegrand₀₁ (p : ℝ) t
  let maxr := sSup (quasispectrum ℝ a)
  have maxr_nonneg : 0 ≤ maxr :=
    le_csSup_of_le (b := 0) (IsCompact.bddAbove (by grind)) (by simp) (by simp)
  let bound (t : ℝ) := ‖f t maxr‖
  have hf : ContinuousOn (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ quasispectrum ℝ a) :=
    Real.continuousOn_rpowIntegrand₀₁_uncurry hp' (quasispectrum ℝ a) (by grind)
  have hbound : ∀ᵐ t ∂μ.restrict (Ioi 0), ∀ z ∈ quasispectrum ℝ a, ‖f t z‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hz' : 0 ≤ z := by grind
    unfold bound f
    rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp'.1 ht.le hz'),
      Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp'.1 ht.le maxr_nonneg)]
    exact Real.rpowIntegrand₀₁_monotoneOn hp' ht.le hz' maxr_nonneg
      (le_csSup (IsCompact.bddAbove (quasispectrum.isCompact _)) hz)
  have hfin : HasFiniteIntegral bound (μ.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_norm_iff]
    exact (hμ maxr maxr_nonneg).1.2
  have hzero : ∀ᵐ (t : ℝ) ∂μ.restrict (Ioi 0), f t 0 = 0 := by simp [f]
  refine ⟨integrableOn_cfcₙ measurableSet_Ioi _ bound a hf hzero hbound hfin, ?_⟩
  calc
    a ^ p = cfcₙ (fun r => ∫ t in Ioi 0, f t r ∂μ) a := by
      rw [CFC.nnrpow_eq_cfcₙ_real _ _]
      exact cfcₙ_congr fun r _ ↦ (hμ r (by grind)).2
    _ = _ := cfcₙ_setIntegral measurableSet_Ioi _ bound a hf hzero hbound hfin ha.isSelfAdjoint

private lemma normalized_kernel {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) {z : A}
    (hz : IsStrictlyPositive z) :
    cfcₙ (Real.rpowIntegrand₀₁ p t) z = weight p t • harmonic (harmonicWeight t) z 1 := by
  let s := harmonicWeight t
  have hs : 0 < s := by dsimp [s, harmonicWeight]; positivity
  have hs₁ : s < 1 := by dsimp [s, harmonicWeight]; rw [div_lt_one (by positivity)]; linarith
  have hspec : ∀ x ∈ spectrum ℝ z, 0 < x := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) z (ha := hz.nonneg.isSelfAdjoint)).mp hz
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ z) :=
    continuousOn_id.inv₀ fun x hx => (hspec x hx).ne'
  have hden : ∀ x ∈ spectrum ℝ z, s * x⁻¹ + (1 - s) ≠ 0 := by
    intro x hx
    have hx' := hspec x hx
    positivity
  have hcont' : ContinuousOn (fun x : ℝ => s * x⁻¹ + (1 - s)) (spectrum ℝ z) :=
    (continuousOn_const.mul hcont).add continuousOn_const
  rw [cfcₙ_eq_cfc (hf0 := by simp)
    (hf := (Real.continuousOn_rpowIntegrand₀₁_Ici hp ht).mono (by grind))]
  change cfc (Real.rpowIntegrand₀₁ p t) z = _ • (s • z⁻¹ʳ + (1 - s) • (1 : A)⁻¹ʳ)⁻¹ʳ
  rw [Ring.inverse_one]
  have hAlmost : cfc (fun x : ℝ => s * x⁻¹ + (1 - s)) z = s • z⁻¹ʳ + (1 - s) • (1 : A) := by
    rw [cfc_add z (fun x : ℝ => s * x⁻¹) (fun _ : ℝ => 1 - s) (continuousOn_const.mul hcont) continuousOn_const, cfc_const_mul _ _ z hcont,
      cfc_const _ z, cfc_inv _ _ (fun x hx => (hspec x hx).ne'), cfc_id' ℝ z]
    · rw [Algebra.algebraMap_eq_smul_one]
  rw [← hAlmost, ← cfc_inv _ _ hden hcont', ← cfc_const_mul (weight p t) (fun x : ℝ => (s * x⁻¹ + (1 - s))⁻¹) z (hcont'.inv₀ hden)]
  refine cfc_congr fun x hx => ?_
  have hxp := hspec x hx
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le hxp.le, weight,
    Real.rpowIntegrand₀₁_eq_pow_div hp ht.le zero_le_one]
  dsimp [s, harmonicWeight]
  field_simp
  rw [show t + 1 - t = 1 by ring, mul_one, div_self (by positivity)]

private lemma harmonic_conj {a b : A} (hb : IsStrictlyPositive b) (s : ℝ) :
    CFC.conjSqrt b (harmonic s (CFC.conjSqrt b⁻¹ʳ a) 1) = harmonic s a b := by
  unfold harmonic
  rw [Ring.inverse_one, CFC.ringInverse_conjSqrt _ _ hb.ringInverse, Ring.inverse_inverse hb.isUnit]
  have hone : CFC.conjSqrt b b⁻¹ʳ = 1 := by
    simpa [Ring.inverse_inverse hb.isUnit] using CFC.conjSqrt_ringInverse_self b⁻¹ʳ hb.ringInverse
  have hsum : s • CFC.conjSqrt b a⁻¹ʳ + (1 - s) • (1 : A) =
      CFC.conjSqrt b (s • a⁻¹ʳ + (1 - s) • b⁻¹ʳ) := by
    simp [hone]
  rw [hsum, CFC.ringInverse_conjSqrt _ _ hb, CFC.conjSqrt_conjSqrt_ringInverse _ _ hb]

private def kernel (p : ℝ) (a b : A) (t : ℝ) : A :=
  CFC.conjSqrt b (cfcₙ (Real.rpowIntegrand₀₁ p t) (CFC.conjSqrt b⁻¹ʳ a))

private lemma kernel_integral {p : ℝ≥0} (hp : p ∈ Ioo 0 1) (μ : Measure ℝ)
    (hμ : ∀ x ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ (p : ℝ) = ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t x ∂μ)
    {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IntegrableOn (kernel p a b) (Ioi 0) μ ∧
      (∫ t in Ioi 0, kernel p a b t ∂μ) = step p a b := by
  have hz := (CFC.isStrictlyPositive_conjSqrt_iff b⁻¹ʳ a hb.ringInverse).mpr ha
  obtain ⟨hi, he⟩ := integrate_cfc hp μ hμ _ hz.nonneg
  exact ⟨(CFC.conjSqrt b).integrable_comp hi, by
    change (∫ t in Ioi 0, CFC.conjSqrt b
      (cfcₙ (Real.rpowIntegrand₀₁ p t) (CFC.conjSqrt b⁻¹ʳ a)) ∂μ) = _
    rw [(CFC.conjSqrt b).integral_comp_comm hi, ← he]
    rfl ⟩

private lemma kernel_eq_harmonic {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t)
    {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    kernel p a b t = weight p t • harmonic (harmonicWeight t) a b := by
  have hz := (CFC.isStrictlyPositive_conjSqrt_iff b⁻¹ʳ a hb.ringInverse).mpr ha
  unfold kernel
  rw [normalized_kernel hp ht hz, map_smul, harmonic_conj hb]

private def quadMap (x : A) : A →L[ℝ] A := .mulLeftRight ℝ A (star x) x

omit [PartialOrder A] [StarOrderedRing A] in
private lemma integral_quad {μ : Measure ℝ} {f : ℝ → A} (hf : Integrable f μ) (x : A) :
    (∫ t, quad (f t) x ∂μ) = quad (∫ t, f t ∂μ) x :=
  (quadMap x).integral_comp_comm hf

omit [PartialOrder A] [StarOrderedRing A] in
private lemma integrable_quad {μ : Measure ℝ} {f : ℝ → A} (hf : Integrable f μ) (x : A) :
    Integrable (fun t => quad (f t) x) μ := (quadMap x).integrable_comp hf

private lemma paired_step {c a a' d b b' e : A} (ha : Paired c a a' d) (hb : Paired c b b' e)
    (ha₀ : IsStrictlyPositive a) (ha₁ : IsStrictlyPositive a')
    (hb₀ : IsStrictlyPositive b) (hb₁ : IsStrictlyPositive b')
    {p : ℝ≥0} (hp : p ∈ Ioo 0 1) :
    Paired c (step p a b) (step p a' b') ((p : ℝ) • d + (1 - (p : ℝ)) • e) := by
  intro x y
  have hp' : (p : ℝ) ∈ Ioo 0 1 := by exact_mod_cast hp
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp'
  obtain ⟨hw, hw₁, hws, hws₁⟩ := scalar_moments hp' μ hμ
  obtain ⟨hk, hk₁⟩ := kernel_integral hp μ hμ ha₀ hb₀
  obtain ⟨hk', hk'₁⟩ := kernel_integral hp μ hμ ha₁ hb₁
  let ν := μ.restrict (Ioi 0)
  let cross := star x * c * y + star y * c * x
  let D (t : ℝ) : A := (weight p t * harmonicWeight t) • d +
    (weight p t - weight p t * harmonicWeight t) • e
  have hDi : Integrable D ν :=
    (hws.smul_const d).add ((hw.sub hws).smul_const e)
  have hDe : (∫ t, D t ∂ν) = (p : ℝ) • d + (1 - (p : ℝ)) • e := by
    unfold D
    have hd := integral_add (hws.smul_const d) ((hw.sub hws).smul_const e)
    simp only [Pi.sub_apply] at hd
    rw [hd, integral_smul_const, integral_smul_const]
    have he := integral_sub hw hws
    rw [he, hw₁, hws₁]
  have hci := hw.smul_const cross
  have hl := ((integrable_quad hk (x - y)).add (integrable_quad hDi x)).add hci
  have hr := integrable_quad hk' (x + y)
  have hpoint : ∀ᵐ t ∂ν,
      quad (kernel p a b t) (x - y) + quad (D t) x + weight p t • cross
        ≤ quad (kernel p a' b' t) (x + y) := by
    filter_upwards [ae_restrict_mem (μ := μ) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hs : 0 < harmonicWeight t := by unfold harmonicWeight; positivity
    have hs' : harmonicWeight t < 1 := by
      unfold harmonicWeight
      rw [div_lt_one (by positivity)]
      linarith
    have hw' : 0 ≤ weight p t := Real.rpowIntegrand₀₁_nonneg hp'.1 ht.le zero_le_one
    have h := smul_le_smul_of_nonneg_left (paired_harmonic ha hb ha₀ ha₁ hb₀ hb₁ hs hs' x y) hw'
    rw [kernel_eq_harmonic hp' ht ha₀ hb₀, kernel_eq_harmonic hp' ht ha₁ hb₁]
    have hD : D t = weight p t • (harmonicWeight t • d + (1 - harmonicWeight t) • e) := by
      simp [D, smul_add, smul_smul, mul_sub]
    rw [hD]
    simpa only [quad, smul_add, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, cross] using h
  have h := integral_mono_ae hl hr hpoint
  change (∫ t, (quad (kernel p a b t) (x - y) + quad (D t) x + weight p t • cross) ∂ν) ≤
    ∫ t, quad (kernel p a' b' t) (x + y) ∂ν at h
  have hsplit := integral_add ((integrable_quad hk (x - y)).add (integrable_quad hDi x)) hci
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add (integrable_quad hk (x - y)) (integrable_quad hDi x),
    integral_quad hk, integral_quad hDi, integral_quad hk', integral_smul_const,
    hk₁, hk'₁, hDe, hw₁, one_smul] at h
  exact h

private lemma headWeight_mem (n : ℕ) : headWeight n ∈ Ioo 0 1 := by
  unfold headWeight
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith [show (0 : ℝ≥0) ≤ n by positivity])

private lemma regularized_strict {a : A} (ha : 0 ≤ a) {ε : ℝ} (he : 0 < ε) :
    IsStrictlyPositive (a + ε • (1 : A)) :=
  (IsStrictlyPositive.smul he isStrictlyPositive_one).nonneg_add ha

private lemma geometric_strict (a : A) (as : List A)
    (ha : ∀ b ∈ a :: as, IsStrictlyPositive b) : IsStrictlyPositive (geometric a as) := by
  induction as generalizing a with
  | nil => exact ha a List.mem_cons_self
  | cons b bs ih =>
    apply step_strict _ (headWeight_mem bs.length).1.ne' (ha a List.mem_cons_self)
    exact ih b (fun c hc => ha c (List.mem_cons_of_mem _ hc))

private lemma geometric_regularized_strict (a : A) (as : List A) (ε : ℝ) (he : 0 < ε)
    (h : ∀ b ∈ a :: as, 0 ≤ b) :
    IsStrictlyPositive (geometric (a + ε • (1 : A)) (as.map fun b => b + ε • 1)) := by
  apply geometric_strict
  intro b hb
  change b ∈ (a :: as).map (fun c => c + ε • 1) at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact regularized_strict (h c hc) he

private lemma operator_le_complement {a : A} (h : a ≤ (1 / 2 : ℝ) • (1 : A)) : a ≤ 1 - a := by
  rw [le_sub_iff_add_le, ← two_smul ℝ]
  have ht := smul_le_smul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  simpa [smul_smul] using ht

private lemma regularized_leaf (a : A) (ε : ℝ) (h : a ≤ (1 / 2 : ℝ) • (1 : A)) :
    Paired ((1 + 2 * ε : ℝ) • (1 : A)) (a + ε • 1) (1 - a + ε • 1) (1 - a - a) := by
  have hle := operator_le_complement h
  have hpa := paired_leaf (add_le_add_left hle (ε • 1))
  convert hpa using 1 <;> module

private lemma paired_geometric (a : A) (as : List A) {ε : ℝ} (he : 0 < ε)
    (h : ∀ b ∈ a :: as, 0 ≤ b ∧ b ≤ (1 / 2 : ℝ) • (1 : A)) :
    Paired ((1 + 2 * ε : ℝ) • (1 : A))
      (geometric (a + ε • 1) (as.map fun b => b + ε • 1))
      (geometric (1 - a + ε • 1) (as.map fun b => 1 - b + ε • 1))
      (arithmetic (1 - a) (as.map fun b => 1 - b) - arithmetic a as) := by
  induction as generalizing a with
  | nil => exact regularized_leaf a ε (h a List.mem_cons_self).2
  | cons b bs ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ c ∈ b :: bs, 0 ≤ c ∧ c ≤ (1 / 2 : ℝ) • (1 : A) :=
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h₀ := geometric_regularized_strict b bs ε he (fun c hc => (ht c hc).1)
    have h₁ := geometric_regularized_strict (1 - b) (bs.map fun c => 1 - c) ε he (by
      intro c hc
      change c ∈ (b :: bs).map (fun c => 1 - c) at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact (ht d hd).1.trans (operator_le_complement (ht d hd).2))
    simp only [List.map_map] at h₁
    have hp := paired_step (regularized_leaf a ε ha.2) (ih b ht) (regularized_strict ha.1 he)
      (regularized_strict (ha.1.trans (operator_le_complement ha.2)) he) h₀ h₁
      (headWeight_mem bs.length)
    simp only [List.map_cons, List.length_map, geometric, arithmetic]
    convert hp using 1
    module

private lemma form_mono {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {a b : H →L[ℂ] H} (h : a ≤ b) (x : H) : form a x ≤ form b x := by
  have hd := ((ContinuousLinearMap.le_def a b).mp h).re_inner_nonneg_left x
  simpa [form, sub_apply, inner_sub_left, sub_nonneg] using hd

private lemma form_positive_nonneg {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {a : H →L[ℂ] H} (h : positiveForm a) : 0 ≤ a := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨h.1, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, ContinuousLinearMap.reApplyInnerSelf]
  · exact (h.2 x hx).le

private lemma prove_main (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : H →L[ℂ] H) (as : List (H →L[ℂ] H))
    (h : ∀ b ∈ a :: as, positiveForm b ∧ b ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H)) (x : H) :
    form (arithmetic (1 - a) (as.map fun b => 1 - b)) x -
        geometricForm (1 - a) (as.map fun b => 1 - b) x ≤
      form (arithmetic a as) x - geometricForm a as x := by
  have h' : ∀ b ∈ a :: as, 0 ≤ b ∧ b ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H) :=
    fun b hb => ⟨form_positive_nonneg (h b hb).1, (h b hb).2⟩
  let as' := as.map fun b => 1 - b
  let f (ε : {ε : ℝ // 0 < ε}) :=
    form (geometric (a + (ε : ℝ) • 1) (as.map fun b => b + (ε : ℝ) • 1)) x
  let g (ε : {ε : ℝ // 0 < ε}) :=
    form (geometric (1 - a + (ε : ℝ) • 1) (as'.map fun b => b + (ε : ℝ) • 1)) x
  let d := form (arithmetic (1 - a) as') x - form (arithmetic a as) x
  have hp (ε : {ε : ℝ // 0 < ε}) : f ε + d ≤ g ε := by
    have hpair := paired_geometric a as ε.property h' 1 0
    simp only [sub_zero, add_zero, star_one, one_mul, mul_one, star_zero, mul_zero, zero_mul] at hpair
    have hf := form_mono hpair x
    simpa [f, g, d, as', List.map_map, Function.comp_def, form, add_apply,
      sub_apply, inner_add_left, inner_sub_left] using hf
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ε, rfl⟩
    simpa [form, f] using form_mono
      (geometric_regularized_strict a as ε ε.property (fun b hb => (h' b hb).1)).nonneg x
  have hne : (Set.range g).Nonempty := ⟨g ⟨1, zero_lt_one⟩, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
  have hInf : sInf (Set.range f) + d ≤ sInf (Set.range g) := by
    apply le_csInf hne
    rintro _ ⟨ε, rfl⟩
    have hf := csInf_le hb (Set.mem_range_self ε)
    linarith [hp ε]
  change _ - sInf (Set.range g) ≤ _ - sInf (Set.range f)
  dsimp [d] at hInf
  linarith


end AlzerOperator

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10806.main := by
  intro H _ _ _ a b as h x
  exact AlzerOperator.prove_main H a (b :: as) h x
