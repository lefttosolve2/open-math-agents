import OMAStatements.S_mo_171704

/-! Chain rule for weak derivatives. Proof via du Bois-Reymond + absolutely continuous
representative (cf. Serrin–Varberg 1969; MathOverflow 171704, answer by k3thomps,
https://mathoverflow.net/a/171763). -/

open MeasureTheory Set
open scoped ContDiff NNReal

namespace OMA.Aux171704

theorem ac_comp {g U : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hg : LipschitzWith K g)
    (hU : AbsolutelyContinuousOnInterval U a b) :
    AbsolutelyContinuousOnInterval (g ∘ U) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hU ⊢
  intro ε hε
  have hK : (0:ℝ) < (K:ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hU (ε / ((K:ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  have h1 := h E hE hsum
  calc ∑ i ∈ Finset.range E.1, dist ((g ∘ U) (E.2 i).1) ((g ∘ U) (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, (K:ℝ) * dist (U (E.2 i).1) (U (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i _
        exact hg.dist_le_mul _ _
    _ = (K:ℝ) * ∑ i ∈ Finset.range E.1, dist (U (E.2 i).1) (U (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ ((K:ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (U (E.2 i).1) (U (E.2 i).2) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact Finset.sum_nonneg (fun i _ => dist_nonneg)
    _ < ((K:ℝ) + 1) * (ε / ((K:ℝ) + 1)) := by
        exact mul_lt_mul_of_pos_left h1 hK
    _ = ε := by field_simp

theorem ibp {a b : ℝ} (hab : a < b) {F F' φ : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hF' : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt F (F' t) t)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ t in Ioo a b, F t * deriv φ t = - ∫ t in Ioo a b, F' t * φ t := by
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφs h; simp at this)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφs h; simp at this)
  have key := hF.integral_mul_deriv_eq_deriv_mul hφac
  rw [hφa, hφb] at key
  simp only [mul_zero, sub_zero, zero_sub] at key
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le, key]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hF', Measure.ae_ne volume b] with t ht htb hmem
  rw [uIoc_of_le hab.le] at hmem
  rw [(ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩).deriv]

theorem prim {a b : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hgt : tsupport g ⊆ Ioo a b) (h0 : ∫ x, g x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b ∧ deriv φ = g := by
  obtain ⟨δ, hδ, hth⟩ := IsCompact.exists_thickening_subset_open hgs isOpen_Ioo hgt
  have hK : ∀ t, g t ≠ 0 → a + δ ≤ t ∧ t ≤ b - δ := by
    intro t ht
    have htK : t ∈ tsupport g := subset_tsupport _ ht
    have htI := hgt htK
    constructor
    · by_contra hc
      have : a ∈ Metric.thickening δ (tsupport g) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨t, htK, ?_⟩
        rw [Real.dist_eq, abs_of_neg (by linarith [htI.1])]
        linarith
      have := hth this
      simp at this
    · by_contra hc
      have : b ∈ Metric.thickening δ (tsupport g) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨t, htK, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith [htI.2])]
        linarith
      have := hth this
      simp at this
  set φ : ℝ → ℝ := fun x => ∫ t in a..x, g t with hφdef
  have hderiv : ∀ x, HasDerivAt φ (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hd : deriv φ = g := funext fun x => (hderiv x).deriv
  have hzero : ∀ x, x ∉ Icc (a + δ / 2) (b - δ / 2) → φ x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · show ∫ t in a..x, g t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      intro t ht
      by_contra hne
      have := (hK t hne).1
      rw [mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith [ht.1, ht.2]
    · show ∫ t in a..x, g t = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro t ht
      have := hK t ht
      exact ⟨by linarith, by linarith⟩
  refine ⟨φ, contDiff_infty_iff_deriv.2 ⟨fun x => (hderiv x).differentiableAt, by rw [hd]; exact hg⟩,
    HasCompactSupport.intro isCompact_Icc hzero, ?_, hd⟩
  have : tsupport φ ⊆ Icc (a + δ / 2) (b - δ / 2) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hc
    exact hx (hzero x hc)
  intro x hx
  have := this hx
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem intOn_mul {s : Set ℝ} {w χ : ℝ → ℝ} (hw : IntegrableOn w s) (hχ : Continuous χ)
    (hχs : HasCompactSupport χ) : IntegrableOn (fun t => w t * χ t) s := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hχs
  exact Integrable.mul_bdd hw hχ.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem dbr {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw : IntegrableOn w (Ioo a b))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in Ioo a b, w t * deriv φ t = 0) :
    ∃ c : ℝ, ∀ᵐ t, t ∈ Ioo a b → w t = c := by
  let B : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  set ψ : ℝ → ℝ := B.normed volume with hψdef
  have hψc : ContDiff ℝ ∞ ψ := B.contDiff_normed
  have hψs : HasCompactSupport ψ := B.hasCompactSupport_normed
  have hψt : tsupport ψ ⊆ Ioo a b := by
    rw [hψdef, B.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    have h1 := hx.1
    have h2 := hx.2
    change (a + b) / 2 - (b - a) / 4 ≤ x at h1
    change x ≤ (a + b) / 2 + (b - a) / 4 at h2
    exact ⟨by linarith, by linarith⟩
  have hψi : ∫ x, ψ x = 1 := B.integral_normed
  refine ⟨∫ t in Ioo a b, w t * ψ t, ?_⟩
  set c := ∫ t in Ioo a b, w t * ψ t with hc
  have hmain : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo a b →
      ∫ x, χ x • (w x - c) = 0 := by
    intro χ hχ hχs hχt
    set g : ℝ → ℝ := fun x => χ x - (∫ y, χ y) * ψ x with hg
    have hgc : ContDiff ℝ ∞ g := hχ.sub (contDiff_const.mul hψc)
    have hgs : HasCompactSupport g := hχs.sub (hψs.mul_left)
    have hgt : tsupport g ⊆ Ioo a b := by
      have : tsupport g ⊆ tsupport χ ∪ tsupport ψ := by
        apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
        intro x hx
        by_contra hc'
        simp only [mem_union, not_or] at hc'
        apply hx
        simp [hg, image_eq_zero_of_notMem_tsupport hc'.1, image_eq_zero_of_notMem_tsupport hc'.2]
      exact this.trans (union_subset hχt hψt)
    have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχs
    have hψI : Integrable ψ := hψc.continuous.integrable_of_hasCompactSupport hψs
    have hg0 : ∫ x, g x = 0 := by
      rw [hg, integral_sub hχi (hψI.const_mul _), integral_const_mul, hψi]
      ring
    obtain ⟨φ, hφc, hφs, hφt, hφd⟩ := prim hgc hgs hgt hg0
    have h1 := h φ hφc hφs hφt
    rw [hφd] at h1
    have iχ := intOn_mul hw hχ.continuous hχs
    have iψ := intOn_mul hw hψc.continuous hψs
    have e1 : ∫ t in Ioo a b, w t * g t
        = (∫ t in Ioo a b, w t * χ t) - (∫ y, χ y) * c := by
      rw [hc, ← integral_const_mul, ← integral_sub iχ (iψ.const_mul _)]
      congr 1
      funext t
      simp only [hg]
      ring
    have e2 : ∫ x, χ x • (w x - c) = ∫ x in Ioo a b, χ x • (w x - c) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hχt h')), zero_smul]
    have e3 : ∫ y, χ y = ∫ y in Ioo a b, χ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h' => hx (hχt h'))
    have iχ' : IntegrableOn χ (Ioo a b) := hχi.integrableOn
    rw [e2]
    have e4 : ∫ x in Ioo a b, χ x • (w x - c)
        = (∫ t in Ioo a b, w t * χ t) - c * ∫ y in Ioo a b, χ y := by
      rw [← integral_const_mul, ← integral_sub iχ (iχ'.const_mul _)]
      congr 1
      funext t
      simp only [smul_eq_mul]
      ring
    rw [e4, ← e3]
    rw [e1] at h1
    linarith
  have := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hw.sub (integrableOn_const (by simp))).locallyIntegrableOn) hmain
  filter_upwards [this] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

end OMA.Aux171704

theorem OMA.solution : type_of% @OMA.S_mo_171704.main := by
  intro a b hab f hf hMex u u' hu hu' hyp φ hφ hφs hφt
  obtain ⟨M, hM⟩ := hMex
  have hu'I : IntervalIntegrable u' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le (by simp) (by simp)).2 hu'
  set U : ℝ → ℝ := fun x => ∫ t in a..x, u' t with hUdef
  have hUac : AbsolutelyContinuousOnInterval U a b :=
    hu'I.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hUd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt U (u' t) t := by
    filter_upwards [hu'I.ae_hasDerivAt_integral] with t ht hmem
    exact ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmem) a left_mem_uIcc
  have hUint : IntegrableOn U (Ioo a b) := by
    have := hUac.continuousOn.integrableOn_compact (μ := volume) isCompact_uIcc
    refine this.mono_set ?_
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self
  have hdφc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdbr : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t in Ioo a b, (u t - U t) * deriv ψ t = 0 := by
    intro ψ hψ hψs hψt
    have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have i1 := OMA.Aux171704.intOn_mul hu hdψ hψs.deriv
    have i2 := OMA.Aux171704.intOn_mul hUint hdψ hψs.deriv
    have e : ∫ t in Ioo a b, (u t - U t) * deriv ψ t
        = (∫ t in Ioo a b, u t * deriv ψ t) - ∫ t in Ioo a b, U t * deriv ψ t := by
      rw [← integral_sub i1 i2]
      congr 1; funext t; ring
    rw [e, hyp ψ hψ hψs hψt, OMA.Aux171704.ibp hab hUac hUd hψ hψt]
    ring
  obtain ⟨c, hcw⟩ := OMA.Aux171704.dbr hab (hu.sub hUint) hdbr
  set K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩ with hKdef
  have hfL : LipschitzWith K f := by
    apply lipschitzWith_of_nnnorm_deriv_le hf
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact (hM x).trans (le_max_left _ _)
  have hgL : LipschitzWith K (fun y => f (y + c)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have := hfL.dist_le_mul (x + c) (y + c)
    simpa [Real.dist_eq] using this
  have hVac : AbsolutelyContinuousOnInterval (fun t => f (U t + c)) a b :=
    OMA.Aux171704.ac_comp (g := fun y => f (y + c)) (U := U) hgL hUac
  have hVd : ∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt (fun t => f (U t + c)) (deriv f (U t + c) * u' t) t := by
    filter_upwards [hUd] with t ht hmem
    exact (hf (U t + c)).hasDerivAt.comp t ((ht hmem).add_const c)
  have key := OMA.Aux171704.ibp hab hVac hVd hφ hφt
  have hueq : ∀ᵐ t, t ∈ Ioo a b → u t = U t + c := by
    filter_upwards [hcw] with t ht hmem
    have := ht hmem
    simp only [Pi.sub_apply] at this
    linarith
  calc ∫ t in Ioo a b, f (u t) * deriv φ t
      = ∫ t in Ioo a b, f (U t + c) * deriv φ t := by
        apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [hueq] with t ht hmem
        rw [ht hmem]
    _ = - ∫ t in Ioo a b, (deriv f (U t + c) * u' t) * φ t := key
    _ = - ∫ t in Ioo a b, (deriv f (u t) * u' t) * φ t := by
        congr 1
        apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [hueq] with t ht hmem
        rw [ht hmem]
