import OMAStatements.S_arxiv_2105_00779

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OMA.P_arxiv_2105_00779

open OMA.S_arxiv_2105_00779

private lemma clippedLogistic_nonneg (x : ℝ) : 0 ≤ clippedLogistic x := by
  unfold clippedLogistic logistic
  have h0 : 0 ≤ max 0 (min 1 x) := le_max_left 0 _
  have h1 : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left 1 x)
  nlinarith

private lemma clippedLogistic_le_quarter (x : ℝ) : clippedLogistic x ≤ 1 / 4 := by
  unfold clippedLogistic logistic
  nlinarith [sq_nonneg (max 0 (min 1 x) - 1 / 2)]

private lemma abs_clippedLogistic_le (x : ℝ) : ‖clippedLogistic x‖ ≤ 1 / 4 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (clippedLogistic_nonneg x)]
  exact clippedLogistic_le_quarter x

private lemma clippedLogistic_eq_logistic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    clippedLogistic x = logistic x := by
  unfold clippedLogistic
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clippedLogistic_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    clippedLogistic x = 0 := by
  unfold clippedLogistic logistic
  rw [min_eq_left hx, max_eq_right zero_le_one]
  ring

private lemma clippedLogistic_lipschitz (x y : ℝ) :
    ‖clippedLogistic x - clippedLogistic y‖ ≤ ‖x - y‖ := by
  unfold clippedLogistic logistic
  set a := max 0 (min 1 x)
  set b := max 0 (min 1 y)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have ha1 : a ≤ 1 := max_le zero_le_one (min_le_left 1 x)
  have hb0 : 0 ≤ b := le_max_left 0 _
  have hb1 : b ≤ 1 := max_le zero_le_one (min_le_left 1 y)
  have hab : |a - b| ≤ |x - y| := by
    have h1 : |min 1 x - min 1 y| ≤ |x - y| := by
      rcases le_total 1 x with hx1 | hx1 <;> rcases le_total 1 y with hy1 | hy1
      · simp [min_eq_left hx1, min_eq_left hy1]
      · rw [min_eq_left hx1, min_eq_right hy1, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hx1, min_eq_left hy1, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right hx1, min_eq_right hy1]
    have h2 : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
      rcases le_total 0 (min 1 x) with hx0 | hx0 <;> rcases le_total 0 (min 1 y) with hy0 | hy0
      · rw [max_eq_right hx0, max_eq_right hy0]
      · rw [max_eq_right hx0, max_eq_left hy0, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hx0, max_eq_right hy0, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left hx0, max_eq_left hy0]
    exact h2.trans h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hfac : a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) := by ring
  rw [hfac, abs_mul]
  have hmid : |1 - a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |a - b| * |1 - a - b| ≤ |a - b| * 1 :=
        mul_le_mul_of_nonneg_left hmid (abs_nonneg _)
    _ = |a - b| := mul_one _
    _ ≤ |x - y| := hab

private lemma continuous_clippedLogistic : Continuous clippedLogistic := by
  unfold clippedLogistic logistic
  fun_prop

private lemma kernel_nonneg {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) : 0 ≤ kernel α r := by
  unfold kernel
  exact div_nonneg (Real.rpow_nonneg hr _) (Real.Gamma_pos_of_pos hα).le

private lemma kernel_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) : 0 < kernel α r := by
  unfold kernel
  exact div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos hα)

private lemma integrableOn_kernel_Ioo {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (kernel α) (Ioo 0 t) := by
  unfold kernel
  refine (Integrable.div_const ?_ (Real.Gamma α))
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at hint
  exact hint

private lemma integrableOn_kernel_mul_exp {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ => kernel α r * Real.exp (-(p * r))) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ (α - 1) * Real.exp (-p * r ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hp
  have h2 : IntegrableOn (fun r : ℝ => (r ^ (α - 1) * Real.exp (-p * r ^ (1 : ℝ))) / Real.Gamma α)
      (Ioi 0) := h1.div_const _
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [kernel, Real.rpow_one, neg_mul]
  ring

private lemma integral_kernel_mul_exp {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫ r in Ioi (0 : ℝ), kernel α r * Real.exp (-(p * r)) = p ^ (-α) := by
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (-p * r ^ (1 : ℝ)) =
      p ^ (-((α - 1) + 1) / (1 : ℝ)) * (1 / (1 : ℝ)) * Real.Gamma (((α - 1) + 1) / (1 : ℝ)) :=
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith) hp
  have heq : ∫ r in Ioi (0 : ℝ), kernel α r * Real.exp (-(p * r)) =
      (∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (-p * r ^ (1 : ℝ))) / Real.Gamma α := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [kernel, Real.rpow_one, neg_mul]
    ring
  rw [heq, h1]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  simp only [sub_add_cancel, div_one, mul_one]
  exact mul_div_cancel_right₀ _ hG

private lemma integral_kernel_mul_exp_Ioo_le {α p t : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫ r in Ioo 0 t, kernel α r * Real.exp (-(p * r)) ≤ p ^ (-α) := by
  rw [← integral_kernel_mul_exp hα hp]
  refine setIntegral_mono_set (integrableOn_kernel_mul_exp hα hp) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (kernel_nonneg hα (le_of_lt hr)) (Real.exp_pos _).le
  · exact Eventually.of_forall fun r hr => hr.1

private lemma integrableOn_exp_neg_mul {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => Real.exp (-(p * t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (0 : ℝ) * Real.exp (-p * t ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one hp
  refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_zero, one_mul, Real.rpow_one, neg_mul]

private lemma integral_exp_neg_mul {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) = 1 / p := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-p * t ^ (1 : ℝ)) =
      p ^ (-(1 : ℝ) / (1 : ℝ)) * Real.Gamma (1 / (1 : ℝ) + 1) :=
    integral_exp_neg_mul_rpow zero_lt_one hp
  have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-p * t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_one, neg_mul]
  rw [heq, h1]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  norm_num [hG2, Real.rpow_neg_one]

private noncomputable def lam (α : ℝ) : ℝ := (2 : ℝ) ^ (1 / α)

private lemma lam_pos {α : ℝ} : 0 < lam α :=
  Real.rpow_pos_of_pos two_pos _

private lemma lam_rpow_neg {α : ℝ} (hα : 0 < α) : (lam α) ^ (-α) = 1 / 2 := by
  unfold lam
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  have h : (1 / α) * (-α) = -1 := by field_simp [hα.ne']
  rw [h, Real.rpow_neg_one]
  norm_num

private lemma fractionalIntegral_eq_unit {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fractionalIntegral α g t =
      t ^ α * ∫ x in Ioo (0 : ℝ) 1, kernel α x * g (t * (1 - x)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [fractionalIntegral, Real.zero_rpow hα.ne']
  · unfold fractionalIntegral
    have hset : Ioo (0 : ℝ) t = (fun x => t * x) '' Ioo (0 : ℝ) 1 := by
      ext r
      constructor
      · intro ⟨hr0, hrt⟩
        refine ⟨r / t, ⟨div_pos hr0 htpos, (div_lt_one htpos).mpr hrt⟩, mul_div_cancel₀ r htpos.ne'⟩
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact ⟨mul_pos htpos hx0, by nlinarith⟩
    have hcomp : ∫ x in Ioo (0 : ℝ) 1, kernel α (t * x) * g (t - t * x) =
        t⁻¹ * ∫ r in Ioo (0 : ℝ) t, kernel α r * g (t - r) := by
      have h1 : ∀ f : ℝ → ℝ, ∫ x, f (t * x) = |t⁻¹| * ∫ r, f r := fun f => by
        simpa [smul_eq_mul] using Measure.integral_comp_mul_left f t
      have h2 := h1 (Set.indicator (Ioo 0 t) (fun r => kernel α r * g (t - r)))
      rw [abs_of_pos (inv_pos.mpr htpos), integral_indicator measurableSet_Ioo] at h2
      rw [← h2, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have htx : t * x ∈ Ioo 0 t := ⟨mul_pos htpos hx.1, by nlinarith [hx.2]⟩
        simp [hx, htx]
      · have htx : t * x ∉ Ioo 0 t := by
          intro ⟨h0, hlt⟩
          apply hx
          exact ⟨pos_of_mul_pos_right h0 htpos.le, by nlinarith⟩
        simp [hx, htx]
    have hscal : ∀ x ∈ Ioo (0 : ℝ) 1,
        kernel α (t * x) * g (t - t * x) = t ^ (α - 1) * (kernel α x * g (t * (1 - x))) := by
      intro x hx
      unfold kernel
      rw [Real.mul_rpow htpos.le hx.1.le, show t - t * x = t * (1 - x) by ring]
      ring
    have h3 : ∫ x in Ioo (0 : ℝ) 1, kernel α (t * x) * g (t - t * x) =
        t ^ (α - 1) * ∫ x in Ioo (0 : ℝ) 1, kernel α x * g (t * (1 - x)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo hscal
    have h4 : ∫ r in Ioo (0 : ℝ) t, kernel α r * g (t - r) =
        t * (t ^ (α - 1) * ∫ x in Ioo (0 : ℝ) 1, kernel α x * g (t * (1 - x))) := by
      rw [← h3, hcomp, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    rw [h4, ← mul_assoc]
    congr 1
    rw [mul_comm, ← Real.rpow_add_one htpos.ne', sub_add_cancel]

private lemma fractionalIntegral_symm {α : ℝ} (g : ℝ → ℝ) (t : ℝ) :
    fractionalIntegral α g t = ∫ s in Ioo 0 t, kernel α (t - s) * g s := by
  unfold fractionalIntegral
  have h1 : ∀ f : ℝ → ℝ, ∫ s, f (t - s) = ∫ r, f r := fun f =>
    integral_sub_left_eq_self f volume t
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, ← h1]
  congr 1
  ext s
  by_cases hs : s ∈ Ioo 0 t
  · have hts : t - s ∈ Ioo 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp [hs, hts]
  · have hts : t - s ∉ Ioo 0 t := by
      intro ⟨h0, hlt⟩
      exact hs ⟨by linarith, by linarith⟩
    simp [hs, hts]

private lemma integrableOn_kernel_mul_of_continuousOn {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    IntegrableOn (fun r => kernel α r * g (t - r)) (Ioo 0 t) := by
  have hcomp : IsCompact (Icc (0 : ℝ) t) := isCompact_Icc
  have hg_cont : ContinuousOn g (Icc 0 t) := hg.mono (fun x hx => hx.1)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine Integrable.mono' ((integrableOn_kernel_Ioo hα ht).mul_const (max M 0)) ?_ ?_
  · have hmeas_k : AEStronglyMeasurable (kernel α) (volume.restrict (Ioo 0 t)) :=
      (integrableOn_kernel_Ioo hα ht).aestronglyMeasurable
    have hmeas_g : AEStronglyMeasurable (fun r => g (t - r)) (volume.restrict (Ioo 0 t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine hg.comp (continuousOn_const.sub continuousOn_id) ?_
      intro r hr
      exact show 0 ≤ t - r by linarith [hr.2]
    exact hmeas_k.mul hmeas_g
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hα hr.1.le)]
    have htr : t - r ∈ Icc 0 t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hgb : |g (t - r)| ≤ max M 0 := by
      have := hM (t - r) htr
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left hgb (kernel_nonneg hα hr.1.le)

private lemma continuousOn_quadrature {α c : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (quadrature α c f) (Ici 0) := by
  have hg : ContinuousOn (clippedLogistic ∘ f) (Ici 0) :=
    continuous_clippedLogistic.comp_continuousOn hf
  have hunit : ContinuousOn
      (fun t => ∫ x in Ioo (0 : ℝ) 1, kernel α x * (clippedLogistic ∘ f) (t * (1 - x)))
      (Ici 0) := by
    refine continuousOn_of_dominated
      (bound := fun x => kernel α x * (1 / 4)) ?_ ?_ ?_ ?_
    · intro t ht
      have hmeas_k : AEStronglyMeasurable (kernel α) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (integrableOn_kernel_Ioo hα zero_le_one).aestronglyMeasurable
      have hmeas_g : AEStronglyMeasurable (fun x => (clippedLogistic ∘ f) (t * (1 - x)))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine hg.comp (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
        intro x hx
        exact mul_nonneg (mem_Ici.mp ht) (by linarith [hx.2])
      exact hmeas_k.mul hmeas_g
    · intro t _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα hx.1.le)]
      exact mul_le_mul_of_nonneg_left (abs_clippedLogistic_le _) (kernel_nonneg hα hx.1.le)
    · exact (integrableOn_kernel_Ioo hα zero_le_one).mul_const (1 / 4)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine continuousOn_const.mul ?_
      refine hg.comp (continuousOn_id.mul continuousOn_const) ?_
      intro t ht
      exact mul_nonneg (mem_Ici.mp ht) (by linarith [hx.2])
  have hrpow : ContinuousOn (fun t : ℝ => t ^ α) (Ici 0) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t α (Or.inr hα.le)).continuousWithinAt
  have hfi : ContinuousOn (fractionalIntegral α (clippedLogistic ∘ f)) (Ici 0) := by
    refine (hrpow.mul hunit).congr fun t ht => ?_
    exact fractionalIntegral_eq_unit hα (clippedLogistic ∘ f) ht
  exact continuousOn_const.add hfi

private lemma continuousOn_iterate_quadrature {α c : ℝ} (hα : 0 < α) (n : ℕ) :
    ContinuousOn ((quadrature α c)^[n] (fun _ => c)) (Ici 0) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuousOn_quadrature hα ih

private lemma quadrature_contraction {α c M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hdiff : ∀ t ≥ 0, ‖f t - g t‖ ≤ M * Real.exp (lam α * t)) :
    ∀ t ≥ 0, ‖quadrature α c f t - quadrature α c g t‖ ≤ (M / 2) * Real.exp (lam α * t) := by
  intro t ht
  have hf_int : IntegrableOn (fun r => kernel α r * (clippedLogistic ∘ f) (t - r)) (Ioo 0 t) :=
    integrableOn_kernel_mul_of_continuousOn hα ht (continuous_clippedLogistic.comp_continuousOn hf)
  have hg_int : IntegrableOn (fun r => kernel α r * (clippedLogistic ∘ g) (t - r)) (Ioo 0 t) :=
    integrableOn_kernel_mul_of_continuousOn hα ht (continuous_clippedLogistic.comp_continuousOn hg)
  have hsub : quadrature α c f t - quadrature α c g t =
      ∫ r in Ioo 0 t, kernel α r * (clippedLogistic (f (t - r)) - clippedLogistic (g (t - r))) := by
    unfold quadrature fractionalIntegral
    rw [add_sub_add_left_eq_sub, ← integral_sub hf_int hg_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp only [Function.comp_apply]
    ring
  rw [hsub]
  have hbound_int : IntegrableOn
      (fun r => (M * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r)))) (Ioo 0 t) :=
    ((integrableOn_kernel_mul_exp hα lam_pos).mono_set (fun r hr => hr.1)).const_mul _
  calc ‖∫ r in Ioo 0 t, kernel α r * (clippedLogistic (f (t - r)) - clippedLogistic (g (t - r)))‖
      ≤ ∫ r in Ioo 0 t, ‖kernel α r * (clippedLogistic (f (t - r)) - clippedLogistic (g (t - r)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioo 0 t, (M * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r))) := by
        refine setIntegral_mono_on ?_ hbound_int measurableSet_Ioo fun r hr => ?_
        · exact ((hf_int.sub hg_int).norm).congr (Eventually.of_forall fun r => by
            simp only [Pi.sub_apply, Function.comp_apply, ← mul_sub])
        · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα hr.1.le)]
          have htr : 0 ≤ t - r := by linarith [hr.2]
          have h1 : ‖clippedLogistic (f (t - r)) - clippedLogistic (g (t - r))‖ ≤
              M * Real.exp (lam α * (t - r)) :=
            (clippedLogistic_lipschitz _ _).trans (hdiff (t - r) htr)
          have h2 : Real.exp (lam α * (t - r)) = Real.exp (lam α * t) * Real.exp (-(lam α * r)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc kernel α r * ‖clippedLogistic (f (t - r)) - clippedLogistic (g (t - r))‖
              ≤ kernel α r * (M * Real.exp (lam α * (t - r))) :=
                mul_le_mul_of_nonneg_left h1 (kernel_nonneg hα hr.1.le)
            _ = (M * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r))) := by
                rw [h2]; ring
    _ = (M * Real.exp (lam α * t)) * ∫ r in Ioo 0 t, kernel α r * Real.exp (-(lam α * r)) :=
        integral_const_mul _ _
    _ ≤ (M * Real.exp (lam α * t)) * (lam α) ^ (-α) :=
        mul_le_mul_of_nonneg_left (integral_kernel_mul_exp_Ioo_le hα lam_pos) (by positivity)
    _ = (M / 2) * Real.exp (lam α * t) := by
        rw [lam_rpow_neg hα]; ring

private lemma terms_zero_bound {α c : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    ‖terms α c 0 t‖ ≤ (1 / 2 : ℝ) * Real.exp (lam α * t) := by
  have h0 : terms α c 0 t = fractionalIntegral α (clippedLogistic ∘ fun _ => c) t := by
    simp [terms, quadrature]
  rw [h0]
  unfold fractionalIntegral
  have hint : IntegrableOn (fun r => kernel α r * clippedLogistic c) (Ioo 0 t) :=
    (integrableOn_kernel_Ioo hα ht).mul_const _
  have hbound_int : IntegrableOn
      (fun r => (1 / 4 * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r)))) (Ioo 0 t) :=
    ((integrableOn_kernel_mul_exp hα lam_pos).mono_set (fun r hr => hr.1)).const_mul _
  calc ‖∫ r in Ioo 0 t, kernel α r * (clippedLogistic ∘ fun _ => c) (t - r)‖
      ≤ ∫ r in Ioo 0 t, ‖kernel α r * clippedLogistic c‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioo 0 t, (1 / 4 * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r))) := by
        refine setIntegral_mono_on hint.norm hbound_int measurableSet_Ioo fun r hr => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα hr.1.le)]
        have hexp : 1 ≤ Real.exp (lam α * t) * Real.exp (-(lam α * r)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [lam_pos (α := α), hr.2])
        calc kernel α r * ‖clippedLogistic c‖
            ≤ kernel α r * (1 / 4) := mul_le_mul_of_nonneg_left (abs_clippedLogistic_le c)
              (kernel_nonneg hα hr.1.le)
          _ = (kernel α r * (1 / 4)) * 1 := (mul_one _).symm
          _ ≤ (kernel α r * (1 / 4)) * (Real.exp (lam α * t) * Real.exp (-(lam α * r))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity [kernel_nonneg hα hr.1.le])
          _ = (1 / 4 * Real.exp (lam α * t)) * (kernel α r * Real.exp (-(lam α * r))) := by ring
    _ = (1 / 4 * Real.exp (lam α * t)) * ∫ r in Ioo 0 t, kernel α r * Real.exp (-(lam α * r)) :=
        integral_const_mul _ _
    _ ≤ (1 / 4 * Real.exp (lam α * t)) * (lam α) ^ (-α) :=
        mul_le_mul_of_nonneg_left (integral_kernel_mul_exp_Ioo_le hα lam_pos) (by positivity)
    _ ≤ (1 / 2 : ℝ) * Real.exp (lam α * t) := by
        rw [lam_rpow_neg hα]
        nlinarith [Real.exp_pos (lam α * t)]

private lemma terms_bound {α c : ℝ} (hα : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖terms α c n t‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t) := by
  induction n generalizing t with
  | zero =>
    simpa using terms_zero_bound hα ht
  | succ n ih =>
    have hstep : terms α c (n + 1) t =
        quadrature α c ((quadrature α c)^[n + 1] (fun _ => c)) t -
          quadrature α c ((quadrature α c)^[n] (fun _ => c)) t := by
      simp only [terms, Function.iterate_succ_apply']
    rw [hstep]
    have hcon := quadrature_contraction (c := c) (M := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) hα
      (by positivity) (continuousOn_iterate_quadrature hα (n + 1))
      (continuousOn_iterate_quadrature hα n) (fun s hs => ih hs) t ht
    calc ‖quadrature α c ((quadrature α c)^[n + 1] (fun _ => c)) t -
            quadrature α c ((quadrature α c)^[n] (fun _ => c)) t‖
        ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n / 2) * Real.exp (lam α * t) := hcon
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * t) := by
          rw [pow_succ]; ring

private lemma summable_norm_terms {α c : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => ‖terms α c n t‖) := by
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) * Real.exp (lam α * t)) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  calc ‖terms α c n t‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t) :=
        terms_bound hα n ht
    _ = ((1 / 2 : ℝ) * Real.exp (lam α * t)) * (1 / 2 : ℝ) ^ n := by ring

private lemma sum_terms_eq {α c : ℝ} (n : ℕ) (t : ℝ) :
    c + ∑ k ∈ Finset.range n, terms α c k t = (quadrature α c)^[n] (fun _ => c) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp [terms]

private lemma globalFormula_tail_bound {α c : ℝ} (hα : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t‖ ≤
      Real.exp (lam α * t) * (1 / 2 : ℝ) ^ n := by
  have hsum : Summable (fun k => terms α c k t) := (summable_norm_terms hα ht).of_norm
  have hsplit : ∑' k, terms α c k t =
      (∑ k ∈ Finset.range n, terms α c k t) + ∑' k, terms α c (k + n) t :=
    (hsum.sum_add_tsum_nat_add n).symm
  have hdiff : globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t =
      ∑' k, terms α c (k + n) t := by
    unfold globalFormula
    rw [hsplit, ← add_assoc, sum_terms_eq n t, add_sub_cancel_left]
  rw [hdiff]
  have hshift_norm : Summable (fun k => ‖terms α c (k + n) t‖) :=
    (summable_norm_terms hα ht).comp_injective (add_left_injective n)
  have hgeom : Summable (fun k : ℕ =>
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ‖∑' k, terms α c (k + n) t‖
      ≤ ∑' k, ‖terms α c (k + n) t‖ := norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' k, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) * (1 / 2 : ℝ) ^ k := by
        refine hshift_norm.tsum_le_tsum (fun k => ?_) hgeom
        calc ‖terms α c (k + n) t‖
            ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + n) * Real.exp (lam α * t) :=
              terms_bound hα (k + n) ht
          _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) * (1 / 2 : ℝ) ^ k := by
              rw [pow_add]; ring
    _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
        tsum_mul_left
    _ = Real.exp (lam α * t) * (1 / 2 : ℝ) ^ n := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

private lemma continuousOn_globalFormula {α c : ℝ} (hα : 0 < α) :
    ContinuousOn (globalFormula α c) (Ici 0) := by
  intro t₀ ht₀
  have ht₀' : 0 ≤ t₀ := mem_Ici.mp ht₀
  have hT : 0 ≤ t₀ + 1 := by linarith
  have hcont_Icc : ContinuousOn (globalFormula α c) (Icc 0 (t₀ + 1)) := by
    have hunif : TendstoUniformlyOn
        (fun n t => c + ∑ k ∈ Finset.range n, terms α c k t)
        (globalFormula α c) atTop (Icc 0 (t₀ + 1)) := by
      have h1 : TendstoUniformlyOn (fun n t => ∑ k ∈ Finset.range n, terms α c k t)
          (fun t => ∑' k, terms α c k t) atTop (Icc 0 (t₀ + 1)) := by
        refine tendstoUniformlyOn_tsum_nat
          (u := fun k => (1 / 2 : ℝ) * Real.exp (lam α * (t₀ + 1)) * (1 / 2 : ℝ) ^ k) ?_ ?_
        · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        · intro k t ht
          calc ‖terms α c k t‖
              ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * Real.exp (lam α * t) := terms_bound hα k ht.1
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * Real.exp (lam α * (t₀ + 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 lam_pos.le)
            _ = (1 / 2 : ℝ) * Real.exp (lam α * (t₀ + 1)) * (1 / 2 : ℝ) ^ k := by ring
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      intro ε hε
      filter_upwards [h1 ε hε] with n hn t ht
      simpa [globalFormula, dist_eq_norm] using hn t ht
    have hcont_n : ∀ n, ContinuousOn (fun t => c + ∑ k ∈ Finset.range n, terms α c k t)
        (Icc 0 (t₀ + 1)) := by
      intro n
      have h1 := (continuousOn_iterate_quadrature (c := c) hα n).mono
        (show Icc (0 : ℝ) (t₀ + 1) ⊆ Ici 0 from fun _ hx => hx.1)
      exact h1.congr fun t _ => sum_terms_eq n t
    exact hunif.continuousOn (Frequently.of_forall hcont_n)
  have hnhd : Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith, ?_⟩
    intro x ⟨hxlt, hx0⟩
    exact ⟨hx0, le_of_lt hxlt⟩
  exact (hcont_Icc t₀ ⟨ht₀', by linarith⟩).mono_of_mem_nhdsWithin hnhd

private lemma globalFormula_fixed_point {α c : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    globalFormula α c t = quadrature α c (globalFormula α c) t := by
  have hlim1 : Tendsto (fun n => (quadrature α c)^[n + 1] (fun _ => c) t) atTop
      (𝓝 (globalFormula α c t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ => Real.exp (lam α * t) * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp (lam α * t))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖globalFormula α c t - (quadrature α c)^[n + 1] (fun _ => c) t‖
        ≤ Real.exp (lam α * t) * (1 / 2 : ℝ) ^ (n + 1) := globalFormula_tail_bound hα (n + 1) ht
      _ < ε := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
        exact this
  have hlim2 : Tendsto (fun n => quadrature α c ((quadrature α c)^[n] (fun _ => c)) t) atTop
      (𝓝 (quadrature α c (globalFormula α c) t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) atTop
        (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := (h0.const_mul (1 / 2 : ℝ)).mul_const (Real.exp (lam α * t))
      simpa using h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hcon := quadrature_contraction (c := c) (M := (1 / 2 : ℝ) ^ n) hα (by positivity)
      (continuousOn_globalFormula (c := c) hα) (continuousOn_iterate_quadrature (c := c) hα n)
      (fun s hs => by
        rw [mul_comm]
        exact globalFormula_tail_bound (c := c) hα n hs) t ht
    calc ‖quadrature α c (globalFormula α c) t -
            quadrature α c ((quadrature α c)^[n] (fun _ => c)) t‖
        ≤ ((1 / 2 : ℝ) ^ n / 2) * Real.exp (lam α * t) := hcon
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (lam α * t) := by ring
      _ < ε := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
        exact this
  have heq : (fun n => (quadrature α c)^[n + 1] (fun _ => c) t) =
      (fun n => quadrature α c ((quadrature α c)^[n] (fun _ => c)) t) := by
    ext n; exact congrFun (Function.iterate_succ_apply' (quadrature α c) n (fun _ => c)) t
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma globalFormula_zero {α c : ℝ} (hα : 0 < α) : globalFormula α c 0 = c := by
  rw [globalFormula_fixed_point hα le_rfl]
  simp [quadrature, fractionalIntegral]

private lemma globalFormula_mem_Icc {α c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc0 : 0 < c) (hc1 : c < 1) {t : ℝ} (ht : 0 ≤ t) :
    globalFormula α c t ∈ Icc (0 : ℝ) 1 := by
  set u := globalFormula α c
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_globalFormula hα
  have hu_fix : ∀ s ≥ 0, u s = c + fractionalIntegral α (clippedLogistic ∘ u) s :=
    fun s hs => globalFormula_fixed_point hα hs
  have hge0 : 0 ≤ u t := by
    rw [hu_fix t ht]
    have hfi : 0 ≤ fractionalIntegral α (clippedLogistic ∘ u) t := by
      unfold fractionalIntegral
      refine setIntegral_nonneg measurableSet_Ioo fun r hr => ?_
      exact mul_nonneg (kernel_nonneg hα hr.1.le) (clippedLogistic_nonneg _)
    linarith
  refine ⟨hge0, ?_⟩
  by_contra hgt
  push Not at hgt
  have hcomp : IsCompact (Icc (0 : ℝ) t) := isCompact_Icc
  obtain ⟨tstar, htstar_mem, htstar_max⟩ :=
    hcomp.exists_isMaxOn ⟨t, ht, le_rfl⟩ (hu_cont.mono fun x hx => hx.1)
  have hutstar_gt : 1 < u tstar := lt_of_lt_of_le hgt (htstar_max ⟨ht, le_rfl⟩)
  have hu0 : u 0 = c := globalFormula_zero hα
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
    · rw [← h0, hu0] at hutstar_gt; linarith
    · exact hpos
  have hcont_at : ContinuousWithinAt u (Ici 0) tstar := hu_cont tstar htstar_mem.1
  have hev : ∀ᶠ s in 𝓝[Ici 0] tstar, 1 < u s :=
    hcont_at.eventually (isOpen_Ioi.mem_nhds hutstar_gt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  set t1 := max (tstar / 2) (tstar - δ₀ / 2)
  have ht1_pos : 0 < t1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht1_lt : t1 < tstar := max_lt (by linarith) (by linarith)
  have hzero_on : ∀ s ∈ Ico t1 tstar, clippedLogistic (u s) = 0 := by
    intro s ⟨hs1, hs2⟩
    have hs0 : 0 ≤ s := le_trans ht1_pos.le hs1
    have hdist : dist s tstar < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have : tstar - δ₀ / 2 ≤ t1 := le_max_right _ _
      linarith
    have hus : 1 < u s := hδ₀ hdist hs0
    exact clippedLogistic_eq_zero_of_one_le hus.le
  have hg_cont : ContinuousOn (clippedLogistic ∘ u) (Ici 0) :=
    continuous_clippedLogistic.comp_continuousOn hu_cont
  have hg0_pos : 0 < clippedLogistic (u 0) := by
    rw [hu0, clippedLogistic_eq_logistic ⟨hc0.le, hc1.le⟩]
    unfold logistic
    nlinarith
  have hev0 : ∀ᶠ s in 𝓝[Ici 0] 0, 0 < clippedLogistic (u s) :=
    (hg_cont 0 (Set.mem_Ici.mpr le_rfl)).eventually (isOpen_Ioi.mem_nhds hg0_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hev0
  set ε := min (t1 / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_t1 : ε < t1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos_on : ∀ s ∈ Ioo 0 ε, 0 < clippedLogistic (u s) := by
    intro s ⟨hs0, hsε⟩
    have hdist : dist s 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      have : ε ≤ ε₀ / 2 := min_le_right _ _
      linarith
    exact hε₀ hdist hs0.le
  have hint_tstar : IntegrableOn (fun s => kernel α (tstar - s) * clippedLogistic (u s))
      (Ioo 0 tstar) := by
    have h1 : IntervalIntegrable (fun r => kernel α r * (clippedLogistic ∘ u) (tstar - r))
        volume 0 tstar :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htstar_mem.1).mpr
        (integrableOn_kernel_mul_of_continuousOn hα htstar_mem.1 hg_cont)
    have h2 : IntervalIntegrable
        (fun s => kernel α (tstar - s) * (clippedLogistic ∘ u) (tstar - (tstar - s)))
        volume 0 tstar := by
      simpa [sub_self, sub_zero] using (h1.comp_sub_left tstar).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le htstar_mem.1).mp h2).congr
      (Eventually.of_forall fun s => by simp [Function.comp_apply, sub_sub_cancel])
  have hint_t1 : IntegrableOn (fun s => kernel α (t1 - s) * clippedLogistic (u s)) (Ioo 0 t1) := by
    have h1 : IntervalIntegrable (fun r => kernel α r * (clippedLogistic ∘ u) (t1 - r))
        volume 0 t1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht1_pos.le).mpr
        (integrableOn_kernel_mul_of_continuousOn hα ht1_pos.le hg_cont)
    have h2 : IntervalIntegrable
        (fun s => kernel α (t1 - s) * (clippedLogistic ∘ u) (t1 - (t1 - s)))
        volume 0 t1 := by
      simpa [sub_self, sub_zero] using (h1.comp_sub_left t1).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht1_pos.le).mp h2).congr
      (Eventually.of_forall fun s => by simp [Function.comp_apply, sub_sub_cancel])
  have hu_tstar_eq : u tstar = c + ∫ s in Ioo 0 t1, kernel α (tstar - s) * clippedLogistic (u s) := by
    rw [hu_fix tstar htstar_mem.1, fractionalIntegral_symm]
    congr 1
    simp only [Function.comp_apply]
    have hunion : Ioo 0 tstar = Ioo 0 t1 ∪ Ico t1 tstar :=
      (Ioo_union_Ico_eq_Ioo ht1_pos ht1_lt.le).symm
    have hdisj : Disjoint (Ioo 0 t1) (Ico t1 tstar) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs2.1 hs1.2
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_tstar.mono_set (Ioo_subset_Ioo_right ht1_lt.le))
      (hint_tstar.mono_set (fun s hs => ⟨lt_of_lt_of_le ht1_pos hs.1, hs.2⟩))]
    have hzero_int : ∫ s in Ico t1 tstar, kernel α (tstar - s) * clippedLogistic (u s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rw [hzero_on s hs, mul_zero]
    rw [hzero_int, add_zero]
  have hu_t1_eq : u t1 = c + ∫ s in Ioo 0 t1, kernel α (t1 - s) * clippedLogistic (u s) := by
    rw [hu_fix t1 ht1_pos.le, fractionalIntegral_symm]
    rfl
  have hdiff_pos : 0 < u t1 - u tstar := by
    rw [hu_t1_eq, hu_tstar_eq, add_sub_add_left_eq_sub,
      ← integral_sub hint_t1 (hint_tstar.mono_set (Ioo_subset_Ioo_right ht1_lt.le))]
    have hint_diff : IntegrableOn
        (fun s => kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s)) (Ioo 0 t1) :=
      hint_t1.sub (hint_tstar.mono_set (Ioo_subset_Ioo_right ht1_lt.le))
    have hnonneg : ∀ s ∈ Ioo 0 t1,
        0 ≤ kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s) := by
      intro s hs
      have hk : kernel α (tstar - s) ≤ kernel α (t1 - s) := by
        unfold kernel
        refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hα).le
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith) (by linarith)
      nlinarith [clippedLogistic_nonneg (u s)]
    have hstrict : ∀ s ∈ Ioo 0 ε,
        0 < kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s) := by
      intro s hs
      have hk : kernel α (tstar - s) < kernel α (t1 - s) := by
        unfold kernel
        refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos hα)
        exact Real.rpow_lt_rpow_of_neg (by linarith [hs.2, hε_lt_t1]) (by linarith) (by linarith)
      have hgpos : 0 < clippedLogistic (u s) := hpos_on s hs
      nlinarith
    have hsub_int : ∫ s in Ioo 0 ε, (kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s)) ≤
        ∫ s in Ioo 0 t1, (kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s)) := by
      refine setIntegral_mono_set hint_diff ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hnonneg s hs
      · exact Eventually.of_forall (Ioo_subset_Ioo_right hε_lt_t1.le)
    have hpos_eps : 0 < ∫ s in Ioo 0 ε, (kernel α (t1 - s) * clippedLogistic (u s) -
          kernel α (tstar - s) * clippedLogistic (u s)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioo 0 ε ⊆ Function.support (fun s =>
            kernel α (t1 - s) * clippedLogistic (u s) -
              kernel α (tstar - s) * clippedLogistic (u s)) ∩ Ioo 0 ε := by
          intro s hs
          exact ⟨ne_of_gt (hstrict s hs), hs⟩
        have hvol : 0 < volume (Ioo (0 : ℝ) ε) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact lt_of_lt_of_le hvol (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hstrict s hs).le
      · exact hint_diff.mono_set (Ioo_subset_Ioo_right hε_lt_t1.le)
    exact lt_of_lt_of_le hpos_eps hsub_int
  have ht1_le : u t1 ≤ u tstar := htstar_max ⟨ht1_pos.le, le_trans ht1_lt.le htstar_mem.2⟩
  linarith

private lemma globalFormula_isLogistic {α c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc0 : 0 < c) (hc1 : c < 1) :
    IsLogisticSolution α c (globalFormula α c) := by
  refine ⟨continuousOn_globalFormula hα, fun t ht => globalFormula_mem_Icc hα hα1 hc0 hc1 ht,
    fun t ht => ?_⟩
  rw [globalFormula_fixed_point hα ht]
  unfold quadrature fractionalIntegral
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [Function.comp_apply]
  rw [clippedLogistic_eq_logistic (globalFormula_mem_Icc hα hα1 hc0 hc1 (by linarith [hr.2]))]

private lemma globalFormula_isCaputo {α c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc0 : 0 < c) (hc1 : c < 1) :
    IsCaputoSolution α c (globalFormula α c) := by
  set u := globalFormula α c
  have hlog : IsLogisticSolution α c u := globalFormula_isLogistic hα hα1 hc0 hc1
  refine ⟨globalFormula_zero hα, fun p hp => ?_⟩
  set g : ℝ → ℝ := logistic ∘ u
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hcont_l : Continuous logistic := by unfold logistic; fun_prop
    exact hcont_l.comp_continuousOn hlog.1
  have hg_nonneg : ∀ s ≥ 0, 0 ≤ g s := by
    intro s hs
    have hmem := hlog.2.1 s hs
    simp only [g, Function.comp_apply, logistic]
    nlinarith [hmem.1, hmem.2]
  have hg_le : ∀ s ≥ 0, g s ≤ 1 / 4 := by
    intro s hs
    have hmem := hlog.2.1 s hs
    simp only [g, Function.comp_apply, logistic]
    nlinarith [sq_nonneg (u s - 1 / 2)]
  have hu_int : IntegrableOn (fun t => Real.exp (-(p * t)) * u t) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul hp).mul_const 1) ?_ ?_
    · have h1 : AEStronglyMeasurable (fun t => Real.exp (-(p * t))) (volume.restrict (Ioi 0)) :=
        (by fun_prop : Continuous fun t => Real.exp (-(p * t))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
        (hlog.1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      exact h1.mul h2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmem := hlog.2.1 t ht.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hmem.1]
      exact mul_le_mul_of_nonneg_left hmem.2 (Real.exp_pos _).le
  have hc_int : IntegrableOn (fun t => Real.exp (-(p * t)) * c) (Ioi 0) :=
    (integrableOn_exp_neg_mul hp).mul_const c
  have hlap_c : laplace p (fun _ => c) = c / p := by
    unfold laplace
    rw [integral_mul_const, integral_exp_neg_mul hp]
    ring
  have hlap_sub : laplace p u - c / p =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * fractionalIntegral α g t := by
    rw [← hlap_c]
    unfold laplace
    rw [← integral_sub hu_int hc_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hlog.2.2 t ht.le]
    ring
  -- Fubini on Ioi 0 × Ioi 0
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun t r =>
    if r < t then Real.exp (-(p * t)) * (kernel α r * g (t - r)) else 0
  have hF_full : Measurable (Function.uncurry F) := by
    have hset_meas : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
      isOpen_lt continuous_snd continuous_fst |>.measurableSet
    have hg_ext_meas : Measurable (fun x : ℝ => g (max 0 x)) :=
      (hg_cont.comp_continuous (continuous_const.max continuous_id)
        (fun x => le_max_left 0 x)).measurable
    have hbase : Measurable (fun q : ℝ × ℝ =>
        Real.exp (-(p * q.1)) * (kernel α q.2 * g (max 0 (q.1 - q.2)))) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => Real.exp (-(p * q.1))) := by fun_prop
      have hm2 : Measurable (fun q : ℝ × ℝ => kernel α q.2) := by
        unfold kernel; fun_prop
      have hm3 : Measurable (fun q : ℝ × ℝ => g (max 0 (q.1 - q.2))) :=
        hg_ext_meas.comp (measurable_fst.sub measurable_snd)
      exact hm1.mul (hm2.mul hm3)
    have hfull : Measurable (fun q : ℝ × ℝ =>
        if q.2 < q.1 then Real.exp (-(p * q.1)) *
          (kernel α q.2 * g (max 0 (q.1 - q.2))) else 0) :=
      Measurable.ite hset_meas hbase measurable_const
    have heq : Function.uncurry F = fun q : ℝ × ℝ =>
        if q.2 < q.1 then Real.exp (-(p * q.1)) *
          (kernel α q.2 * g (max 0 (q.1 - q.2))) else 0 := by
      ext q
      simp only [Function.uncurry, F]
      split_ifs with hlt
      · rw [max_eq_right (by linarith)]
      · rfl
    rw [heq]
    exact hfull
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    hF_full.aestronglyMeasurable
  have hshift_r : ∀ r : ℝ, 0 < r →
      (∫ t, F t r ∂μ) = kernel α r * Real.exp (-(p * r)) * laplace p g := by
    intro r hr
    have h1 : ∫ t, F t r ∂μ =
        ∫ t in Ioi r, Real.exp (-(p * t)) * (kernel α r * g (t - r)) := by
      simp only [μ, F]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext t
      by_cases hrt : r < t
      · have ht0 : 0 < t := lt_trans hr hrt
        simp [hrt, ht0]
      · simp [hrt]
    rw [h1]
    have h2 : ∫ t in Ioi r, Real.exp (-(p * t)) * (kernel α r * g (t - r)) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(p * (s + r))) * (kernel α r * g s) := by
      have htr := integral_add_right_eq_self (μ := volume)
        (fun s => Set.indicator (Ioi r) (fun t => Real.exp (-(p * t)) * (kernel α r * g (t - r))) s) r
      rw [integral_indicator measurableSet_Ioi] at htr
      rw [← htr, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext s
      by_cases hs : 0 < s
      · have hsr : r < s + r := by linarith
        simp [hs, hsr, add_sub_cancel_right]
      · have hsr : ¬ r < s + r := by linarith
        simp [hs, hsr]
    rw [h2]
    have h3 : ∫ s in Ioi (0 : ℝ), Real.exp (-(p * (s + r))) * (kernel α r * g s) =
        ∫ s in Ioi (0 : ℝ), (kernel α r * Real.exp (-(p * r))) * (Real.exp (-(p * s)) * g s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [show -(p * (s + r)) = -(p * r) + -(p * s) by ring, Real.exp_add]
      ring
    rw [h3, integral_const_mul]
    rfl
  have hF_int_r : ∀ r : ℝ, 0 < r → Integrable (fun t => F t r) μ := by
    intro r hr
    have hdom : IntegrableOn (fun t => Real.exp (-(p * t)) * (kernel α r * (1 / 4))) (Ioi 0) :=
      (integrableOn_exp_neg_mul hp).mul_const _
    refine Integrable.mono' hdom ?_ ?_
    · exact (hF_full.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [F]
      split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (kernel_nonneg hα hr.le)
            (hg_nonneg _ (by linarith))))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg_le _ (by linarith)) (kernel_nonneg hα hr.le))
          (Real.exp_pos _).le
      · rw [norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (kernel_nonneg hα hr.le) (by norm_num))
  have hF_prod_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hF_int_r r hr
    · have hdom : Integrable (fun r => (kernel α r * Real.exp (-(p * r))) * |laplace p g|) μ :=
        (integrableOn_kernel_mul_exp hα hp).mul_const _
      refine Integrable.mono' hdom ?_ ?_
      · exact hF_full.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hnonneg : ∀ t, 0 ≤ F t r := fun t => by
          simp only [F]
          split_ifs with hlt
          · exact mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (kernel_nonneg hα hr.le) (hg_nonneg _ (by linarith)))
          · exact le_rfl
        have h1 : ∫ t, ‖F t r‖ ∂μ = ∫ t, F t r ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
        simp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1,
          hshift_r r hr]
        exact mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (kernel_nonneg hα hr.le) (Real.exp_pos _).le)
  have hlhs_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * fractionalIntegral α g t =
      ∫ t, ∫ r, F t r ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    unfold fractionalIntegral
    rw [← integral_const_mul]
    simp only [μ, F]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext r
    by_cases hr : r ∈ Ioo 0 t
    · simp [hr, hr.1, hr.2]
    · by_cases hr0 : 0 < r
      · have hnot : ¬ r < t := fun hlt => hr ⟨hr0, hlt⟩
        simp [hr, hr0, hnot]
      · simp [hr, hr0]
  have hswap : ∫ t, ∫ r, F t r ∂μ ∂μ = ∫ r, ∫ t, F t r ∂μ ∂μ :=
    integral_integral_swap hF_prod_int
  have hrhs_eq : ∫ r, ∫ t, F t r ∂μ ∂μ = p ^ (-α) * laplace p g := by
    have h1 : ∫ r, ∫ t, F t r ∂μ ∂μ =
        ∫ r in Ioi (0 : ℝ), (kernel α r * Real.exp (-(p * r))) * laplace p g :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => hshift_r r hr
    rw [h1, integral_mul_const, integral_kernel_mul_exp hα hp]
  rw [hlap_sub, hlhs_eq, hswap, hrhs_eq, ← mul_assoc, ← Real.rpow_add hp, add_neg_cancel,
    Real.rpow_zero, one_mul]

private lemma isLogistic_unique {α c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc0 : 0 < c) (hc1 : c < 1) {v : ℝ → ℝ} (hv : IsLogisticSolution α c v) :
    EqOn v (globalFormula α c) (Ici 0) := by
  have hu : IsLogisticSolution α c (globalFormula α c) := globalFormula_isLogistic hα hα1 hc0 hc1
  have hv_fix : ∀ t ≥ 0, v t = quadrature α c v t := by
    intro t ht
    rw [hv.2.2 t ht]
    unfold quadrature fractionalIntegral
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [Function.comp_apply]
    rw [clippedLogistic_eq_logistic (hv.2.1 (t - r) (by linarith [hr.2]))]
  have hbound : ∀ n : ℕ, ∀ t ≥ 0,
      ‖v t - globalFormula α c t‖ ≤ (1 / 2 : ℝ) ^ n * Real.exp (lam α * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, one_mul, Real.norm_eq_abs]
      have hv_mem := hv.2.1 t ht
      have hu_mem := hu.2.1 t ht
      have habs : |v t - globalFormula α c t| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hv_mem.1, hu_mem.2], by linarith [hv_mem.2, hu_mem.1]⟩
      exact habs.trans (Real.one_le_exp (mul_nonneg lam_pos.le ht))
    | succ n ih =>
      intro t ht
      rw [hv_fix t ht, globalFormula_fixed_point hα ht]
      have hcon := quadrature_contraction (c := c) (M := (1 / 2 : ℝ) ^ n) hα (by positivity)
        hv.1 hu.1 ih t ht
      calc ‖quadrature α c v t - quadrature α c (globalFormula α c) t‖
          ≤ ((1 / 2 : ℝ) ^ n / 2) * Real.exp (lam α * t) := hcon
        _ = (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * t) := by rw [pow_succ]; ring
  intro t ht
  have hle0 : ‖v t - globalFormula α c t‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) ?_ (fun n => hbound n t ht)
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.mul_const (Real.exp (lam α * t))
  have hnorm0 : ‖v t - globalFormula α c t‖ = 0 := le_antisymm hle0 (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end OMA.P_arxiv_2105_00779

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00779.main := by
  intro α c hα hα1 hc0 hc1
  refine ⟨OMA.P_arxiv_2105_00779.globalFormula_isLogistic hα hα1 hc0 hc1,
    OMA.P_arxiv_2105_00779.globalFormula_isCaputo hα hα1 hc0 hc1,
    fun t ht => OMA.P_arxiv_2105_00779.summable_norm_terms hα ht,
    fun n t ht => OMA.P_arxiv_2105_00779.globalFormula_tail_bound hα n ht,
    fun u hu => OMA.P_arxiv_2105_00779.isLogistic_unique hα hα1 hc0 hc1 hu⟩
