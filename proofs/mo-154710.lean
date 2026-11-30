import OMAStatements.S_mo_154710
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}
  have hΩopen : IsOpen Ω := by
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
      isOpen_lt continuous_snd (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hΩconn : IsConnected Ω := by
    have hc : IsConnected ((Ioi (0:ℝ)) ×ˢ (Ioo (0:ℝ) 1)) :=
      (isConnected_Ioi).prod (isConnected_Ioo one_pos)
    have himg : Ω = (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) ''
        ((Ioi (0:ℝ)) ×ˢ (Ioo (0:ℝ) 1)) := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(p.1, p.2 * Real.exp (2 * p.1)), ⟨h1, mul_pos h2 (Real.exp_pos _), ?_⟩, ?_⟩
        · have h4 : p.2 * Real.exp (2 * p.1) < Real.exp (-2 * p.1) * Real.exp (2 * p.1) :=
            mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
          rwa [← Real.exp_add, show -2 * p.1 + 2 * p.1 = 0 by ring, Real.exp_zero] at h4
        · refine Prod.ext rfl ?_
          show p.2 * Real.exp (2 * p.1) * Real.exp (-2 * p.1) = p.2
          rw [mul_assoc, ← Real.exp_add, show 2 * p.1 + -2 * p.1 = 0 by ring, Real.exp_zero,
            mul_one]
      · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
        refine ⟨h1, mul_pos h2 (Real.exp_pos _), ?_⟩
        have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-2 * q.1))
        rwa [one_mul] at h4
    rw [himg]
    exact hc.image _ (by fun_prop : Continuous _).continuousOn
  have hlap : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 +
      iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2) = fun p => p.2 * Real.exp p.1 := by
    funext p
    simp [iteratedDeriv_succ]
  have hmix : (fun p : ℝ × ℝ => deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2)
      = fun p => Real.exp p.1 := by
    funext p
    simp
  have hcont : Continuous (fun p : ℝ × ℝ => p.2 * Real.exp p.1) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ => (p.2 * Real.exp p.1) ^ 2) (volume.restrict Ω) := by
    have hg : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * p.1) * (1:ℝ))
        ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
      apply Integrable.mul_prod (f := fun x : ℝ => Real.exp (-2 * x)) (g := fun _ : ℝ => (1:ℝ))
      · exact exp_neg_integrableOn_Ioi 0 (by norm_num)
      · exact integrable_const _
    rw [Measure.prod_restrict] at hg
    have hsub : Ω ⊆ (Ioi (0:ℝ)) ×ˢ (Ioo (0:ℝ) 1) := by
      rintro p ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3.trans ?_⟩
      have h4 := Real.exp_lt_exp.2 (show -2 * p.1 < 0 by linarith)
      rwa [Real.exp_zero] at h4
    have hg' : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-2 * p.1) * (1:ℝ)) Ω :=
      IntegrableOn.mono_set hg hsub
    refine Integrable.mono' hg' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hΩmeas]
    refine Filter.Eventually.of_forall ?_
    rintro p ⟨h1, h2, h3⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
    have h4 : p.2 * Real.exp p.1 ≤ Real.exp (-2 * p.1) * Real.exp p.1 :=
      mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le
    have h5 : Real.exp (-2 * p.1) * Real.exp p.1 = Real.exp (-p.1) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : 0 ≤ p.2 * Real.exp p.1 := (mul_pos h2 (Real.exp_pos _)).le
    calc (p.2 * Real.exp p.1) ^ 2 ≤ (Real.exp (-p.1)) ^ 2 := by
          rw [← h5]; exact pow_le_pow_left₀ h6 h4 2
      _ = Real.exp (-2 * p.1) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hnot : ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict Ω) := by
    intro h
    have h2 : Integrable (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (volume.restrict Ω) :=
      (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
    have h3 : Integrable (Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (integrable_indicator_iff hΩmeas).2 h2
    have h4 := h3.integral_prod_left
    have h5 : (fun x : ℝ => ∫ y, Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y))
        = (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : 0 < x
      · have h7 : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y))
            = (Ioo (0:ℝ) (Real.exp (-2 * x))).indicator (fun _ => Real.exp x ^ 2) := by
          funext y
          by_cases hy : y ∈ Ioo (0:ℝ) (Real.exp (-2 * x))
          · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ Ω from ⟨hx, hy.1, hy.2⟩)]
          · rw [indicator_of_notMem hy,
              indicator_of_notMem (fun hm : (x, y) ∈ Ω => hy ⟨hm.2.1, hm.2.2⟩)]
        rw [h7, integral_indicator measurableSet_Ioo,
          indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx), setIntegral_const]
        simp only [Measure.real, Real.volume_Ioo, sub_zero, smul_eq_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        rw [show -2 * x + ((2:ℕ):ℝ) * x = 0 by push_cast; ring, Real.exp_zero]
      · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
        have h7 : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y))
            = fun _ => (0:ℝ) := by
          funext y
          exact indicator_of_notMem (fun hm : (x, y) ∈ Ω => hx hm.1) _
        rw [h7]; simp
    rw [h5, integrable_indicator_iff measurableSet_Ioi] at h4
    simp [integrableOn_const_iff] at h4
  refine ⟨Ω, fun p => p.2 * Real.exp p.1, hΩopen, hΩconn, by fun_prop, ?_, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hint
  · show MemLp (fun p : ℝ × ℝ => iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 +
      iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2) 2 _
    rw [hlap]
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hint
  · show ¬ MemLp (fun p : ℝ × ℝ =>
      deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2) 2 _
    rw [hmix]
    exact hnot
