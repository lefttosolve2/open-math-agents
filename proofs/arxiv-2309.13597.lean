import OMAStatements.S_arxiv_2309_13597

/-!
Proof of OMA.S_arxiv_2309_13597.main.

(1) `‖k₂ t‖^p = t^{p(α-1)} / Γ(α)^p` on `(0,T)` and `p(α-1) > -1` because `p(1-α) < 1`, so
`integrableOn_Ioo_rpow_iff` and `integrable_norm_rpow_iff` give `k₂ ∈ L^p(0,T)`.
(2) `|k₂ ξ|² = ξ^{2α-2}/Γ(α)²` on `[0,a]` and `∫₀^a ξ^{2α-2} = a^{2α-1}/(2α-1)` (`integral_rpow`).
-/

open OMA.S_arxiv_2309_13597 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13597.main := by
  intro α hα1 hα2
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · intro T hT p hp2 hp
    have hp0 : 0 < p := by linarith
    have hpα : -1 < p * (α - 1) := by
      have h1 : 0 < 1 - α := by linarith
      have h := mul_lt_mul_of_pos_right hp h1
      rw [inv_mul_cancel₀ h1.ne'] at h
      nlinarith [h]
    have hmeas : MeasureTheory.AEStronglyMeasurable (k2 α)
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)) := by
      unfold k2
      exact (Measurable.div_const (Measurable.pow_const measurable_id _) _).aestronglyMeasurable
    rw [← MeasureTheory.integrable_norm_rpow_iff hmeas (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (p * (α - 1)) / Real.Gamma α ^ p)
        (Set.Ioo (0 : ℝ) T) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 hpα).div_const _
    refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioo
    have hx0 : 0 < x := hx.1
    unfold k2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.div_rpow (by positivity) hG.le,
      ← Real.rpow_mul hx0.le, mul_comm]
  · intro a ha
    have hr : -1 < 2 * α - 2 := by linarith
    have e : ∀ ξ ∈ Set.uIcc (0 : ℝ) a, |k2 α ξ| ^ 2 = ξ ^ (2 * α - 2) / Real.Gamma α ^ 2 := by
      intro ξ hξ
      rw [Set.uIcc_of_le ha] at hξ
      unfold k2
      rw [sq_abs, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hξ.1]
      congr 2
      push_cast; ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div,
      integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
    have h2 : 2 * α - 2 + 1 = 2 * α - 1 := by ring
    rw [h2]
    have h3 : 2 * α - 1 ≠ 0 := by linarith
    field_simp
