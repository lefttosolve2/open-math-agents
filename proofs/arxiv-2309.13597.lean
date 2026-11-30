import OMAStatements.S_arxiv_2309_13597

open OMA.S_arxiv_2309_13597

namespace OMA.P_arxiv_2309_13597

theorem partA : ∀ α : ℝ, 1 / 2 < α → α < 1 →
      ∀ T : ℝ, 0 < T → ∀ p : ℝ, 2 < p → p < (1 - α)⁻¹ →
        MeasureTheory.MemLp (k2 α) (ENNReal.ofReal p)
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  intro α hα1 hα2 T hT p hp1 hp2
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hmeas : MeasureTheory.AEStronglyMeasurable (k2 α)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)) := by
    unfold k2
    exact ((measurable_id.pow_const _).div_const _).aestronglyMeasurable
  rw [← MeasureTheory.integrable_norm_rpow_iff hmeas hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hexp : -1 < (α - 1) * p := by
    have h1 : 0 < 1 - α := by linarith
    have h2 := mul_lt_mul_of_pos_right hp2 h1
    rw [inv_mul_cancel₀ h1.ne'] at h2
    nlinarith
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ ((α - 1) * p) * (Real.Gamma α ^ p)⁻¹)
      (Set.Ioo 0 T) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hexp).mul_const _
  refine hint.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have hx0 : 0 < x := hx.1
  simp only [k2, Real.norm_eq_abs]
  rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hx0 _) hG), Real.div_rpow
    (Real.rpow_pos_of_pos hx0 _).le hG.le, ← Real.rpow_mul hx0.le, div_eq_mul_inv]

theorem partB : ∀ α : ℝ, 1 / 2 < α → α < 1 →
      ∀ a : ℝ, 0 ≤ a →
        ∫ ξ in (0 : ℝ)..a, |k2 α ξ| ^ 2 = a ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1)) := by
  intro α hα1 hα2 a ha
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hcongr : Set.EqOn (fun ξ => |k2 α ξ| ^ 2) (fun ξ => ξ ^ (2 * α - 2) / Real.Gamma α ^ 2)
      (Set.uIcc 0 a) := by
    intro ξ hξ
    rw [Set.uIcc_of_le ha] at hξ
    simp only [k2, sq_abs, div_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.1]
    congr 1; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    integral_rpow (Or.inl (by linarith))]
  have e : 2 * α - 2 + 1 = 2 * α - 1 := by ring
  rw [e, Real.zero_rpow (by linarith), sub_zero]
  have : (2 * α - 1) ≠ 0 := by linarith
  field_simp

end OMA.P_arxiv_2309_13597

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13597.main := by
  intro α hα1 hα2
  exact ⟨OMA.P_arxiv_2309_13597.partA α hα1 hα2, OMA.P_arxiv_2309_13597.partB α hα1 hα2⟩
