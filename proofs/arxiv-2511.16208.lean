import OMAStatements.S_arxiv_2511_16208
import Mathlib

/-!
Pointwise bound: when a ≤ y, y = y ^ (1 - p) * y ^ p ≤ a ^ (1 - p) * y ^ p since the exponent
1 - p is nonpositive; otherwise the indicator vanishes. Then integrate.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16208.main := by
  intro Ω _ μ Y hY a ha haFinite p hp
  rw [← MeasureTheory.lintegral_const_mul _ (hY.pow_const p)]
  refine MeasureTheory.lintegral_mono fun ω => ?_
  by_cases h : a ≤ Y ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | a ≤ Y ω} from h)]
    have ha0 : a ≠ 0 := ha.ne'
    by_cases hyt : Y ω = ⊤
    · have hap : a ^ (1 - p) ≠ 0 := by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact ha0 h1
        · exact haFinite h1
      rw [hyt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top hap]
    · have hy0 : Y ω ≠ 0 := (lt_of_lt_of_le ha h).ne'
      have e : (1 - p) = -(p - 1) := by ring
      calc Y ω = Y ω ^ ((1 - p) + p) := by rw [sub_add_cancel, ENNReal.rpow_one]
        _ = Y ω ^ (1 - p) * Y ω ^ p := ENNReal.rpow_add _ _ hy0 hyt
        _ ≤ a ^ (1 - p) * Y ω ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [e, ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hp))
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ Y ω} from h)]
    exact zero_le
