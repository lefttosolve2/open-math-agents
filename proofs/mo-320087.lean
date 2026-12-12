import OMAStatements.S_mo_320087
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_320087.main := by
  intro X k p B hpos bound c hc
  have hb : 0 < B := hpos.trans_le ((le_abs_self _).trans (bound p))
  let R := (c * B + 1) / Real.sqrt (k p)
  have hr : 0 < R := by unfold R; positivity
  have eq : R * Real.sqrt (k p) = c * B + 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨R, R^2 / B, hr, by positivity, ?_, ?_⟩
  · intro x
    rw [abs_div, abs_of_nonneg (sq_nonneg R)]
    exact div_le_div_of_nonneg_right (bound x) (sq_nonneg _)
  · intro N _ _ a b d gauss
    have low : 4 * (k p / R^2) ≤ ‖a+d‖^2 := by
      have h := sq_nonneg ‖a-d‖
      rw [norm_sub_sq_real] at h
      rw [norm_add_sq_real]
      linarith [sq_nonneg ‖b‖]
    rw [one_div, inv_div, max_self]
    have gap : c * (B / R^2) < Real.sqrt (k p) / R := by
      field_simp
      linarith
    apply gap.trans_le
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow, Real.sq_sqrt hpos.le]
    linarith [show 0 < k p / R^2 by positivity]
