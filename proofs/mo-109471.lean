import OMAStatements.S_mo_109471
import Mathlib

/-!
With k = c/‖b‖², ⟪b, k b⟫ = k ‖b‖² = c. If ⟪b, x⟫ = c then ⟪v, x - v⟫ = k c - k c = 0,
and expanding ‖v + (x - v)‖² gives the Pythagorean identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb v
  have hv : v = (c / ‖b‖ ^ 2) • b := rfl
  clear_value v
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b v = c := by
    rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hb2]
  refine ⟨h1, fun hx => ?_⟩
  have e1 : inner ℝ v x = c / ‖b‖ ^ 2 * c := by rw [hv, real_inner_smul_left, hx]
  have e2 : inner ℝ v v = c / ‖b‖ ^ 2 * c := by
    rw [hv, real_inner_smul_left, ← hv, h1]
  have h0 : inner ℝ v (x - v) = 0 := by rw [inner_sub_right, e1, e2, sub_self]
  calc ‖x‖ ^ 2 = ‖v + (x - v)‖ ^ 2 := by simp
    _ = ‖v‖ ^ 2 + ‖x - v‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring
