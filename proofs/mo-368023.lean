import OMAStatements.S_mo_368023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1, ?_, ?_, ?_⟩
  · intro a b c x
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
      rcases hc c with rfl | rfl <;> rcases hc x with rfl | rfl <;> simp [h11, h01]
  · intro a b c
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
      rcases hc c with rfl | rfl <;> simp [h01]
  · rintro ⟨e, he⟩
    have h1 := he 1 1 1
    have h2 := he 0 0 1
    have h3 := he 1 0 0
    simp only [h11, h01, add_zero, zero_add, and_self, false_and, and_false, if_true,
      if_false] at h1 h2 h3
    -- h1 : -1 = e 1 1 * (e 0 1)⁻¹ * e 1 0 * (e 1 1)⁻¹
    -- h2 : 1 = e 0 1 * (e 0 1)⁻¹ * e 0 1 * (e 0 0)⁻¹
    -- h3 : 1 = e 0 0 * (e 1 0)⁻¹ * e 1 0 * (e 1 0)⁻¹
    have e2 : e 0 1 = e 0 0 := by
      have : (1 : ℂˣ) = e 0 1 * (e 0 0)⁻¹ := by simpa using h2
      exact (mul_inv_eq_one.mp this.symm)
    have e3 : e 0 0 = e 1 0 := by
      have : (1 : ℂˣ) = e 0 0 * (e 1 0)⁻¹ := by simpa using h3
      exact (mul_inv_eq_one.mp this.symm)
    have e1 : (-1 : ℂˣ) = e 1 0 * (e 0 1)⁻¹ := by
      rw [h1]
      rw [mul_right_comm (e 1 1 * (e 0 1)⁻¹), mul_right_comm (e 1 1), mul_inv_cancel, one_mul,
        mul_comm]
    rw [e2, e3, mul_inv_cancel] at e1
    have h := congrArg Units.val e1
    norm_num at h
