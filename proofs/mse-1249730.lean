import OMAStatements.S_mse_1249730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1249730.main := by
  intro G _ a x ha h hx
  obtain ⟨f, hf⟩ : ∃ f : G →* G, ∀ y, f y = a⁻¹ * y * a :=
    ⟨(MulAut.conj a⁻¹).toMonoidHom, fun y => by simp⟩
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have h2 : f (x ^ 2) = x ^ 3 := by
    rw [hf]
    exact h
  have h4 : f (x ^ 4) = x ^ 6 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by group, map_pow, h2]
    group
  have h6 : f (x ^ 6) = x ^ 9 := by
    rw [show x ^ 6 = (x ^ 2) ^ 3 by group, map_pow, h2]
    group
  have hff : ∀ y, f (f y) = y := by
    intro y
    rw [hf, hf, hai, show a * (a * y * a) * a = (a * a) * y * (a * a) by group, ha, one_mul, mul_one]
  have h9 : x ^ 9 = x ^ 4 := by
    rw [← h6, ← h4, hff]
  have h5 : x ^ 5 = 1 := by
    have h45 : x ^ 4 * x ^ 5 = x ^ 4 * 1 := by
      rw [mul_one, ← pow_add]
      exact h9
    exact mul_left_cancel h45
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime h5 hx
