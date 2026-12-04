import OMAStatements.S_mo_330474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs a, sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs b, sq_nonneg a]
  have hid : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  refine ⟨hid, ?_, ?_⟩
  · intro m n hmn
    rw [hid]
    have : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs m, sq_nonneg n]
      · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs n, sq_nonneg m]
    nlinarith
  · intro m n h1 h2
    have h3 : (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) = 0 := by rw [← hid, h1, h2]; ring
    have h4 : m ^ 2 + n ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · exact h
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
