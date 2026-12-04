import OMAStatements.S_mo_330474
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  have hid : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  refine ⟨hid, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · rw [hid]
    have : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg n]
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg m]
    nlinarith
  · have h3 : (a^2+b^2)*(m^2+n^2) = 0 := by rw [← hid, h1, h2]; ring
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
