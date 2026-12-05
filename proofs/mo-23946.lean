import OMAStatements.S_mo_23946
import Mathlib

/-!
By `Real.sin_eq_zero_iff`, sin (π x) = 0 iff n π = π x for some integer n, and π is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero (by rw [hn, mul_comm])⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩
