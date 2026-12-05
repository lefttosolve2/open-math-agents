import OMAStatements.S_mse_4452029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4452029.main := by
  rintro ⟨n, h⟩
  have key : ∀ a : ZMod 16, a ^ 4 = 0 ∨ a ^ 4 = 1 := by decide
  have four : ∀ t : ℤ, t ^ 4 % 16 = 0 ∨ t ^ 4 % 16 = 1 := by
    intro t
    rcases key (t : ZMod 16) with h1 | h1
    · left
      have h2 : ((t ^ 4 : ℤ) : ZMod 16) = ((0 : ℤ) : ZMod 16) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
    · right
      have h2 : ((t ^ 4 : ℤ) : ZMod 16) = ((1 : ℤ) : ZMod 16) := by push_cast; exact h1
      rw [ZMod.intCast_eq_intCast_iff'] at h2
      omega
  rw [Fin.sum_univ_eight] at h
  have h0 := four (n 0)
  have h1 := four (n 1)
  have h2 := four (n 2)
  have h3 := four (n 3)
  have h4 := four (n 4)
  have h5 := four (n 5)
  have h6 := four (n 6)
  have h7 := four (n 7)
  omega
