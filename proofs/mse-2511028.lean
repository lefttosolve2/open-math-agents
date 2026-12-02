import OMAStatements.S_mse_2511028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2511028.main := by
  rintro ⟨r, hr⟩
  have h1 : (r : ℝ) ^ 3 = ((6 : ℤ) : ℝ) := by
    have h' : ((r ^ 3 : ℚ) : ℝ) = ((6 : ℚ) : ℝ) := by rw [hr]
    push_cast at h' ⊢
    exact h'
  have h2 : ¬ ∃ y : ℤ, (r : ℝ) = y := by
    rintro ⟨y, hy⟩
    rw [hy] at h1
    have h3 : y ^ 3 = 6 := by exact_mod_cast h1
    have h4 : ((y ^ 3 : ℤ) : ZMod 9) = ((6 : ℤ) : ZMod 9) := by rw [h3]
    push_cast at h4
    generalize (y : ZMod 9) = z at h4
    revert z h4
    decide
  exact irrational_nrt_of_notint_nrt 3 6 h1 h2 (by norm_num) ⟨r, rfl⟩
