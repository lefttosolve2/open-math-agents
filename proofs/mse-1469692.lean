import OMAStatements.S_mse_1469692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1469692.main := by
  intro a b r s ha _ h
  have hd : (Int.gcd a b : ℤ) ≠ 0 := by
    have : Int.gcd a b ≠ 0 := by
      rw [Ne, Int.gcd_eq_zero_iff]
      omega
    exact_mod_cast this
  obtain ⟨a', ha'⟩ : (Int.gcd a b : ℤ) ∣ a := by apply Int.gcd_dvd_left
  obtain ⟨b', hb'⟩ : (Int.gcd a b : ℤ) ∣ b := by apply Int.gcd_dvd_right
  generalize (Int.gcd a b : ℤ) = d at hd ha' hb' h
  subst ha' hb'
  refine ⟨a', b', ?_⟩
  apply mul_left_cancel₀ hd
  linear_combination h
