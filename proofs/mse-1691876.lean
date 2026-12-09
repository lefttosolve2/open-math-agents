import OMAStatements.S_mse_1691876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1691876.main := by
  intro n
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    by_contra hn
    have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) hn
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)] at h
    have h2 : padicValNat 2 (Nat.factorial n) < n := by simpa using h1
    omega
  · rintro rfl
    simp
