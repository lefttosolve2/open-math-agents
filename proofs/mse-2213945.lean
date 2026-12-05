import OMAStatements.S_mse_2213945
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2213945.main := by
  intro a b
  have h1 := Nat.totient_gcd_mul_totient_mul a b
  have h2 := Nat.totient_gcd_mul_totient_mul (Nat.gcd a b) (Nat.lcm a b)
  have hg : Nat.gcd (Nat.gcd a b) (Nat.lcm a b) = Nat.gcd a b :=
    Nat.gcd_eq_left ((Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b))
  rw [hg, Nat.gcd_mul_lcm] at h2
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | hpos
  · rw [Nat.gcd_eq_zero_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp
  · exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)
