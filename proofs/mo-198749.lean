import OMAStatements.S_mo_198749
import Mathlib

open OMA.S_mo_198749

theorem OMA.solution : type_of% @OMA.S_mo_198749.main := by
  intro G _ _ hc a b ha hb hab7
  have h7 : orderOf (a*b) ∣ 7 := orderOf_dvd_of_pow_eq_one hab7
  have hcard : orderOf (a*b) ∣ Fintype.card G := orderOf_dvd_card
  have horder : orderOf (a*b) = 1 := by
    apply Nat.dvd_one.mp
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd h7 hcard
  have hab : a*b = 1 := orderOf_eq_one_iff.mp horder
  have hai : a = a⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_two] using ha)
  have hba : b = a := (eq_inv_of_mul_eq_one_right hab).trans hai.symm
  have ha3 : a^3 = 1 := by simpa [hba] using hb
  have ha1 : a = 1 := by
    calc
      a = a^2*a := by rw [ha, one_mul]
      _ = a^3 := by simp only [pow_succ, pow_zero, one_mul]
      _ = 1 := ha3
  exact ⟨ha1, hba.trans ha1⟩