import OMAStatements.S_mse_339605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_339605.main := by
  rintro a b c ha hb hc ⟨x, hx⟩
  have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have key' : ((a * x.num ^ 2 + b * x.num * x.den + c * x.den ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [e]
    linear_combination (x.den : ℚ) ^ 2 * hx
  have key : a * x.num ^ 2 + b * x.num * x.den + c * x.den ^ 2 = 0 := by exact_mod_cast key'
  have odd1 : ∀ t : ℤ, Odd t → (t : ZMod 2) = 1 := by
    rintro t ⟨s, rfl⟩
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  have hz := congrArg (Int.cast : ℤ → ZMod 2) key
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_zero] at hz
  rw [odd1 a ha, odd1 b hb, odd1 c hc] at hz
  have both : ((x.num : ℤ) : ZMod 2) = 0 ∧ (((x.den : ℕ) : ℤ) : ZMod 2) = 0 := by
    generalize ((x.num : ℤ) : ZMod 2) = P at hz ⊢
    generalize (((x.den : ℕ) : ℤ) : ZMod 2) = Q at hz ⊢
    revert P Q hz
    decide
  have hnum : ((2 : ℕ) : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp both.1
  have hden : ((2 : ℕ) : ℤ) ∣ ((x.den : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp both.2
  have h2n : 2 ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr hnum
  have h2d : 2 ∣ x.den := by exact_mod_cast hden
  have g := Nat.dvd_gcd h2n h2d
  have g1 : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  rw [g1] at g
  omega
