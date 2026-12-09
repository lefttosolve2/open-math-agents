import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace FermatRowRecipients

/-- A power congruent to minus one forces a root of exact two-power order. -/
theorem two_power_of_negative_power {z a e : ℕ} (prime : z.Prime) (large : 2<z)
    {x : ZMod z} (negative : x^a = -1) (power : 2^e ∣ a) : 2^(e+1) ∣ z-1 := by
  let : Fact z.Prime := ⟨prime⟩
  obtain ⟨m,rfl⟩ := power
  let y := x^m
  have neg : y^(2^e) = -1 := by simpa [y,←pow_mul,Nat.mul_comm m] using negative
  have two : (2 : ZMod z) ≠ 0 := by
    change ((2:ℕ) : ZMod z) ≠ 0
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 z).mp eq
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have no : y^(2^e) ≠ 1 := by
    rw [neg]
    intro h
    apply two
    linear_combination -h
  have yes : y^(2^(e+1)) = 1 := by rw [pow_succ 2 e,pow_mul,neg]; norm_num
  have exactOrder := orderOf_eq_prime_pow no yes
  have nz : y ≠ 0 := by
    intro h
    simp [h] at neg
  rw [←exactOrder]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

/-- The square root of 2 in the prime field supplies a second factor of two
in the order bound as soon as the exponent is a multiple of four. -/
theorem strengthened_two_power {z a e : ℕ} (prime : z.Prime) (large : 2<z)
    (level : 2≤e) (power : 2^e ∣ a) (row : z ∣ 2^a+1) : 2^(e+2) ∣ z-1 := by
  let : Fact z.Prime := ⟨prime⟩
  have eq := (ZMod.natCast_eq_zero_iff (2^a+1) z).mpr row
  push_cast at eq
  have negative : (2 : ZMod z)^a = -1 := by linear_combination eq
  have first := two_power_of_negative_power prime large negative power
  have eight : 8 ∣ z-1 := (pow_dvd_pow 2 (by omega : 3≤e+1)).trans first
  have square := (ZMod.exists_sq_eq_two_iff (p:=z) (by omega)).mpr (Or.inl (by omega))
  obtain ⟨s,hs⟩ := square
  have neg : s^(2*a) = -1 := by rw [pow_mul,pow_two,←hs]; exact negative
  apply two_power_of_negative_power prime large neg (e:=e+1)
  simpa only [pow_succ'] using Nat.mul_dvd_mul_left 2 power

/-- In valuation form the gain is at least one, and at least two when the
exponent is a multiple of four. -/
theorem valuation_gain {z a : ℕ} (prime : z.Prime) (large : 2<z) (row : z ∣ 2^a+1) :
    a.factorization 2 + (if 4 ∣ a then 2 else 1) ≤ (z-1).factorization 2 := by
  have nz : a≠0 := by
    rintro rfl
    have h : z∣2 := by simpa using row
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have power := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr (le_refl (a.factorization 2))
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z-1≠0)).mp
  split_ifs with four
  · exact strengthened_two_power prime large
      ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (show 2^2 ∣ a from four)) power row
  · have eq := (ZMod.natCast_eq_zero_iff (2^a+1) z).mpr row
    push_cast at eq
    exact two_power_of_negative_power prime large (x:=(2:ZMod z)) (by linear_combination eq) power

/-- At the full distinct-donor exponent, every odd prime in the power-of-two row
is one modulo 64. -/
theorem sixty_four_dvd {z a : ℕ} (prime : z.Prime) (large : 2<z)
    (sixteen : 16 ∣ a) (row : z ∣ 2^a+1) : 64 ∣ z-1 :=
  strengthened_two_power (e:=4) prime large (by decide) sixteen row

/-- This example also has residue two modulo three. -/
theorem sixty_four_sharp : Nat.Prime 449 ∧ 449%3=2 ∧ 16∣112 ∧
    449 ∣ 2^112+1 ∧ ¬128∣449-1 := by decide +kernel

end FermatRowRecipients
