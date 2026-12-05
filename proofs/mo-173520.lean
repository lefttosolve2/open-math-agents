import OMAStatements.S_mo_173520
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hc ha hb
  have hab : a + b ≤ a*b := by nlinarith [Nat.mul_le_mul (show 2 ≤ a by omega) (show 2 ≤ b by omega), Nat.sub_add_cancel (show 1 ≤ a by omega), Nat.sub_add_cancel (show 1 ≤ b by omega), Nat.zero_le ((a-2)*(b-2))]
  constructor
  · rintro ⟨i,j,h⟩
    have he : a*b = (i+1)*a + (j+1)*b := by nlinarith [show a*b-a-b+a+b=a*b by omega]
    have hd : a ∣ b*(j+1) := by
      have hh := Nat.dvd_sub (dvd_mul_right a b) (show a ∣ (i+1)*a from dvd_mul_left _ _)
      rw [he, Nat.add_sub_cancel_left] at hh
      simpa [Nat.mul_comm] using hh
    have hl := Nat.le_of_dvd (Nat.succ_pos j) (hc.dvd_of_dvd_mul_left hd)
    nlinarith [Nat.mul_le_mul_right b hl]
  · intro k hk
    have hki : (a:ℤ)*b < k+a+b := by exact_mod_cast (show a*b < k+a+b by omega)
    have hz := Nat.gcd_eq_gcd_ab a b
    rw [hc.gcd_eq_one] at hz
    push_cast at hz
    let x : ℤ := k * Nat.gcdA a b
    let y : ℤ := k * Nat.gcdB a b
    have he : x*a+y*b=k := by dsimp [x,y]; linear_combination -(k:ℤ)*hz
    let r := x % (b:ℤ)
    let s := y + x / (b:ℤ) * a
    have hr : 0 ≤ r := Int.emod_nonneg _ (by positivity)
    have hrb : r+1 ≤ (b:ℤ) := by have := Int.emod_lt_of_pos x (show 0 < (b:ℤ) by positivity); dsimp [r]; omega
    have he' : r*a+s*b=k := by dsimp [r,s]; linear_combination he + (a:ℤ)*(Int.emod_add_mul_ediv x b)
    have hs : 0 ≤ s := by
      by_contra! hn
      have hs' : s ≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hrb (show 0 ≤ (a:ℤ) by positivity), mul_le_mul_of_nonneg_right hs' (show 0 ≤ (b:ℤ) by positivity)]
    refine ⟨r.toNat,s.toNat,?_⟩
    zify
    simpa [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hs] using he'.symm
