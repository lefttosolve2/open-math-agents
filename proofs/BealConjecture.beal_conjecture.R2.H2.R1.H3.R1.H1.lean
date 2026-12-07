import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R2.H2.R1.H3.R1.H1: Frey-Hellegouarch Curve and Local Obstructions for 2 * (2^(3*t))^23 + Y^23 = Z^3

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1.H1` completely from scratch with zero
`sorry`.
-/

namespace OMA.Proof_R2_H2_R1_H3_R1_H1

lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma not_dvd_13824 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 13824 := by
  intro h
  have h1 : l ∣ 2 ^ 9 * 3 ^ 3 := by simpa [show 2 ^ 9 * 3 ^ 3 = 13824 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso
    exact hc (Int.natCast_dvd.mp h1)
  · exact h2

lemma odd_pow_mod8 {x : ℤ} (hx : Odd x) (k : ℕ) : (x ^ (2 * k + 1) - x) % 8 = 0 := by
  obtain ⟨m, rfl⟩ := hx
  have hsq : ((2 * m + 1) ^ 2) % 8 = 1 := by
    have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    have hev : (2 : ℤ) ∣ m * (m + 1) := by
      rcases Int.emod_two_eq_zero_or_one m with hm | hm
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hm) _
      · exact dvd_mul_of_dvd_right ⟨(m + 1) / 2, by omega⟩ _
    obtain ⟨r, hr⟩ := hev
    rw [h1, hr]
    omega
  have hpow : ∀ n : ℕ, ((2 * m + 1) ^ 2) ^ n % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ j ih => rw [pow_succ, Int.mul_emod, ih, hsq]; decide
  have hrew : (2 * m + 1) ^ (2 * k + 1) = ((2 * m + 1) ^ 2) ^ k * (2 * m + 1) := by
    rw [pow_succ, pow_mul]
  rw [hrew, Int.sub_emod, Int.mul_emod, hpow k, one_mul, Int.emod_emod]
  omega

lemma pow_two_mod9 (t : ℕ) : (2 : ZMod 9) * ((2 : ZMod 9) ^ (3 * t)) ^ 23 = 2 ∨
    (2 : ZMod 9) * ((2 : ZMod 9) ^ (3 * t)) ^ 23 = 7 := by
  have h8 : (2 : ZMod 9) ^ 3 = -1 := by decide
  rw [pow_mul, h8, ← pow_mul, mul_comm t 23, pow_mul, (show Odd 23 by decide).neg_pow, one_pow]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, mul_one]
  · right
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    decide

lemma pow_two_mod7 (t : ℕ) : (2 : ZMod 7) * ((2 : ZMod 7) ^ (3 * t)) ^ 23 = 2 := by
  have h8 : (2 : ZMod 7) ^ 3 = 1 := by decide
  rw [pow_mul, h8, one_pow, one_pow, mul_one]

end OMA.Proof_R2_H2_R1_H3_R1_H1

open OMA.Proof_R2_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1.H1 := by
  intro Y Z t ht hY hZ heq
  have hY0 : Y ≠ 0 := by obtain ⟨k, rfl⟩ := hY; omega
  have hZ0 : Z ≠ 0 := by obtain ⟨k, rfl⟩ := hZ; omega
  have hpow_eq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 = (2 : ℤ) ^ (69 * t + 1) := by
    rw [← pow_mul, pow_succ']
    congr 1
    ring
  have hcop : IsCoprime Y Z := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, _⟩; exact hY0 h1
    · intro q hq hqY hqZ
      have hq_sub : q ∣ Z ^ 3 - Y ^ 23 :=
        dvd_sub (dvd_pow hqZ (by norm_num)) (dvd_pow hqY (by norm_num))
      have hq_2 : q ∣ (2 : ℤ) ^ (69 * t + 1) := by
        have hid : (2 : ℤ) ^ (69 * t + 1) = Z ^ 3 - Y ^ 23 := by linear_combination -hpow_eq + heq
        rw [hid]; exact hq_sub
      have hq2 : q ∣ (2 : ℤ) := hq.dvd_of_dvd_pow hq_2
      have hassoc := (hq.dvd_prime_iff_associated Int.prime_two).mp hq2
      have h2Y : (2 : ℤ) ∣ Y := hassoc.dvd_iff_dvd_left.mp hqY
      obtain ⟨k, rfl⟩ := hY
      obtain ⟨m, hm⟩ := h2Y
      omega
  have h3Y : ¬ (3 : ℤ) ∣ Y := by
    intro h3
    have h9Y : (9 : ℤ) ∣ Y ^ 23 := by
      have : (3 : ℤ) ^ 2 ∣ Y ^ 23 := (pow_dvd_pow_of_dvd h3 2).trans (pow_dvd_pow Y (by norm_num))
      simpa using this
    have hmod : (2 : ZMod 9) * ((2 : ZMod 9) ^ (3 * t)) ^ 23 + (Y : ZMod 9) ^ 23 = (Z : ZMod 9) ^ 3 := by
      have := congrArg (Int.cast : ℤ → ZMod 9) heq
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow] using this
    have hY0_9 : (Y : ZMod 9) ^ 23 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y ^ 23) 9).mpr h9Y
      simpa [Int.cast_pow] using this
    rw [hY0_9, add_zero] at hmod
    have hcube : ∀ z : ZMod 9, z ^ 3 ≠ 2 ∧ z ^ 3 ≠ 7 := by decide
    rcases pow_two_mod9 t with h2 | h7
    · rw [h2] at hmod; exact (hcube (Z : ZMod 9)).1 hmod.symm
    · rw [h7] at hmod; exact (hcube (Z : ZMod 9)).2 hmod.symm
  have h7Y : ¬ (7 : ℤ) ∣ Y := by
    intro h7
    have hmod : (2 : ZMod 7) * ((2 : ZMod 7) ^ (3 * t)) ^ 23 + (Y : ZMod 7) ^ 23 = (Z : ZMod 7) ^ 3 := by
      have := congrArg (Int.cast : ℤ → ZMod 7) heq
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow] using this
    have hY0_7 : (Y : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 7).mpr h7
    rw [hY0_7, zero_pow (by norm_num), add_zero, pow_two_mod7 t] at hmod
    have hcube : ∀ z : ZMod 7, z ^ 3 ≠ 2 := by decide
    exact hcube (Z : ZMod 7) hmod.symm
  have h2_70 : (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 := by
    have hid : Z ^ 3 - Y ^ 23 = (2 : ℤ) ^ (69 * t + 1) := by linear_combination -heq + hpow_eq
    rw [hid]
    exact pow_dvd_pow (2 : ℤ) (by omega)
  have h8 : (8 : ℤ) ∣ Z - Y := by
    have h8sub : (8 : ℤ) ∣ Z ^ 3 - Y ^ 23 :=
      (show (8 : ℤ) ∣ (2 : ℤ) ^ 70 by exact (show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num) ▸ pow_dvd_pow (2 : ℤ) (by norm_num)).trans h2_70
    have h1 := Int.dvd_of_emod_eq_zero (odd_pow_mod8 hZ 1)
    have h2 := Int.dvd_of_emod_eq_zero (odd_pow_mod8 hY 11)
    have hid : Z - Y = (Z ^ 3 - Y ^ 23) - (Z ^ 3 - Z) + (Y ^ 23 - Y) := by ring
    rw [hid]
    exact dvd_add (dvd_sub h8sub h1) h2
  refine ⟨hcop, h3Y, h7Y, h2_70, h8, ?_⟩
  let u : ℤ := 2 * ((2 : ℤ) ^ (3 * t)) ^ 23
  let E : WeierstrassCurve ℤ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * Z ^ 2, a₆ := 2 * (u - Y ^ 23) }
  have hc4 : E.c₄ = 144 * Z ^ 2 := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : E.Δ = 13824 * ((2 : ℤ) ^ (3 * t) * Y) ^ 23 := by
    simp only [E, u, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hmul : ((2 : ℤ) ^ (3 * t) * Y) ^ 23 = ((2 : ℤ) ^ (3 * t)) ^ 23 * Y ^ 23 := mul_pow _ _ _
    rw [hmul]
    linear_combination 1728 * (Z ^ 3 + 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23) * heq.symm
  have hΔ0 : E.Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 23 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hY0))
  refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
  · intro l hl h5 hlΔ hlc4
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rw [hΔ] at hlΔ
    rw [hc4] at hlc4
    have hZ2 : (l : ℤ) ∣ Z ^ 2 :=
      int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_144 hl h5) hlc4
    have hlZ' : (l : ℤ) ∣ Z := hlZ.dvd_of_dvd_pow hZ2
    have h2Y23 : (l : ℤ) ∣ ((2 : ℤ) ^ (3 * t) * Y) ^ 23 :=
      int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_13824 hl h5) hlΔ
    have h2Y : (l : ℤ) ∣ (2 : ℤ) ^ (3 * t) * Y := hlZ.dvd_of_dvd_pow h2Y23
    have hlY : (l : ℤ) ∣ Y := by
      rcases hlZ.dvd_or_dvd h2Y with h2p | hY'
      · exfalso
        have h2l : l ∣ 2 := Int.natCast_dvd_natCast.mp (hlZ.dvd_of_dvd_pow h2p)
        have := Nat.le_of_dvd (by norm_num) h2l
        omega
      · exact hY'
    exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlY hlZ')
  · intro l hl h5
    have hnat : E.Δ.natAbs = 13824 * (2 ^ (3 * t) * Y.natAbs) ^ 23 := by
      rw [hΔ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow]
      norm_num
    have hne : (2 ^ (3 * t) * Y.natAbs) ^ 23 ≠ 0 :=
      pow_ne_zero 23 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Int.natAbs_ne_zero.mpr hY0))
    rw [hnat, Nat.factorization_mul (by norm_num) hne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_13824 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right 23 _
