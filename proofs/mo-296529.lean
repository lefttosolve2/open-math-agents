import OMAStatements.S_mo_296529
import Mathlib

namespace OMA.X_mo_296529

open OMA.S_mo_296529 PowerSeries

abbrev PS := PowerSeries (ZMod 2)

noncomputable def digitSeries : PS := by
  classical
  exact PowerSeries.mk fun n => if n ∈ B then 1 else 0

lemma mem_B (n : ℕ) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  by_cases h : n = 0
  · simp [h, B, Nat.digits_zero]
  change (∀ d ∈ Nat.digits 4 n, d ≤ 1) ↔
    n % 4 ≤ 1 ∧ (∀ d ∈ Nat.digits 4 (n / 4), d ≤ 1)
  rw [Nat.digits_eq_cons_digits_div (by decide) h]
  simp only [List.mem_cons, forall_eq_or_imp]

lemma mem_S_two_mul (n : ℕ) : 2 * n ∈ S ↔ n ∈ S := by
  change (2 * n = 0 ∨ ∃ a b : ℕ, b ∈ B ∧ 2 * n = 2 ^ a * (1 + 4 * b)) ↔
    (n = 0 ∨ ∃ a b : ℕ, b ∈ B ∧ n = 2 ^ a * (1 + 4 * b))
  constructor
  · rintro (h | ⟨a, b, hb, he⟩)
    · exact Or.inl (by omega)
    · cases a with
      | zero =>
        simp at he
        omega
      | succ a =>
        rw [pow_succ', mul_assoc] at he
        exact Or.inr ⟨a, b, hb, Nat.eq_of_mul_eq_mul_left (by decide) he⟩
  · rintro (rfl | ⟨a, b, hb, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨a + 1, b, hb, by rw [pow_succ', mul_assoc]⟩

lemma mem_S_of_odd (n : ℕ) (hn : ¬ 2 ∣ n) : n ∈ S ↔ n % 4 = 1 ∧ n / 4 ∈ B := by
  change (n = 0 ∨ ∃ a b : ℕ, b ∈ B ∧ n = 2 ^ a * (1 + 4 * b)) ↔ _
  constructor
  · rintro (rfl | ⟨a, b, hb, he⟩)
    · exact (hn (dvd_zero 2)).elim
    · cases a with
      | zero =>
        simp at he
        exact ⟨by omega, (show n / 4 = b by omega).symm ▸ hb⟩
      | succ a =>
        rw [pow_succ', mul_assoc] at he
        exact (hn ⟨_, he⟩).elim
  · rintro ⟨hm, hb⟩
    exact Or.inr ⟨0, n / 4, hb, by simp; omega⟩

lemma expand_two (f : PS) : f.expand 2 (by decide) = f ^ 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h

lemma expand_four (f : PS) : f.expand 4 (by decide) = f ^ 4 := by
  change f.expand (2 * 2) (by decide) = f ^ 4
  rw [PowerSeries.expand_mul 2 (by decide) 2 (by decide), expand_two, expand_two, ← pow_mul]

lemma digit_functional : digitSeries = (1 + X) * digitSeries ^ 4 := by
  classical
  rw [← expand_four, add_mul, one_mul]
  ext n
  cases n with
  | zero => simp [coeff_expand, digitSeries]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_expand, digitSeries, coeff_mk]
    by_cases ha : 4 ∣ n + 1
    · have hn : ¬ 4 ∣ n := by omega
      simp only [if_pos ha, if_neg hn, add_zero]
      rw [mem_B (n + 1)]
      have hh : (n + 1) % 4 ≤ 1 := by omega
      simp [hh]
    · by_cases hb : 4 ∣ n
      · simp only [if_neg ha, if_pos hb, zero_add]
        rw [mem_B (n + 1)]
        have hh : (n + 1) % 4 ≤ 1 := by omega
        have he : (n + 1) / 4 = n / 4 := by omega
        simp [hh, he]
      · simp only [if_neg ha, if_neg hb, add_zero]
        rw [mem_B (n + 1)]
        have hh : ¬ (n + 1) % 4 ≤ 1 := by omega
        simp [hh]

lemma jump_odd : J + J ^ 2 = X * digitSeries ^ 4 := by
  classical
  rw [← expand_two, ← expand_four]
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_expand, coeff_zero_X_mul, dvd_zero, if_true, Nat.zero_div]
    simp [J, S, show (1 : ZMod 2) + 1 = 0 by decide]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_expand, digitSeries, J, coeff_mk]
    by_cases he : 2 ∣ n + 1
    · have hn : ¬ 4 ∣ n := by omega
      obtain ⟨k, hk⟩ := he
      simp only [if_pos (show 2 ∣ n + 1 from ⟨k, hk⟩), if_neg hn]
      rw [hk, mem_S_two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      by_cases h : k ∈ S <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp only [if_neg he, add_zero]
      rw [mem_S_of_odd (n + 1) he]
      by_cases h : 4 ∣ n
      · have hm : (n + 1) % 4 = 1 := by omega
        have hd : (n + 1) / 4 = n / 4 := by omega
        simp [h, hm, hd]
      · have hm : (n + 1) % 4 ≠ 1 := by omega
        simp [h, hm]

lemma digit_relation : digitSeries ^ 3 * (1 + X) = 1 := by
  have hn : digitSeries ≠ 0 := by
    intro h
    have h₀ := congrArg (coeff 0) h
    simp [digitSeries, B, Nat.digits_zero] at h₀
  apply mul_left_cancel₀ hn
  calc
    digitSeries * (digitSeries ^ 3 * (1 + X)) = (1 + X) * digitSeries ^ 4 := by ring
    _ = digitSeries * 1 := by rw [← digit_functional, mul_one]

end OMA.X_mo_296529

open OMA.X_mo_296529 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  have hx : (1 + X : PS) ^ 4 = 1 + X ^ 4 := by
    rw [← expand_four, map_add, map_one, expand_X]
  rw [jump_odd, ← hx]
  calc
    (X * digitSeries ^ 4) ^ 3 * (1 + X) ^ 4 = X ^ 3 * (digitSeries ^ 3 * (1 + X)) ^ 4 := by ring
    _ = X ^ 3 := by rw [digit_relation, one_pow, mul_one]
