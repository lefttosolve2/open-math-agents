import OMAStatements.S_oeis_a298206
import Mathlib

/-!
Phi_6 = X^2 - X + 1 comes from expanding Phi_3 by 2, then Phi_18 = expand 3 Phi_6 and
Phi_(18*2^(n+1)) = expand 2 Phi_(18*2^n). A prime divisor q of the value is neither 2 nor 3
(direct computation in ZMod 2 and ZMod 3), so b is a root of Phi_N mod q with N invertible,
hence a primitive N-th root of unity: its order is N, and N divides q - 1.
The small case: 530713 is prime and 4033 = 37 * 109 is not.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a298206.main := by
  have key2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have key3 : ∀ y : ZMod 3, y ^ 2 = 0 ∨ y ^ 2 = 1 := by decide
  have h6 : cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
    have h' : expand ℤ 2 (X ^ 2 + X + 1) = cyclotomic 6 ℤ * (X ^ 2 + X + 1) := by
      have h := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (by norm_num : ¬ 2 ∣ 3) ℤ
      rw [cyclotomic_three] at h
      exact h
    have hne : (X ^ 2 + X + 1 : ℤ[X]) ≠ 0 := by
      rw [← cyclotomic_three ℤ]
      exact cyclotomic_ne_zero 3 ℤ
    apply mul_right_cancel₀ hne
    rw [← h', _root_.map_add, _root_.map_add, _root_.map_pow, expand_X, _root_.map_one]
    ring
  have h18 : cyclotomic 18 ℤ = X ^ 6 - X ^ 3 + 1 := by
    have h := cyclotomic_expand_eq_cyclotomic Nat.prime_three (by norm_num : 3 ∣ 6) ℤ
    rw [h6] at h
    have h' : cyclotomic 18 ℤ = expand ℤ 3 (X ^ 2 - X + 1) := h.symm
    rw [h', _root_.map_add, _root_.map_sub, _root_.map_pow, expand_X, _root_.map_one]
    ring
  have part1 : ∀ n : ℕ, cyclotomic (18 * 2 ^ n) ℤ = X ^ (6 * 2 ^ n) - X ^ (3 * 2 ^ n) + 1 := by
    intro n
    induction n with
    | zero => simpa using h18
    | succ k ih =>
      have h := cyclotomic_expand_eq_cyclotomic Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 18) (2 ^ k)) ℤ
      rw [ih] at h
      have e1 : 18 * 2 ^ (k + 1) = 18 * 2 ^ k * 2 := by ring
      have e2 : 2 * (6 * 2 ^ k) = 6 * 2 ^ (k + 1) := by ring
      have e3 : 2 * (3 * 2 ^ k) = 3 * 2 ^ (k + 1) := by ring
      rw [e1, ← h, _root_.map_add, _root_.map_sub, _root_.map_pow, _root_.map_pow, expand_X,
        _root_.map_one, ← pow_mul, ← pow_mul, e2, e3]
  refine ⟨part1, ?_, ?_⟩
  · intro n b q hn hb hq hdvd
    have hF : Fact q.Prime := ⟨hq⟩
    have ha : (b : ZMod q) ^ (6 * 2 ^ n) - (b : ZMod q) ^ (3 * 2 ^ n) + 1 = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      unfold OMA.S_oeis_a298206.value at h0
      rwa [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : 3 * 2 ^ n ≤ 6 * 2 ^ n)),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at h0
    have hq2 : q ≠ 2 := by
      rintro rfl
      rcases key2 (b : ZMod 2) with h | h <;> rw [h] at ha
      · rw [zero_pow (by positivity), zero_pow (by positivity), sub_self, zero_add] at ha
        exact one_ne_zero ha
      · rw [one_pow, one_pow, sub_self, zero_add] at ha
        exact one_ne_zero ha
    have hq3 : q ≠ 3 := by
      rintro rfl
      obtain ⟨j, hj, hj'⟩ : ∃ j, 0 < j ∧ 2 ^ n = 2 * j :=
        ⟨2 ^ (n - 1), by positivity, by rw [← pow_succ']; congr 1; omega⟩
      have e1 : 6 * 2 ^ n = 2 * (6 * j) := by rw [hj']; ring
      have e2 : 3 * 2 ^ n = 2 * (3 * j) := by rw [hj']; ring
      rw [e1, e2, pow_mul _ 2 (6 * j), pow_mul _ 2 (3 * j)] at ha
      rcases key3 (b : ZMod 3) with h | h <;> rw [h] at ha
      · rw [zero_pow (by omega), zero_pow (by omega), sub_self, zero_add] at ha
        exact one_ne_zero ha
      · rw [one_pow, one_pow, sub_self, zero_add] at ha
        exact one_ne_zero ha
    have hqN : ¬ q ∣ 18 * 2 ^ n := by
      intro h
      rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
      · rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num] at h1
        rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
        · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h2))
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1))
    have hNZ : NeZero (((18 * 2 ^ n : ℕ)) : ZMod q) :=
      ⟨fun h => hqN ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
    have hroot : IsRoot (cyclotomic (18 * 2 ^ n) (ZMod q)) (b : ZMod q) := by
      rw [← map_cyclotomic_int, part1 n, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, IsRoot.def, eval_add, eval_sub,
        eval_pow, eval_pow, eval_X, eval_one]
      exact ha
    have hprim := (isRoot_cyclotomic_iff).mp hroot
    have hord : orderOf (b : ZMod q) = 18 * 2 ^ n := hprim.eq_orderOf.symm
    refine ⟨hord, ?_⟩
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero (by positivity))
  · refine ⟨by norm_num, ?_, ?_⟩
    · show Nat.Prime (3 ^ (6 * 2 ^ 1) - 3 ^ (3 * 2 ^ 1) + 1)
      norm_num
    · intro c hc hp
      by_contra hlt
      have hc2 : c = 2 := by omega
      subst hc2
      revert hp
      show ¬ Nat.Prime (2 ^ (6 * 2 ^ 1) - 2 ^ (3 * 2 ^ 1) + 1)
      norm_num
