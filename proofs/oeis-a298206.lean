import OMAStatements.S_oeis_a298206
import Mathlib

open Polynomial in
theorem OMA.cyc_a298206 (n : ℕ) : Polynomial.cyclotomic (18 * 2 ^ n) ℤ =
      Polynomial.X ^ (6 * 2 ^ n) - Polynomial.X ^ (3 * 2 ^ n) + 1 := by
  induction n with
  | zero =>
    have h : (18 * 2 ^ 0 : ℕ) = 6 * 3 := by norm_num
    rw [h, ← cyclotomic_expand_eq_cyclotomic Nat.prime_three (by norm_num), cyclotomic_six]
    simp [expand_X]
    ring
  | succ k ih =>
    have h : (18 * 2 ^ (k + 1) : ℕ) = 18 * 2 ^ k * 2 := by ring
    rw [h, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_mul_of_dvd_left (by norm_num) _), ih]
    simp only [map_sub, map_add, map_pow, expand_X, map_one]
    rw [← pow_mul, ← pow_mul]
    ring_nf

theorem OMA.castval_a298206 (n b q : ℕ) :
    ((OMA.S_oeis_a298206.value n b : ℕ) : ZMod q) =
      (b : ZMod q) ^ (6 * 2 ^ n) - (b : ZMod q) ^ (3 * 2 ^ n) + 1 := by
  unfold OMA.S_oeis_a298206.value
  have hle : b ^ (3 * 2 ^ n) ≤ b ^ (6 * 2 ^ n) := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · exact Nat.pow_le_pow_right hb (by omega)
  push_cast [hle]
  ring

theorem OMA.z2_a298206 : ∀ s : ZMod 2, s ^ 4 - s ^ 2 + 1 ≠ 0 := by decide

theorem OMA.z3_a298206 : ∀ s : ZMod 3, s ^ 4 - s ^ 2 + 1 ≠ 0 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a298206.main := by
  refine ⟨OMA.cyc_a298206, ?_, ?_⟩
  · intro n b q hn hb hq hdvd
    have : Fact q.Prime := ⟨hq⟩
    have h0 : ((OMA.S_oeis_a298206.value n b : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [OMA.castval_a298206] at h0
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : (b : ZMod q) ^ (6 * 2 ^ (k + 1)) = ((b : ZMod q) ^ (3 * 2 ^ k)) ^ 4 := by
      rw [← pow_mul]; ring_nf
    have e2 : (b : ZMod q) ^ (3 * 2 ^ (k + 1)) = ((b : ZMod q) ^ (3 * 2 ^ k)) ^ 2 := by
      rw [← pow_mul]; ring_nf
    have h0' : ((b : ZMod q) ^ (3 * 2 ^ k)) ^ 4 - ((b : ZMod q) ^ (3 * 2 ^ k)) ^ 2 + 1 = 0 := by
      rw [← e1, ← e2]; exact h0
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact OMA.z2_a298206 _ h0'
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact OMA.z3_a298206 _ h0'
    have hcop : ¬ q ∣ 18 * 2 ^ (k + 1) := by
      intro hd
      rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
      · have : q ∣ 2 * 3 ^ 2 := by norm_num; exact h
        rcases (Nat.Prime.dvd_mul hq).1 this with h' | h'
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h')
        · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h'))
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    have : NeZero ((18 * 2 ^ (k + 1) : ℕ) : ZMod q) :=
      ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hcop⟩
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic (18 * 2 ^ (k + 1)) (ZMod q)) (b : ZMod q) := by
      rw [← Polynomial.map_cyclotomic_int, OMA.cyc_a298206]
      simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
      exact h0
    have hprim := (Polynomial.isRoot_cyclotomic_iff).1 hroot
    have hne : (b : ZMod q) ≠ 0 := hprim.ne_zero (by positivity)
    refine ⟨hprim.eq_orderOf.symm, ?_⟩
    rw [hprim.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hne
  · refine ⟨by norm_num, ?_, ?_⟩
    · unfold OMA.S_oeis_a298206.value; norm_num
    · intro c hc hp
      by_contra hlt
      have : c = 2 := by omega
      subst this
      unfold OMA.S_oeis_a298206.value at hp
      norm_num at hp
