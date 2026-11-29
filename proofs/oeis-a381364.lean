import OMAStatements.S_oeis_a381364
import Mathlib.Tactic.LinearCombination

/-!
The bilateral sum is never unfolded. Writing `U = (1 + 2x)(1 + 2A)` and `B` for the sum, the
hypothesis `U = 3 + 3 U B` gives `U = 3 + 9 (1 + U B) B`, so every coefficient of `U` past the
constant term is divisible by `9`. Since `[x^(k+1)] U = d(k+1) + 2 d(k)` for `d = 1 + 2A` and
`d(0) = 3`, induction gives `d(k) = 3 mod 9`, and `d(n) = 2 a(n)` for `n ≥ 1` gives `a(n) = 6 mod 9`.
-/

namespace OMA.A381364Proof

open PowerSeries

lemma coeff_two_mul (n : ℕ) (φ : PowerSeries ℤ) :
    coeff n (2 * φ) = 2 * coeff n φ := by
  rw [show (2 : PowerSeries ℤ) = C 2 by simp, coeff_C_mul]

lemma coeff_nine_mul (n : ℕ) (φ : PowerSeries ℤ) :
    coeff n (9 * φ) = 9 * coeff n φ := by
  rw [show (9 : PowerSeries ℤ) = C 9 by simp, coeff_C_mul]

lemma coeff_succ_three (m : ℕ) : coeff (m + 1) (3 : PowerSeries ℤ) = 0 := by
  rw [show (3 : PowerSeries ℤ) = C 3 by simp, coeff_C, if_neg (by omega : m + 1 ≠ 0)]

/-- Clearing the bilateral sum: the cleared product is `3` plus a multiple of `9`. -/
lemma exists_nine (A B : PowerSeries ℤ)
    (h : (1 + 2 * X) * (1 + 2 * A) = 3 + 3 * (1 + 2 * X) * (1 + 2 * A) * B) :
    ∃ E : PowerSeries ℤ, (1 + 2 * X) * (1 + 2 * A) = 3 + 9 * E :=
  ⟨(1 + (1 + 2 * X) * (1 + 2 * A) * B) * B, by linear_combination (1 + 3 * B) * h⟩

/-- The coefficients of `1 + 2 * A` are all `3` modulo `9`. -/
lemma coeff_D_mod (A E : PowerSeries ℤ) (h0 : coeff 0 A = 1)
    (hE : (1 + 2 * X) * (1 + 2 * A) = 3 + 9 * E) (m : ℕ) :
    coeff m (1 + 2 * A) % 9 = 3 := by
  have hD0 : coeff 0 (1 + 2 * A) = 3 := by
    rw [map_add, coeff_two_mul, h0, coeff_one, if_pos rfl]
    norm_num
  have key : ∀ k : ℕ,
      coeff (k + 1) (1 + 2 * A) + 2 * coeff k (1 + 2 * A) = 9 * coeff (k + 1) E := by
    intro k
    have e1 : coeff (k + 1) ((1 + 2 * X) * (1 + 2 * A)) = coeff (k + 1) (3 + 9 * E) := by
      rw [hE]
    rw [map_add, coeff_succ_three, zero_add, coeff_nine_mul] at e1
    rw [show (1 + 2 * X) * (1 + 2 * A) = (1 + 2 * A) + 2 * (X * (1 + 2 * A)) by ring] at e1
    rw [map_add, coeff_two_mul, coeff_succ_X_mul] at e1
    exact e1
  induction m with
  | zero => have := hD0; omega
  | succ k ih => have := key k; omega

end OMA.A381364Proof

open OMA.A381364Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a381364.main := by
  intro A hA n hn
  obtain ⟨h0, h⟩ := hA
  obtain ⟨E, hE⟩ := exists_nine A _ h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := coeff_D_mod A E h0 hE (m + 1)
  rw [map_add, coeff_two_mul, coeff_one, if_neg (by omega : m + 1 ≠ 0), zero_add] at h1
  show coeff (m + 1) A % 9 = 6 % 9
  omega
