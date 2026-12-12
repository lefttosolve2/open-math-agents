import OMAReductions.R_OeisA179524_conjecture4_R1
import Mathlib

-- Proof of OeisA179524.conjecture4.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA179524.conjecture4.R1.H1`

1. Splits `Finset.range (n + 1)` into `k = 0` (value `1`) and `k ≥ 1` (each term divisible by
   `-4`, hence `4`), proving `a n ≡ 1 [ZMOD 4]` for all `n`.
2. Truncates `Finset.range (n + 1)` to `Finset.range (n / 2 + 1)` since `(n - k).choose k = 0`
   whenever `n / 2 < k`.
3. Discharges $1 \le n \le 5$ directly by `interval_cases` + `decide`.
-/

namespace OMA.P_OeisA179524_conjecture4_R1_H1

open OeisA179524

private lemma a_mod_four (n : ℕ) : a n ≡ 1 [ZMOD 4] := by
  unfold a
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.sub_zero]
  have hdvd : (4 : ℤ) ∣ ∑ k ∈ Finset.range n,
      (-4 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 2 * ((n - (k + 1)).choose (k + 1) : ℤ) ^ 2 := by
    refine Finset.dvd_sum fun k _ => ?_
    have h4 : (4 : ℤ) ∣ (-4 : ℤ) ^ (k + 1) := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left ⟨-1, by norm_num⟩ _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  exact (Int.modEq_iff_dvd).mpr ⟨-q, by ring⟩

private lemma a_half_range (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n / 2 + 1),
      (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 := by
  unfold a
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
  rw [Finset.mem_range] at hk hnot
  have hlt : n - k < k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

theorem proof : OMA.R_OeisA179524_conjecture4_R1.H1 := by
  refine ⟨a_mod_four, a_half_range, fun n hn hle => ?_⟩
  interval_cases n <;> decide

end OMA.P_OeisA179524_conjecture4_R1_H1

theorem OMA.solution : OMA.R_OeisA179524_conjecture4_R1.H1 :=
  OMA.P_OeisA179524_conjecture4_R1_H1.proof
