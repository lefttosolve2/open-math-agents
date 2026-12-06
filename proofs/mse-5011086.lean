import OMAStatements.S_mse_5011086
import Mathlib

/-!
# Proof of MSE 5011086: One-odd-update predecessors of 1

For `n > 1`, `3 * n + 1 = 2 ^ k` holds for some `k` iff `k = 2 * j` is even with `j > 1`
and `n = (4 ^ j - 1) / 3`, because `2 ^ (2 * j) ≡ 1 (mod 3)` while `2 ^ (2 * j + 1) ≡ 2 (mod 3)`.
-/

namespace OMA.Mse5011086

private lemma three_dvd_four_pow_sub_one (j : ℕ) : 3 ∣ 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have hm : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    refine ⟨4 * q + 1, ?_⟩
    rw [pow_succ']
    omega

end OMA.Mse5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h4j : 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
      have hj : 1 < j := by
        by_contra hjle
        have hle : j ≤ 1 := Nat.le_of_not_lt hjle
        have h4le : 4 ^ j ≤ 4 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> norm_num
        omega
      refine ⟨j, hj, ?_⟩
      have hmul : 3 * n = 4 ^ j - 1 := by omega
      exact Nat.eq_div_of_mul_eq_right (by norm_num) hmul
    · exfalso
      have hmod : 2 ^ (2 * j + 1) % 3 = 2 := by
        have h4j : 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
        rcases OMA.Mse5011086.three_dvd_four_pow_sub_one j with ⟨q, hq⟩
        have hm : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
        have hpow : 2 ^ (2 * j + 1) = 6 * q + 2 := by
          rw [pow_succ, ← h4j]
          omega
        omega
      omega
  · rintro ⟨j, _, hn_eq⟩
    refine ⟨2 * j, ?_⟩
    have hdvd : 3 ∣ 4 ^ j - 1 := OMA.Mse5011086.three_dvd_four_pow_sub_one j
    have hmul : 3 * n = 4 ^ j - 1 := by
      rw [hn_eq]
      exact Nat.mul_div_cancel' hdvd
    have hm : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    have h4j : 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    omega
