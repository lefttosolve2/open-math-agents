import OMAReductions.R_arxiv_2607_23662_R1

/-!
# The two possible decimal layers at a doubling

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2607.23662, equation (7)
-/

open scoped Classical

theorem OMA.solution : OMA.R_arxiv_2607_23662_R1.H1 := by
  intro i
  let d := Nat.log 10 (2 ^ i / (i + 1))
  let Y := 2 ^ (i + 1)
  have hp : 0 < i + 1 := by omega
  have hp' : 0 < i + 2 := by omega
  have hq : 0 < 2 ^ i / (i + 1) := by
    apply Nat.div_pos (show i + 1 ≤ 2 ^ i from Nat.lt_two_pow_self) hp
  have lo : (i + 1) * 10 ^ d ≤ 2 ^ i := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 10 hq.ne')
  have hi : 2 ^ i < (i + 1) * 10 ^ (d + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 10) _)
  have lower : (i + 2) * 10 ^ d ≤ Y := by
    unfold Y
    rw [pow_succ]
    nlinarith only [lo, Nat.zero_le (i * 10 ^ d)]
  have upper : Y < (i + 1) * 10 ^ (d + 2) := by
    unfold Y
    rw [pow_succ, show (10 : ℕ) ^ (d + 2) = 10 ^ (d + 1) * 10 from pow_succ _ _]
    nlinarith only [hi, Nat.zero_le ((i + 1) * 10 ^ (d + 1))]
  have upper' : Y < (i + 2) * 10 ^ (d + 2) :=
    upper.trans_le (Nat.mul_le_mul_right _ (by omega))
  have test : (∃ k : ℕ, (i + 1) * 10 ^ k ≤ Y ∧ Y < (i + 2) * 10 ^ k) ↔
      (i + 1) * 10 ^ (d + 1) ≤ Y ∧ Y < (i + 2) * 10 ^ (d + 1) := by
    constructor
    · rintro ⟨k, h₁, h₂⟩
      have hk₁ : d < k := by
        by_contra! h
        exact (not_lt_of_ge ((Nat.mul_le_mul_left (i + 2)
          (Nat.pow_le_pow_right (by decide : 0 < 10) h)).trans lower)) h₂
      have hk₂ : k < d + 2 := by
        by_contra! h
        exact (not_lt_of_ge ((Nat.mul_le_mul_left (i + 1)
          (Nat.pow_le_pow_right (by decide : 0 < 10) h)).trans h₁)) upper
      have : k = d + 1 := by omega
      subst k
      exact ⟨h₁, h₂⟩
    · exact fun h => ⟨d + 1, h⟩
  change Nat.log 10 (Y / (i + 2)) +
    (if ∃ k : ℕ, (i + 1) * 10 ^ k ≤ Y ∧ Y < (i + 2) * 10 ^ k then 1 else 0) =
      d + (if (i + 1) * 10 ^ (d + 1) ≤ Y then 1 else 0)
  by_cases big : (i + 2) * 10 ^ (d + 1) ≤ Y
  · have hl : Nat.log 10 (Y / (i + 2)) = d + 1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rw [Nat.le_div_iff_mul_le hp', mul_comm]
        exact big
      · rw [Nat.div_lt_iff_lt_mul hp', mul_comm]
        exact upper'
    have carry : (i + 1) * 10 ^ (d + 1) ≤ Y :=
      (Nat.mul_le_mul_right _ (by omega : i + 1 ≤ i + 2)).trans big
    have miss := mt test.mp (fun h => (not_lt_of_ge big) h.2)
    rw [hl, if_neg miss, if_pos carry, add_zero]
  · have small := lt_of_not_ge big
    have hl : Nat.log 10 (Y / (i + 2)) = d := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rw [Nat.le_div_iff_mul_le hp', mul_comm]
        exact lower
      · rw [Nat.div_lt_iff_lt_mul hp', mul_comm]
        exact small
    by_cases carry : (i + 1) * 10 ^ (d + 1) ≤ Y
    · rw [hl, if_pos (test.mpr ⟨carry, small⟩), if_pos carry]
    · have miss := mt test.mp (fun h => carry h.1)
      rw [hl, if_neg miss, if_neg carry]
