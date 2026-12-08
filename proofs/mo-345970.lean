import OMAStatements.S_mo_345970

open OMA.S_mo_345970
open scoped BigOperators

lemma oma345970_half_zero (k : ℕ) (hk : 2 ≤ k) : bernoulliHalf k = 0 := by
  unfold bernoulliHalf
  rw [if_neg (by omega), if_neg (by omega)]

lemma oma345970_add (k : ℕ) :
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      if i + j = k then bernoulliHalf i * bernoulliHalf j else 0) =
      binomPMF 2 (1 / 2) k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [bernoulliHalf, binomPMF, Nat.choose_succ_succ]
  · have h0 : 0 ≠ k := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : 2 ≠ k := by omega
    norm_num [h0, h1, h2, binomPMF, hk]

lemma oma345970_mul (k : ℕ) :
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      if i * j = k then bernoulliHalf i * bernoulliHalf j else 0) =
      binomPMF 1 (1 / 4) k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  by_cases hk : k ≤ 1
  · interval_cases k <;> norm_num [bernoulliHalf, binomPMF]
  · have h0 : 0 ≠ k := by omega
    have h1 : 1 ≠ k := by omega
    norm_num [h0, h1, binomPMF, hk]

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨oma345970_add, oma345970_mul, ?_, ?_, ?_, ?_⟩
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · norm_num [Finset.sum_range_succ, bernoulliHalf]
    · intro k hk
      rw [Finset.mem_range] at hk
      exact oma345970_half_zero k (by omega)
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · norm_num [bernoulliHalf]
  · funext k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [binomPMF, bernoulliHalf]
    · rw [oma345970_half_zero k (by omega)]
      simp [binomPMF, hk]
