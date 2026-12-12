import OMAStatements.S_mo_345970
import Mathlib

/-!
# Proof of MO 345970: Binomial(2, 1/2) sum and Binomial(1, 1/4) product of Bernoulli(1/2)

Every clause reduces to finite evaluation on `k ∈ {0, 1, 2}` and `k ≥ 3`, plus `tsum_eq_sum`
for `bernoulliHalf` supported on `{0, 1}`.
-/

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | k
    · simp [OMA.S_mo_345970.bernoulliHalf, OMA.S_mo_345970.binomPMF, Finset.sum_range_succ]; norm_num
    · simp [OMA.S_mo_345970.bernoulliHalf, OMA.S_mo_345970.binomPMF, Finset.sum_range_succ]; norm_num
    · simp [OMA.S_mo_345970.bernoulliHalf, OMA.S_mo_345970.binomPMF, Finset.sum_range_succ]; norm_num
    · have hk3 : ¬ (k + 3 ≤ 2) := by omega
      simp [OMA.S_mo_345970.binomPMF, hk3, Finset.sum_range_succ]
  · intro k
    rcases k with _ | _ | k
    · simp [OMA.S_mo_345970.bernoulliHalf, OMA.S_mo_345970.binomPMF, Finset.sum_range_succ]; norm_num
    · simp [OMA.S_mo_345970.bernoulliHalf, OMA.S_mo_345970.binomPMF, Finset.sum_range_succ]; norm_num
    · have hk2 : ¬ (k + 2 ≤ 1) := by omega
      simp [OMA.S_mo_345970.binomPMF, hk2, Finset.sum_range_succ]
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [OMA.S_mo_345970.bernoulliHalf, Finset.sum_range_succ]; norm_num
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      have hb0 : b ≠ 0 := by omega
      have hb1 : b ≠ 1 := by omega
      simp [OMA.S_mo_345970.bernoulliHalf, hb0, hb1]
  · intro k
    dsimp [OMA.S_mo_345970.bernoulliHalf]
    split_ifs <;> norm_num
  · constructor <;> simp [OMA.S_mo_345970.bernoulliHalf]
  · ext k
    rcases k with _ | _ | k
    · simp [OMA.S_mo_345970.binomPMF, OMA.S_mo_345970.bernoulliHalf]; norm_num
    · simp [OMA.S_mo_345970.binomPMF, OMA.S_mo_345970.bernoulliHalf]
    · have hk2 : ¬ (k + 2 ≤ 1) := by omega
      simp [OMA.S_mo_345970.binomPMF, OMA.S_mo_345970.bernoulliHalf, hk2]
