import OMAReductions.R_Erdos839_erdos_839_parts_i_R1
import Mathlib

-- Step Erdos839.erdos_839.parts.i.R1.H1: the partial-sum form of the statement implies
-- Erdos problem 839 part (i).

/-!
Take S n = a 0 + ... + a (n - 1). Then S (n + 1) - S n = a n and S (k + 1) - S j is the block sum
a j + ... + a k, so the hypotheses on S are the hypotheses on a. The conclusion M n < a n for some
n >= N + 1, for every M and N, makes a n / n at least M frequently, so the limsup is infinite.
-/

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1.H1 := by
  intro h a ha1 hmono hfree
  have hd : ∀ n, (∑ l ∈ Finset.range (n + 1), a l) - ∑ l ∈ Finset.range n, a l = a n := by
    intro n
    rw [Finset.sum_range_succ]
    omega
  have hI : ∀ j k : ℕ, j ≤ k →
      (∑ l ∈ Finset.range (k + 1), a l) - ∑ l ∈ Finset.range j, a l = ∑ l ∈ Finset.Icc j k, a l := by
    intro j k hjk
    have e : Finset.Icc j k = Finset.Ico j (k + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [e, ← Finset.sum_range_add_sum_Ico a (show j ≤ k + 1 by omega)]
    omega
  have key := h (fun n => ∑ l ∈ Finset.range n, a l) (by simp)
    (by simpa using ha1 0)
    (by
      intro n
      show (∑ l ∈ Finset.range (n + 1), a l) - ∑ l ∈ Finset.range n, a l
        < (∑ l ∈ Finset.range (n + 1 + 1), a l) - ∑ l ∈ Finset.range (n + 1), a l
      rw [hd, hd]
      exact hmono (Nat.lt_succ_self n))
    (by
      intro i j k hjk hki
      show (∑ l ∈ Finset.range (i + 1), a l) - ∑ l ∈ Finset.range i, a l
        ≠ (∑ l ∈ Finset.range (k + 1), a l) - ∑ l ∈ Finset.range j, a l
      rw [hd, hI j k hjk]
      exact hfree i j k hjk hki)
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨M, hM⟩ := exists_nat_ge r
  refine le_trans (b := ((M : ℕ) : ℝ≥0∞)) (by exact_mod_cast hM) ?_
  refine le_limsup_of_frequently_le ?_
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hlt⟩ := key M (N + 1)
  refine ⟨n, by omega, ?_⟩
  have hlt' : M * n < a n := by
    have := hd n
    omega
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
  exact_mod_cast hlt'.le
