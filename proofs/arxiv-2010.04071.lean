import OMAStatements.S_arxiv_2010_04071
import Mathlib

open OMA.S_arxiv_2010_04071 in
/-- Counterexample: `L = 1`, `c = 3`, so `H n = 3 ^ (n - 1)`. The only gap the hypothesis checks is
`B₁ = 0`, but `2` is not a sum of distinct powers of `3` (look at the sum modulo `3`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_04071.main) := by
  intro h
  have hP : IsPLRS 1 (fun _ => 3) (fun n => 3 ^ (n - 1)) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n h1 h2 => absurd h2 (by omega),
      fun n hn => ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ]
    ring
  have hg : ∀ n, 1 ≤ n → n ≤ 2 * 1 - 1 → 0 ≤ brownGap (fun n => 3 ^ (n - 1)) n := by
    intro n h1 h2
    obtain rfl : n = 1 := by omega
    simp [brownGap]
  obtain ⟨S, hS1, hS⟩ := h 1 _ _ hP hg 2 (by norm_num)
  have key : ∀ i ∈ S, 3 ^ (i - 1) % 3 = if i = 1 then 1 else 0 := by
    intro i hi
    have := hS1 i hi
    split_ifs with h1
    · subst h1
      norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ, Nat.mul_mod_left]
  have h2 : (∑ i ∈ S, 3 ^ (i - 1)) % 3 = (∑ i ∈ S, if i = 1 then 1 else 0) % 3 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl key]
  rw [hS, Finset.sum_ite_eq'] at h2
  split_ifs at h2 <;> norm_num at h2
