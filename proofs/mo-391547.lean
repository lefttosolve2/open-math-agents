import OMAStatements.S_mo_391547
import Mathlib

/-!
Kernel evaluation over all permutations of 1..n for n <= 7: the counts agree for k <= 7, and no
permutation has more than 7 peaks before or after runsort, so for larger k both counts are zero.
-/

namespace OMA.Q391547

open OMA.S_mo_391547

theorem small : ∀ n ∈ Finset.range 8, ∀ k ∈ Finset.range 8,
    ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length =
      ((List.range' 1 n).permutations'.filter
        (fun p => (peaks (runsort p)).length = k)).length := by
  decide +kernel

theorem bound0 : ∀ n ∈ Finset.range 8, ((List.range' 1 n).permutations'.filter
    (fun p => 8 ≤ (peaks p).length ∨ 8 ≤ (peaks (runsort p)).length)).length = 0 := by
  decide +kernel

theorem bound : ∀ n ∈ Finset.range 8, ∀ p ∈ (List.range' 1 n).permutations',
    (peaks p).length < 8 ∧ (peaks (runsort p)).length < 8 := by
  intro n hn p hp
  have h := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp (bound0 n hn)) p hp
  simp only [decide_eq_true_eq, not_or, not_le] at h
  exact h

end OMA.Q391547

theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  by_cases hk : k < 8
  · exact OMA.Q391547.small n (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr hk)
  · have h1 := OMA.Q391547.bound n (Finset.mem_range.mpr (by omega))
    rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
    · intro p hp
      have := (h1 p hp).2
      simp only [decide_eq_true_eq]
      omega
    · intro p hp
      have := (h1 p hp).1
      simp only [decide_eq_true_eq]
      omega
