import OMAStatements.S_mo_375920
import Mathlib

-- Problem mo-375920: if each weight is at most one more than the sum of the earlier ones, then by
-- induction every integer between 0 and w₀ + ⋯ + w_{k-1} is a subset sum of the first k
-- weights (add w_k exactly when the target exceeds the earlier total). With an even total 2m,
-- a subset of sum m and its complement balance.

open Finset

namespace OMA.P_mo_375920

theorem key (w : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j) :
    ∀ k ≤ n, ∀ t ≤ ∑ j ∈ range k, w j, ∃ J ⊆ range k, ∑ j ∈ J, w j = t := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    simp at ht
    exact ⟨∅, by simp, by simp [ht]⟩
  | succ k ih =>
    intro hk t ht
    rw [sum_range_succ] at ht
    by_cases hts : t ≤ ∑ j ∈ range k, w j
    · obtain ⟨J, hJ, hs⟩ := ih (by omega) t hts
      exact ⟨J, hJ.trans (range_subset_range.mpr (by omega)), hs⟩
    · have hwk := h k (by omega)
      obtain ⟨J, hJ, hs⟩ := ih (by omega) (t - w k) (by omega)
      have hkJ : k ∉ J := fun hk' => by simpa using hJ hk'
      refine ⟨insert k J, ?_, ?_⟩
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · simp
        · have := hJ hx; simp at this ⊢; omega
      · rw [sum_insert hkJ, hs]; omega

theorem main_proof :
    ∀ (n : ℕ) (w : ℕ → ℕ), (∀ i j, i ≤ j → j < n → w i ≤ w j) →
      (∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j) → Even (∑ j ∈ range n, w j) →
      ∃ J ⊆ range n, ∑ j ∈ J, w j = ∑ j ∈ range n \ J, w j := by
  intro n w _ h he
  obtain ⟨m, hm⟩ := he
  obtain ⟨J, hJ, hs⟩ := key w n h n le_rfl m (by omega)
  refine ⟨J, hJ, ?_⟩
  have := sum_sdiff hJ (f := w)
  omega

end OMA.P_mo_375920

theorem OMA.solution : type_of% @OMA.S_mo_375920.main := OMA.P_mo_375920.main_proof
