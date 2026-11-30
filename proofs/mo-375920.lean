import OMAStatements.S_mo_375920
import Mathlib

open Finset

private lemma OMA.all_prefix_sums (w : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j) →
      ∀ k : ℕ, k ≤ ∑ j ∈ range n, w j →
        ∃ J : Finset ℕ, J ⊆ range n ∧ ∑ j ∈ J, w j = k := by
  intro n
  induction n with
  | zero =>
      intro h k hk
      have hk0 : k = 0 := by simpa using hk
      refine ⟨∅, by simp, ?_⟩
      simp [hk0]
  | succ n ih =>
      intro h k hk
      let S : ℕ := ∑ j ∈ range n, w j
      have hn : w n ≤ 1 + S := h n (by omega)
      have hall : (∑ j ∈ range (n + 1), w j) = S + w n := by
        simp [S, sum_range_succ]
      have hh : ∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j := by
        intro i hi
        exact h i (by omega)
      by_cases hks : k ≤ S
      · obtain ⟨J, hJ, hsum⟩ := ih hh k hks
        refine ⟨J, ?_, hsum⟩
        exact hJ.trans (range_mono (by omega))
      · have hle : k - w n ≤ S := by
          rw [hall] at hk
          omega
        obtain ⟨J, hJ, hsum⟩ := ih hh (k - w n) hle
        have hnot : n ∉ J := by
          intro hmem
          have : n ∈ range n := hJ hmem
          simpa using this
        refine ⟨insert n J, ?_, ?_⟩
        · intro j hj
          rw [mem_insert] at hj
          rcases hj with rfl | hj
          · simp
          · exact (range_mono (by omega)) (hJ hj)
        · rw [sum_insert hnot, hsum]
          omega

theorem OMA.solution : type_of% @OMA.S_mo_375920.main := by
  intro n w hsorted hbound heven
  obtain ⟨m, hm⟩ := heven
  have hm_le : m ≤ ∑ j ∈ range n, w j := by omega
  obtain ⟨J, hJ, hJsum⟩ := OMA.all_prefix_sums w n hbound m hm_le
  refine ⟨J, hJ, ?_⟩
  have htotal : (∑ j ∈ range n \ J, w j) + (∑ j ∈ J, w j) =
      (∑ j ∈ range n, w j) :=
    Finset.sum_sdiff (s₁ := J) (s₂ := range n) (f := w) hJ
  omega
