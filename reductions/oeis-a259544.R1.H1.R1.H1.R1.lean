import OMAReductions.R_oeis_a259544_R1_H1_R1
import Mathlib

open OMA.S_oeis_a259544
open scoped BigOperators

lemma means_iff (s : Finset ℕ) : hasDistinctMeans s ↔
      ∀ u ∈ s.powerset.filter (fun t => t.Nonempty),
        ∀ v ∈ s.powerset.filter (fun t => t.Nonempty),
          (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  constructor
  · intro h u hu v hv heq
    exact h u v (by simpa using (Finset.mem_filter.mp hu).1)
      (by simpa using (Finset.mem_filter.mp hv).1)
      (by simpa using (Finset.mem_filter.mp hu).2)
      (by simpa using (Finset.mem_filter.mp hv).2) heq
  · intro h u v hu hv hu0 hv0 heq
    exact h u (by simp [hu, hu0]) v (by simp [hv, hv0]) heq


lemma no_three_small : ∀ s ∈ (Finset.Icc 1 3).powerset.filter (fun t => t.card = 3),
    ¬ hasDistinctMeans s := by
  intro s hs
  rw [means_iff]
  revert s
  decide +kernel

lemma witness_three : hasDistinctMeans ({1, 2, 4} : Finset ℕ) := by
  rw [means_iff]
  decide +kernel

theorem a_three : a 3 = 4 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨{1,2,4}, by decide, ?_, witness_three⟩
    decide
  · refine le_csInf ⟨4, ?_⟩ ?_
    · refine ⟨{1,2,4}, by decide, ?_, witness_three⟩
      decide
    · intro m ⟨s, hs, hb, hd⟩
      by_contra hm
      have hsm : s ⊆ Finset.Icc 1 3 := by
        intro x hx
        have h := hb x hx
        simp only [Finset.mem_Icc]
        omega
      have hmem : s ∈ (Finset.Icc 1 3).powerset.filter (fun t => t.card = 3) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsm, hs⟩
      exact no_three_small s hmem hd


private lemma no_1_below : ∀ s ∈ (Finset.Icc 1 0).powerset.filter (fun t => t.card = 1),
    ¬ hasDistinctMeans s := by
  intro s hs
  rw [means_iff]
  revert s
  decide +kernel

private lemma witness_1 : hasDistinctMeans (Finset.Icc 1 1) := by
  rw [means_iff]
  decide +kernel

private theorem a_1 : a 1 = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Finset.Icc 1 1, by decide, ?_, witness_1⟩
    decide
  · refine le_csInf ⟨1, ?_⟩ ?_
    · refine ⟨Finset.Icc 1 1, by decide, ?_, witness_1⟩
      decide
    · intro m ⟨s, hs, hb, hd⟩
      by_contra hm
      have hsm : s ⊆ Finset.Icc 1 0 := by
        intro x hx
        have h := hb x hx
        simp only [Finset.mem_Icc]
        omega
      have hmem : s ∈ (Finset.Icc 1 0).powerset.filter (fun t => t.card = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsm, hs⟩
      exact no_1_below s hmem hd

private lemma no_2_below : ∀ s ∈ (Finset.Icc 1 1).powerset.filter (fun t => t.card = 2),
    ¬ hasDistinctMeans s := by
  intro s hs
  rw [means_iff]
  revert s
  decide +kernel

private lemma witness_2 : hasDistinctMeans (Finset.Icc 1 2) := by
  rw [means_iff]
  decide +kernel

private theorem a_2 : a 2 = 2 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Finset.Icc 1 2, by decide, ?_, witness_2⟩
    decide
  · refine le_csInf ⟨2, ?_⟩ ?_
    · refine ⟨Finset.Icc 1 2, by decide, ?_, witness_2⟩
      decide
    · intro m ⟨s, hs, hb, hd⟩
      by_contra hm
      have hsm : s ⊆ Finset.Icc 1 1 := by
        intro x hx
        have h := hb x hx
        simp only [Finset.mem_Icc]
        omega
      have hmem : s ∈ (Finset.Icc 1 1).powerset.filter (fun t => t.card = 2) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsm, hs⟩
      exact no_2_below s hmem hd

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1

open OMA.S_oeis_a259544

/-- The five-element lower bound. -/
def H1 : Prop := 16 ≤ a 5

/-- The remaining lower bounds for 6 through 16 elements. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 16 → 2 ^ (n - 1) ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1.H1 := by
  intro h1 h2 n hn hn4 h16
  by_cases h5 : n < 5
  · have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h with rfl | rfl | rfl
    · rw [a_1]; norm_num
    · rw [a_2]; norm_num
    · rw [a_three]; norm_num
  · by_cases h : n = 5
    · subst n
      norm_num only [show 5 - 1 = 4 by decide, show 2 ^ (4 : ℕ) = 16 by decide]
      exact h1
    · exact h2 n (by omega) h16

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1
