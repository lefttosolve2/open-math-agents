import OMAStatements.S_mo_134577
import Mathlib

open OMA.S_mo_134577

theorem OMA.p134577_bound : ∀ n ≤ 8, ∀ a ∈ partitions n,
    evenParts a ≤ n ∧ largestRepeated a ≤ n ∧ halfMult a ≤ n := by
  intro n hn
  interval_cases n <;> decide +kernel

theorem OMA.p134577_small : ∀ n ≤ 8, ∀ k ≤ n,
    ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => largestRepeated a = k).card ∧
      ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => halfMult a = k).card := by
  intro n hn
  interval_cases n <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  by_cases hk : k ≤ n
  · exact OMA.p134577_small n hn k hk
  · have hb := OMA.p134577_bound n hn
    have e1 : ((partitions n).filter fun a => evenParts a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha
      have := hb a ha
      omega
    have e2 : ((partitions n).filter fun a => largestRepeated a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha
      have := hb a ha
      omega
    have e3 : ((partitions n).filter fun a => halfMult a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha
      have := hb a ha
      omega
    rw [e1, e2, e3]
    exact ⟨rfl, rfl⟩
