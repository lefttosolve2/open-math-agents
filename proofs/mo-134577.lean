import OMAStatements.S_mo_134577
import Mathlib
open OMA.S_mo_134577
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  have key : ∀ n ≤ 8, ∀ a ∈ partitions n, evenParts a ≤ 8 ∧ largestRepeated a ≤ 8 ∧ halfMult a ≤ 8 := by
    intro n hn
    interval_cases n <;> decide +kernel
  have main : ∀ n ≤ 8, ∀ k ≤ 8, 
    ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => largestRepeated a = k).card ∧
      ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => halfMult a = k).card := by
    intro n hn
    interval_cases n <;> decide +kernel
  by_cases hk : k ≤ 8
  · exact main n hn k hk
  · have e : ∀ f : (Fin n → ℕ) → ℕ, (∀ a ∈ partitions n, f a ≤ 8) → ((partitions n).filter fun a => f a = k).card = 0 := by
      intro f hf
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha h; have := hf a ha; omega
    rw [e _ (fun a ha => (key n hn a ha).1), e _ (fun a ha => (key n hn a ha).2.1), e _ (fun a ha => (key n hn a ha).2.2)]
    simp
