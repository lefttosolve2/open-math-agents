import OMAStatements.S_mo_378708
import Mathlib

-- The solution set is symmetric under v -> -v and the summand is odd, so the sum equals
-- its own negative.

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have hneg : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    rw [hs] at hv ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    linear_combination hv
  have h : (∑ v ∈ s, (α * v.1 + β * v.2)) = ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    apply Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg
    · intro v _; exact neg_neg v
    · intro v _; exact neg_neg v
    · intro v _
      simp only [Prod.fst_neg, Prod.snd_neg]
      ring
  rw [Finset.sum_neg_distrib] at h
  omega
