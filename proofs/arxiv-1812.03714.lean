import OMAStatements.S_arxiv_1812_03714
import Mathlib

-- The statement is false: the two-point antichain `Unit ⊕ Unit` (disjoint sum order) satisfies the
-- right-hand side (equal elements have a least upper bound, the two distinct elements have no common
-- upper bound) but `inl ()` and `inr ()` have no common lower bound, hence no greatest lower bound.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have key := (h (Unit ⊕ Unit)).mpr ?_
  · obtain ⟨m, hm⟩ := key (Sum.inl ()) (Sum.inr ())
    have h1 : m ≤ Sum.inl () := hm.1 (by simp)
    have h2 : m ≤ Sum.inr () := hm.1 (by simp)
    rcases m with m | m
    · exact Sum.not_inl_le_inr h2
    · exact Sum.not_inr_le_inl h1
  · intro f g
    rcases f with f | f <;> rcases g with g | g
    · left
      refine ⟨Sum.inl (), ?_⟩
      rw [Set.pair_eq_singleton]
      exact isLUB_singleton
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : Sum.inl f ≤ x := hx (by simp)
      have h2 : Sum.inr g ≤ x := hx (by simp)
      rcases x with x | x
      · exact Sum.not_inr_le_inl h2
      · exact Sum.not_inl_le_inr h1
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : Sum.inr f ≤ x := hx (by simp)
      have h2 : Sum.inl g ≤ x := hx (by simp)
      rcases x with x | x
      · exact Sum.not_inr_le_inl h1
      · exact Sum.not_inl_le_inr h2
    · left
      refine ⟨Sum.inr (), ?_⟩
      rw [Set.pair_eq_singleton]
      exact isLUB_singleton
