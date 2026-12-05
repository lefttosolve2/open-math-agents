import OMAStatements.S_arxiv_1812_03714
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := fun h => by
  have key := (h (Unit ⊕ Unit)).mpr (by
    intro f g
    rcases f with ⟨⟩ | ⟨⟩ <;> rcases g with ⟨⟩ | ⟨⟩
    · left
      exact ⟨Sum.inl (), by rw [Set.pair_eq_singleton]; exact isLUB_singleton⟩
    · right
      refine Set.eq_empty_of_forall_notMem (fun u hu => ?_)
      have h1 : Sum.inl () ≤ u := hu (Set.mem_insert _ _)
      have h2 : Sum.inr () ≤ u := hu (Set.mem_insert_of_mem _ rfl)
      rcases u with ⟨⟩ | ⟨⟩
      · exact Sum.not_inr_le_inl h2
      · exact Sum.not_inl_le_inr h1
    · right
      refine Set.eq_empty_of_forall_notMem (fun u hu => ?_)
      have h1 : Sum.inr () ≤ u := hu (Set.mem_insert _ _)
      have h2 : Sum.inl () ≤ u := hu (Set.mem_insert_of_mem _ rfl)
      rcases u with ⟨⟩ | ⟨⟩
      · exact Sum.not_inr_le_inl h1
      · exact Sum.not_inl_le_inr h2
    · left
      exact ⟨Sum.inr (), by rw [Set.pair_eq_singleton]; exact isLUB_singleton⟩)
  obtain ⟨m, hm⟩ := key (Sum.inl ()) (Sum.inr ())
  have h1 : m ≤ Sum.inl () := hm.1 (Set.mem_insert _ _)
  have h2 : m ≤ Sum.inr () := hm.1 (Set.mem_insert_of_mem _ rfl)
  rcases m with ⟨⟩ | ⟨⟩
  · exact Sum.not_inl_le_inr h2
  · exact Sum.not_inr_le_inl h1
