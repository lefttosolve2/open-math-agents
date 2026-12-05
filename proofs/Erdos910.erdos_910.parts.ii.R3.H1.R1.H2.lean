import OMAReductions.R_Erdos910_erdos_910_parts_ii_R3_H1_R1

open Set Cardinal
open scoped Cardinal

/-- Distinct subsets of the available limit points give distinct connected extensions. -/
theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_ii_R3_H1_R1.H2 := by
  intro n X A hAX hA hn
  let D := (X ∩ closure A) \ A
  let extend (s : Set D) : {V : Set (EuclideanSpace ℝ (Fin n)) |
      V ⊆ X ∧ IsConnected V ∧ V.Nontrivial} :=
    ⟨A ∪ Subtype.val '' s, union_subset hAX (by rintro _ ⟨x, _, rfl⟩; exact x.property.1.1),
      hA.subset_closure subset_union_left (union_subset subset_closure
        (by rintro _ ⟨x, _, rfl⟩; exact x.property.1.2)), hn.mono subset_union_left⟩
  change 2 ^ #D ≤ _
  rw [← mk_set]
  apply mk_le_of_injective (f := extend)
  intro s t he
  have h := congrArg Subtype.val he
  change A ∪ Subtype.val '' s = A ∪ Subtype.val '' t at h
  ext x
  have hnot : x.val ∉ A := x.property.2
  simpa [Set.mem_union, hnot, Subtype.val_injective.mem_set_image] using Set.ext_iff.mp h x.val
