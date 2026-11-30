import OMAReductions.R_mo_490051_R1

/-!
MathOverflow 490051, first branch.

Suppose `F` covers `Fin n` and is closed under unions, and that `F` holds a member `B` with an
element `k` such that every member avoiding `k` is disjoint from `B`. On the members that avoid
`k`, the map `A |-> A ∪ B` is injective: intersecting the equality `A1 ∪ B = A2 ∪ B`
elementwise recovers `A1` from `A2`, because neither side may pick up an element of `B`. The same
map raises cardinality by at least one, since `A ∪ B` is a disjoint union with the nonempty `B`.
So it embeds the members avoiding `k` into the members containing `k`, each strictly larger, and
that is the stated inequality.
-/

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  intro n F npos hcover hunion hex
  obtain ⟨B, hB, k, hk, hdisj⟩ := hex
  refine ⟨k, ?_⟩
  let S := F.filter (fun A => k ∉ A)
  have hb : 0 < B.card := Finset.card_pos.mpr ⟨k, hk⟩
  have hgrow : ∀ A ∈ S, A.card + 1 ≤ (A ∪ B).card := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hd : Disjoint A B := hdisj A hAF (Finset.mem_filter.mp hA).2
    have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
    omega
  have hInj : Set.InjOn (fun A => A ∪ B) (S : Set _) := by
    intro A1 hA1 A2 hA2 heq
    have heq' : A1 ∪ B = A2 ∪ B := heq
    have h1 : Disjoint A1 B :=
      hdisj A1 (Finset.mem_filter.mp hA1).1 (Finset.mem_filter.mp hA1).2
    have h2 : Disjoint A2 B :=
      hdisj A2 (Finset.mem_filter.mp hA2).1 (Finset.mem_filter.mp hA2).2
    refine Finset.Subset.antisymm ?_ ?_
    · intro x hx
      have hmem : x ∈ A2 ∪ B := by
        rw [← heq']
        exact Finset.mem_union.mpr (Or.inl hx)
      cases Finset.mem_union.mp hmem with
      | inl h => exact h
      | inr h => exact absurd h (Finset.disjoint_left.mp h1 hx)
    · intro x hx
      have hmem : x ∈ A1 ∪ B := by
        rw [heq']
        exact Finset.mem_union.mpr (Or.inl hx)
      cases Finset.mem_union.mp hmem with
      | inl h => exact h
      | inr h => exact absurd h (Finset.disjoint_left.mp h2 hx)
  have himg : S.image (fun A => A ∪ B) ⊆ F.filter (fun A => k ∈ A) := by
    rw [Finset.image_subset_iff]
    intro A hA
    exact Finset.mem_filter.mpr ⟨hunion A (Finset.mem_filter.mp hA).1 B hB,
      Finset.mem_union.mpr (Or.inr hk)⟩
  calc (∑ A ∈ S, (A.card + 1))
      ≤ ∑ A ∈ S, (A ∪ B).card := Finset.sum_le_sum hgrow
    _ = ∑ X ∈ S.image (fun A => A ∪ B), X.card :=
        (Finset.sum_image hInj).symm
    _ ≤ ∑ A ∈ F.filter (fun A => k ∈ A), A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => Nat.zero_le _)
