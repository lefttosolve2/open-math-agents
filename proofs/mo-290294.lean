import OMAStatements.S_mo_290294
import Mathlib

/-!
Through the isomorphism `T ≅ G ⋙ powerset`, it suffices to show: if `A ≠ B` are subsets with the
same direct image under `g`, there is a third subset `C` with that image. If neither contains the
other, take `A ∪ B`; if `A ⊆ B`, pick `x ∈ B \ A` and `a' ∈ A` with `g a' = g x`, and take
`insert x (A \ {a'})`; the case `B ⊆ A` is symmetric.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290294.main := by
  intro T G e X Y f a b hab hf
  let g : G.obj X → G.obj Y := fun x => G.map f x
  have sub : ∀ A B : Set (G.obj X), A ⊆ B → A ≠ B → g '' A = g '' B →
      ∃ C : Set (G.obj X), C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
    intro A B hAB hne himg
    obtain ⟨x, hxB, hxA⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩)
    have hgx : g x ∈ g '' A := himg ▸ Set.mem_image_of_mem g hxB
    obtain ⟨a', ha'A, ha'x⟩ := hgx
    refine ⟨insert x (A \ {a'}), ?_, ?_, ?_⟩
    · intro h
      exact hxA (h ▸ Set.mem_insert x _)
    · intro h
      have h2 : a' ∈ insert x (A \ {a'}) := h ▸ hAB ha'A
      rcases h2 with h1 | h1
      · exact hxA (h1 ▸ ha'A)
      · exact h1.2 (Set.mem_singleton a')
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with rfl | hz
        · exact ⟨a', ha'A, ha'x⟩
        · exact ⟨z, hz.1, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        by_cases hza : z = a'
        · subst hza
          exact ⟨x, Set.mem_insert x _, ha'x.symm⟩
        · exact ⟨z, Set.mem_insert_of_mem x ⟨hz, hza⟩, rfl⟩
  have key : ∀ A B : Set (G.obj X), A ≠ B → g '' A = g '' B →
      ∃ C : Set (G.obj X), C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
    intro A B hne himg
    by_cases h1 : A ⊆ B
    · exact sub A B h1 hne himg
    by_cases h2 : B ⊆ A
    · obtain ⟨C, hCB, hCA, hC⟩ := sub B A h2 hne.symm himg.symm
      exact ⟨C, hCA, hCB, hC.trans himg.symm⟩
    · refine ⟨A ∪ B, ?_, ?_, ?_⟩
      · intro h
        exact h2 (Set.union_eq_left.mp h)
      · intro h
        exact h1 (Set.union_eq_right.mp h)
      · rw [Set.image_union, ← himg, Set.union_self]
  have nat : ∀ t : T.obj X, (e.hom.app Y (T.map f t) : Set (G.obj Y)) =
      g '' (e.hom.app X t : Set (G.obj X)) := fun t => CategoryTheory.NatTrans.naturality_apply e.hom f t
  have hX : ∀ t : T.obj X, e.inv.app X (e.hom.app X t) = t := fun t => by simp
  have hX' : ∀ S : Set (G.obj X), e.hom.app X (e.inv.app X S) = S := fun S => by
    show (e.inv.app X ≫ e.hom.app X) S = S
    rw [Iso.inv_hom_id_app]
    rfl
  have hY : ∀ t : T.obj Y, e.inv.app Y (e.hom.app Y t) = t := fun t => by simp
  obtain ⟨C, hCa, hCb, hC⟩ := key (e.hom.app X a) (e.hom.app X b)
    (fun h => hab (by rw [← hX a, h, hX b])) (by rw [← nat a, ← nat b, hf])
  refine ⟨e.inv.app X C, ?_, ?_, ?_⟩
  · intro h
    apply hCa
    rw [← h, hX']
  · intro h
    apply hCb
    rw [← h, hX']
  · rw [← hY (T.map f (e.inv.app X C)), ← hY (T.map f a), nat, nat, hX', hC]
