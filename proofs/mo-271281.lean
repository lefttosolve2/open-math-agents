import OMAStatements.S_mo_271281
open OMA.S_mo_271281
open Set TopologicalSpace Topology
namespace OMAAux_S_mo_271281

theorem main_aux : ∀ (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] [NoetherianSpace B]
    (f : A → B), IsLocalHomeomorph f → (NoetherianSpace A ↔ IsCompact (univ : Set A))  := by
  intro A B _ _ _ f hf
  constructor
  · intro hA
    exact NoetherianSpace.isCompact univ
  · intro hc
    have hlocal : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U := by
      intro x
      obtain ⟨e, hx, he⟩ := hf x
      refine ⟨e.source, e.open_source, hx, ?_⟩
      have hind : IsInducing (fun y : e.source => f y) := by
        have h := (e.isOpenEmbedding_restrict).isInducing
        have : (fun y : e.source => f y) = e.source.restrict e := by
          funext y; rw [he]; rfl
        rw [this]; exact h
      exact hind.noetherianSpace
    choose U hUo hxU hUn using hlocal
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
    have hun : NoetherianSpace (⋃ i : t, U i.1) := by
      have : ∀ i : t, NoetherianSpace (U i.1) := fun i => hUn i.1
      exact NoetherianSpace.iUnion (fun i : t => U i.1)
    have heq : (⋃ i : t, U i.1) = univ := by
      refine eq_univ_of_univ_subset (ht.trans (fun y hy => ?_))
      obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩
    rw [heq] at hun
    exact noetherian_univ_iff.mp hun
end OMAAux_S_mo_271281

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by exact @OMAAux_S_mo_271281.main_aux
