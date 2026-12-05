import OMAStatements.S_mo_29067
open OMA.S_mo_29067
namespace OMAAux_S_mo_29067

theorem main_aux :
    ∀ (X : Type) [TopologicalSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X]
      (f : X → ℕ), Continuous f → Function.Surjective f → ¬ Function.Injective f  := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨x, hx⟩ := hsurj 0
  obtain ⟨y, hy⟩ := hsurj 1
  have hxy : x ≠ y := by
    intro h
    rw [h, hy] at hx
    exact one_ne_zero hx
  have hopen : ∀ a : X, IsOpen ({a} : Set X) := by
    intro a
    have : ({a} : Set X) = f ⁻¹' {f a} := by
      ext b
      exact ⟨fun h => by rw [Set.mem_singleton_iff.mp h]; rfl, fun h => hinj h⟩
    rw [this]
    exact (isOpen_discrete _).preimage hf
  have key : ∀ a b : X, a < b → False := by
    intro a b hab
    have h1 : (nhdsWithin a (Set.Ioi a)).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    have h2 : ({a} : Set X) ∈ nhdsWithin a (Set.Ioi a) :=
      mem_nhdsWithin_of_mem_nhds ((hopen a).mem_nhds rfl)
    obtain ⟨c, hc1, hc2⟩ := h1.nonempty_of_mem (Filter.inter_mem h2 self_mem_nhdsWithin)
    rw [Set.mem_singleton_iff.mp hc1] at hc2
    exact lt_irrefl a hc2
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key _ _ h
  · exact key _ _ h
end OMAAux_S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by exact @OMAAux_S_mo_29067.main_aux
