import OMAStatements.S_mo_215792
open OMA.S_mo_215792
namespace OMAAux_S_mo_215792

theorem main_aux :
    ∀ {X : Type*} [TopologicalSpace X] (φ : ℝ → X → X) (N Init : Set X),
      (∀ x, φ 0 x = x) → (∀ s t x, φ (s + t) x = φ s (φ t x)) →
      (∀ x, Continuous fun t => φ t x) → IsClosed N → Init ⊆ N →
      (∀ x ∈ Init, ∀ t ≥ 0, φ t x ∈ frontier N →
        ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ico 0 δ, φ s (φ t x) ∈ N) →
      ∀ x ∈ Init, ∀ t ≥ 0, φ t x ∈ N  := by
  intro X _ φ N Init h0 hadd hc hN hsub hbd x hx t ht
  have : Set.Icc (0 : ℝ) t ⊆ {u | φ u x ∈ N} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((hN.preimage (hc x)).inter isClosed_Icc) ?_ ?_
    · show φ 0 x ∈ N
      rw [h0]
      exact hsub hx
    · rintro u ⟨hu, hu0, _⟩
      by_cases hi : φ u x ∈ interior N
      · have : {v | φ v x ∈ interior N} ∈ nhds u := (isOpen_interior.preimage (hc x)).mem_nhds hi
        exact nhdsWithin_le_nhds (Filter.mem_of_superset this fun v hv => interior_subset (s := N) hv)
      · have hf : φ u x ∈ frontier N := ⟨subset_closure hu, hi⟩
        obtain ⟨δ, hδ, h⟩ := hbd x hx u hu0 hf
        refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show u < u + δ by linarith)) fun v hv => ?_
        have := h (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [← hadd, sub_add_cancel] at this
        exact this
  exact this ⟨ht, le_rfl⟩
end OMAAux_S_mo_215792

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by exact @OMAAux_S_mo_215792.main_aux
