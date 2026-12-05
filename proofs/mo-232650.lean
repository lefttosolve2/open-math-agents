import OMAStatements.S_mo_232650
open OMA.S_mo_232650
namespace OMAAux_S_mo_232650

theorem main_aux : ¬ IsLocallyClosed S ∧ ¬ LocallyCompactSpace S  := by
  have hd : Dense S := by
    have h1 : Dense ({x : ℂ | x ≠ 0} ×ˢ (Set.univ : Set ℂ)) := (dense_compl_singleton (0 : ℂ)).prod dense_univ
    exact h1.mono fun p hp => Or.inl hp.1
  have hno : ¬ IsOpen S := by
    intro h
    have h0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
    have h1 : IsOpen ((fun y : ℂ => ((0 : ℂ), y)) ⁻¹' S) := h.preimage (continuous_const.prodMk continuous_id)
    have e : (fun y : ℂ => ((0 : ℂ), y)) ⁻¹' S = {0} := by
      ext y
      simp [S]
    rw [e] at h1
    exact not_isOpen_singleton (0 : ℂ) h1
  have hlc : ¬ IsLocallyClosed S := by
    intro h
    have := h.isOpen_preimage_val_closure
    rw [hd.closure_eq] at this
    have h2 := isOpen_univ.isOpenMap_subtype_val _ this
    rw [Subtype.image_preimage_coe, Set.univ_inter] at h2
    exact hno h2
  refine ⟨hlc, fun h => ?_⟩
  let p : S := ⟨((0 : ℂ), (0 : ℂ)), Or.inr rfl⟩
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds p
  obtain ⟨V, hV, hVK⟩ := (mem_nhds_subtype S p K).mp hKn
  obtain ⟨W, hWV, hW, h0⟩ := mem_nhds_iff.mp hV
  have hc : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have sub : W ⊆ Subtype.val '' K := by
    refine (hd.open_subset_closure_inter hW).trans (closure_minimal ?_ hc)
    rintro q ⟨hqW, hqS⟩
    exact ⟨⟨q, hqS⟩, hVK (hWV hqW), rfl⟩
  have WS : W ⊆ S := sub.trans (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have h1 : IsOpen ((fun y : ℂ => ((0 : ℂ), y)) ⁻¹' W) := hW.preimage (continuous_const.prodMk continuous_id)
  have e : (fun y : ℂ => ((0 : ℂ), y)) ⁻¹' W = {0} := by
    ext y
    constructor
    · intro hy
      rcases WS hy with h | h
      · exact absurd rfl h
      · exact h
    · rintro rfl
      exact h0
  rw [e] at h1
  exact not_isOpen_singleton (0 : ℂ) h1
end OMAAux_S_mo_232650

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by exact @OMAAux_S_mo_232650.main_aux
