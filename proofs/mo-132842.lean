import OMAStatements.S_mo_132842

open OMA.S_mo_132842

theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hneg : (-1 : Matrix (Fin n) (Fin n) ℂ) = algebraMap ℂ _ (-1) := by
    rw [map_neg, map_one]
  refine ⟨1, 1, -1, Submonoid.one_mem _, ⟨Submonoid.one_mem _, ?_⟩,
    ⟨?_, ?_⟩, ?_, spectrum.one_eq, ?_, ?_⟩
  · intro j
    exact ⟨1, by simp⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp
  · intro j
    exact ⟨1, by simp⟩
  · intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
    norm_num at this
  · rw [hneg, spectrum.scalar_eq]
  · rw [spectrum.one_eq, hneg, spectrum.scalar_eq]
    intro h
    have : (1 : ℂ) ∈ ({-1} : Set ℂ) := h ▸ rfl
    simp at this
    norm_num at this
