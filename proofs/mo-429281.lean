import OMAStatements.S_mo_429281
open OMA.S_mo_429281
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_429281.main := by
  dsimp only
  refine ⟨contMDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [mfderiv_id]
    exact Function.surjective_id
  · have hz : Module.finrank ℝ Z = 0 := by exact?
    rw [hz, Module.finrank_self]
    decide
  · intro n
    refine ⟨?_, fun _ => 0, contMDiff_const, ?_, ?_⟩
    · exact?
    · intro x a b _
      change (a : Z) = (b : Z)
      funext i
      exact Fin.elim0 i
    · ext y
      simp only [Set.mem_range, Set.mem_preimage, id_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
  · intro m n hne h
    obtain ⟨e⟩ := h
    have hc : m + 1 = n + 1 := by
      simpa using Fintype.card_congr e.toEquiv
    exact hne (Nat.add_right_cancel hc)
