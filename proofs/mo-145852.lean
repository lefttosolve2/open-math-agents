import OMAStatements.S_mo_145852

-- Proof against a statement another account has sent (pull request 145918); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145852.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => by simp, ⟨fun h i => ?_, fun h i => ?_⟩⟩
  · have h1 := h i
    rw [sub_nonneg, le_div_iff₀ (hx i)] at h1
    linarith
  · rw [sub_nonneg, le_div_iff₀ (hx i)]
    linarith [h i]
