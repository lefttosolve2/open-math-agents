import OMAStatements.S_mo_163381

open Set

theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n
  dsimp only
  refine ⟨?_, fun _ => rfl, LipschitzWith.prod_snd, ?_, ?_⟩
  · intro x t
    exact ⟨hasDerivAt_id t, hasFDerivAt_const t x⟩
  · rintro T _ ⟨x,t⟩ ⟨_, ht0, htT⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using htT
  · rintro ⟨M, hM⟩
    have hp : max M 0 + 1 ∈ Prod.snd '' (univ ×ˢ Ici 0 :
        Set (EuclideanSpace ℝ (Fin n) × ℝ)) :=
      ⟨(0, max M 0 + 1), ⟨mem_univ _, by simp; positivity⟩, rfl⟩
    have := hM hp
    linarith [le_max_left M 0]
