import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hnd hnd'
  refine ⟨fun a b v h => ?_, fun Φ h2 h3 => ?_⟩
  · have := hnd (v - a * b) (fun c => by rw [sub_mul, map_sub, h c, sub_self])
    exact sub_eq_zero.mp this
  · have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have := hnd' (Φ (a * b) - Φ a * Φ b) (fun c' => by
        obtain ⟨c, rfl⟩ := Φ.surjective c'
        rw [sub_mul, map_sub, h2, h3, sub_self])
      exact sub_eq_zero.mp this
    refine ⟨hmul, ?_⟩
    have h := hmul (Φ.symm 1) 1
    rw [mul_one, LinearEquiv.apply_symm_apply, one_mul] at h
    exact h.symm
