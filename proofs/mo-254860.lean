import OMAStatements.S_mo_254860

open OMA.S_mo_254860

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K hG hK A χ hχ b hb hbχ
  letI := hG
  letI := hK
  let f : K →ₗ[K] K :=
    { toFun := fun x => b * x
      map_add' := by
        intro x y
        ring
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨f, ?_, ?_⟩
  · constructor
    · intro x y hxy
      dsimp [f] at hxy
      exact mul_left_cancel₀ hb hxy
    · intro y
      refine ⟨b⁻¹ * y, ?_⟩
      dsimp [f]
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  · intro g x
    dsimp [f]
    rw [A.act_mulK, hbχ g]
    ring
