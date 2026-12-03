import OMAStatements.S_mo_272754

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_272754.main := by
  intro n U
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  ext x
  let ev : C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
  have hm := RingHom.ker_isMaximal_of_surjective ev fun r => ⟨ContMDiffMap.const r, rfl⟩
  exact (sInf_le ⟨bot_le, hm⟩ : Ideal.jacobson ⊥ ≤ RingHom.ker ev) hf
