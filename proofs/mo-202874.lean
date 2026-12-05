import OMAStatements.S_mo_202874

namespace OMA.S_mo_202874.Aux

theorem norm_diag {N : ℕ} (a : Fin N → ℂ)
    (h : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) : ‖a i‖ = 1 := by
  have h1 := (Matrix.mem_unitaryGroup_iff'.1 h)
  have h2 := congrFun (congrFun h1 i) i
  simp [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply] at h2
  have h3 := congrArg (fun z : ℂ => ‖z‖) h2
  simp only [norm_mul, RCLike.norm_conj, norm_one] at h3
  have : ‖a i‖ ^ 2 = 1 := by rw [sq]; exact h3
  have h0 : 0 ≤ ‖a i‖ := norm_nonneg _
  nlinarith

end OMA.S_mo_202874.Aux

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hU) hb, ?_⟩
  intro i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, 
    OMA.S_mo_202874.Aux.norm_diag a ha, OMA.S_mo_202874.Aux.norm_diag b hb]
