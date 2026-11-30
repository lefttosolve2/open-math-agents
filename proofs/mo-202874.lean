import OMAStatements.S_mo_202874

private theorem diagonal_norm {N : ℕ} (d : Fin N → ℂ)
    (hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ‖d i‖ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hd
  change Matrix.diagonal d * (Matrix.diagonal d).conjTranspose = 1 at h
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h
  have he : d i * star (d i) = 1 := by
    simpa using congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i i) h
  have hn := congrArg norm he
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (d i)]

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨mul_mem (mul_mem ha hU) hb, ?_⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul,
    diagonal_norm a ha, diagonal_norm b hb, one_mul, mul_one]
