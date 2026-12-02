import OMAStatements.S_mo_320744

-- Conjugation preserves the trace. The rotation by a quarter turn lies in `SO₂(ℝ)` and has
-- trace `0`, while a diagonal matrix `diag(a, d)` with `a d = 1` has trace `a + d ≠ 0`.

theorem OMA.solution : type_of% @OMA.S_mo_320744.main := by
  rintro ⟨g, hg⟩
  let R : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hR : R ∈ (fun M => g * M * g⁻¹) ''
      {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} := by
    rw [hg]
    show _ ∧ _
    constructor <;> simp [R]
  obtain ⟨M, ⟨h01, h10⟩, hM⟩ := hR
  have htr : Matrix.trace (R : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hM, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hdet := M.2
  rw [Matrix.det_fin_two, h01, h10] at hdet
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  simp [R] at htr
  have h1 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    linarith
  rw [h1] at hdet
  nlinarith [sq_nonneg ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
