import OMAStatements.S_mo_320518

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_320518.main := by
  intro R _ n A
  dsimp only
  intro hA
  have hmem : A ∈ Matrix.symplecticGroup (Fin n) R :=
    (SymplecticGroup.mem_iff' (l := Fin n) (R := R)).mpr hA
  let g : Matrix.symplecticGroup (Fin n) R := ⟨A, hmem⟩
  have hinv_eq : ((g⁻¹ : Matrix.symplecticGroup (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      -Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R := by
    simp [g, SymplecticGroup.coe_inv, Matrix.mul_assoc]
  have hleft : (-Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R) * A = 1 := by
    rw [← hinv_eq]
    exact congrArg Subtype.val (inv_mul_cancel g)
  have hright : A * (-Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R) = 1 := by
    rw [← hinv_eq]
    exact congrArg Subtype.val (mul_inv_cancel g)
  have htrans : A * Matrix.J (Fin n) R * Aᵀ = Matrix.J (Fin n) R := by
    have ht := SymplecticGroup.transpose_mem hmem
    rw [SymplecticGroup.mem_iff', Matrix.transpose_transpose] at ht
    exact ht
  have hBmem : (-Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R)ᵀ * Matrix.J (Fin n) R *
      (-Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R) = Matrix.J (Fin n) R := by
    rw [← hinv_eq]
    exact (SymplecticGroup.mem_iff' (l := Fin n) (R := R)).mp (g⁻¹).2
  exact ⟨SymplecticGroup.symplectic_det hmem, hleft, hright, htrans, hBmem⟩
