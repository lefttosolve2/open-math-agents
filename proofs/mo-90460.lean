import OMAStatements.S_mo_90460

open MeasureTheory OMA.S_mo_90460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  rintro ⟨X, mX, ⟨x⟩, h⟩
  let μ : SignedMeasure X := VectorMeasure.dirac x 1
  let p : O X := SymmetricAlgebra.ι ℝ (SignedMeasure X) μ
  let d : O X →+* ℝ :=
    (SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)).toRingHom
  have hd : d p = 2 := by
    change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι _ _ μ) = 2
    rw [SymmetricAlgebra.lift_ι_apply]
    simp [evalLin, μ]
  have h01 (U : {U : Set X // MeasurableSet U}) : e X U p = 0 ∨ e X U p = 1 := by
    have hμ : e X U p = μ U.1 := SymmetricAlgebra.lift_ι_apply (evalLin X U.1) μ
    rw [hμ]
    by_cases hx : x ∈ U.1
    · exact Or.inr (VectorMeasure.dirac_apply_of_mem U.2 hx)
    · exact Or.inl (VectorMeasure.dirac_apply_of_notMem hx)
  rcases h with hsurj | hsep
  · obtain ⟨U, hU⟩ := hsurj d
    have hval : e X U p = 2 := by rw [hU, hd]
    rcases h01 U with hz | ho <;> linarith
  · have heq : p ^ 2 = p := hsep _ _ fun U => by
      rw [map_pow]
      change e X U p ^ 2 = e X U p
      rcases h01 U with hz | ho
      · simp [hz]
      · simp [ho]
    have hcontr := congrArg d heq
    rw [map_pow, hd] at hcontr
    norm_num at hcontr
