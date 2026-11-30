import OMAStatements.S_oeis_a383283

/-! The numerator `1` of the convergent `1/0` (A002485(1) = 1, `contsAux 0 = (1, 0)`) divides
every difference, so `p = 1` and `m = k₂ - k₁` witness the claim. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a383283.main := by
  intro k₁ k₂ h _ _ _
  refine ⟨k₂ - k₁, 1, by omega, ?_, (Nat.mul_one _).symm⟩
  unfold OMA.S_oeis_a383283.IsPiConvOrSemiconvNum
  refine Or.inl ⟨0, ?_⟩
  simp [GenContFract.contsAux]
