import OMAStatements.S_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  have hne : ε ≠ 0 := ne_of_gt hε
  refine ⟨ε⁻¹, 2*ε/3, by positivity, by linarith, ?_, ?_, ?_⟩
  · have hd := ((hasDerivAt_id (0 : ℝ)).pow 2).sub (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul ε⁻¹)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] at hd
    norm_num at hd
    convert hd using 1 <;> rfl
  · have hd := ((hasDerivAt_id (2*ε/3)).pow 2).sub (((hasDerivAt_id (2*ε/3)).pow 3).const_mul ε⁻¹)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] at hd
    have hv : (2 : ℝ)*(2*ε/3) - ε⁻¹*(3*(2*ε/3)^2) = 0 := by field_simp; ring
    rw [hv] at hd
    convert hd using 1 <;> rfl
  · have hd := ((hasDerivAt_id (0 : ℝ)).const_mul 2).sub (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3*ε⁻¹))
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] at hd
    norm_num at hd
    convert hd using 1 <;> rfl