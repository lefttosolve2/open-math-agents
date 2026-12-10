import OMAReductions.R_DiophantineTuple_rational_7_tuple_R1

theorem OMA.solution : OMA.R_DiophantineTuple_rational_7_tuple_R1.H2 := by
  intro d m u hd hm huv hsep hinj pairs
  have D : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have M : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  refine ⟨(m : ℚ) / d ^ 2, fun i => ((u i : ℚ) ^ 2 - d ^ 2) / m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero M (pow_ne_zero _ D)
  · intro i
    exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast huv i)) M
  · intro i eqn
    apply hsep i
    have h : (d : ℚ) ^ 2 * ((u i : ℚ) ^ 2 - d ^ 2) = m ^ 2 := by
      field_simp [D, M] at eqn
      linear_combination eqn
    exact_mod_cast h
  · intro i j hij eqn
    apply hinj i j hij
    have h : (u i : ℚ) ^ 2 = (u j : ℚ) ^ 2 := by
      field_simp [M] at eqn
      linarith
    exact_mod_cast h
  · intro i
    refine ⟨(u i : ℚ) / d, ?_⟩
    field_simp [D, M]
    <;> ring
  · intro i j hij
    obtain ⟨z, hz⟩ := pairs i j hij
    have h : ((u i : ℚ) ^ 2 - d ^ 2) * ((u j : ℚ) ^ 2 - d ^ 2) + m ^ 2 = z ^ 2 := by
      exact_mod_cast hz
    refine ⟨(z : ℚ) / m, ?_⟩
    field_simp [M]
    <;> linear_combination h

