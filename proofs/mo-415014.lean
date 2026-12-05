import OMAStatements.S_mo_415014

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v-b*u, Polynomial.X, Polynomial.X, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b t
    simp only [Polynomial.eval_X, mul_one]
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  · intro a b s
    simp only [Polynomial.eval_X, mul_one]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · intro a b; ring
  · intro a b u v hab huv h
    simp only at h
    rcases hab with ha | hb
    · refine ⟨u / a, ?_, by field_simp, ?_⟩
      · intro hc
        have hu : u = 0 := by
          rcases div_eq_zero_iff.mp hc with h1 | h1
          · exact h1
          · exact absurd h1 ha
        subst hu
        have : a * v = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h2 | h2
        · exact ha h2
        · rcases huv with h3 | h3 <;> simp_all
      · field_simp; linear_combination h
    · refine ⟨v / b, ?_, ?_, by field_simp⟩
      · intro hc
        have hv : v = 0 := by
          rcases div_eq_zero_iff.mp hc with h1 | h1
          · exact h1
          · exact absurd h1 hb
        subst hv
        have : b * u = 0 := by linear_combination -h
        rcases mul_eq_zero.mp this with h2 | h2
        · exact hb h2
        · rcases huv with h3 | h3 <;> simp_all
      · field_simp; linear_combination -h
  · intro R x t p _
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.span_mono (by simp)
  · intro u v; ring
