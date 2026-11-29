import OMAStatements.S_mo_132269

open OMA.S_mo_132269

theorem OMA.solution : type_of% @OMA.S_mo_132269.main := by
  intro j
  induction j with
  | zero =>
    have h1 : Real.Gamma (5/4) = (1/4 : ℝ)*Real.Gamma (1/4) := by
      convert Real.Gamma_add_one (s := (1/4 : ℝ)) (by norm_num) using 1 <;> norm_num
    have h2 : Real.Gamma (9/4) = (5/4 : ℝ)*Real.Gamma (5/4) := by
      convert Real.Gamma_add_one (s := (5/4 : ℝ)) (by norm_num) using 1 <;> norm_num
    norm_num [gammaTerm, hyperTerm, Real.Gamma_one, h2, h1] <;> ring
  | succ j ih =>
    have hg : 0 < Real.Gamma ((j : ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
    have hnum : Real.Gamma (((j : ℝ)+1)+9/4) =
        ((j : ℝ)+9/4) * Real.Gamma ((j : ℝ)+9/4) := by
      rw [show ((j : ℝ)+1)+9/4 = ((j : ℝ)+9/4)+1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hden : Real.Gamma (((j : ℝ)+1)+1) = ((j : ℝ)+1)*Real.Gamma ((j : ℝ)+1) :=
      Real.Gamma_add_one (by positivity)
    calc
      gammaTerm (j+1) = gammaTerm j * (-(((j : ℝ)+1)*(j+9/4))/((j+2)^2)) := by
        simp only [gammaTerm, Nat.cast_succ]
        rw [hnum, hden, pow_succ (-1 : ℝ) (j+1)]
        field_simp (disch := positivity)
        ring
      _ = _ := by rw [ih, hyperTerm]; ring