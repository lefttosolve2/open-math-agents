import OMAStatements.S_mo_267261

open OMA.S_mo_267261


namespace OMA.S_mo_267261

private lemma geom_closed_form (t : ℝ) (ht : 0 < t) :
    1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
  have hx : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hy : Real.exp (-(t / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hab : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbpos : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have hblt : Real.exp (-(t / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have halt : 1 < Real.exp (t / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1 : 1 - Real.exp (-(t / 2)) ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (Real.exp (-(t / 2)))]
  have h2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    linarith
  rw [hexp]
  field_simp [h1, h2]
  nlinarith [hab]

end OMA.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  constructor
  · have hlt : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hlt
    convert hgeom using 1
    · ext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    · rw [one_div]
  · constructor
    · exact geom_closed_form t ht
    · rw [geom_closed_form t ht, Real.sinh_eq]
      congr 1
      ring
