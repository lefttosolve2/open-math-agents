import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hgeom : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    have h := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hfun : (fun n : ℕ => (Real.exp (-t)) ^ n) = fun n : ℕ => Real.exp (-((n : ℝ) * t)) := by
      ext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hfun, ← one_div] at h
    exact h
  have hmul : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hne1 : 1 - Real.exp (-t) ≠ 0 := by
    have := Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)
    linarith
  have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    have : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hpart2 : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hne1 hne2]
    linarith
  refine ⟨hgeom, hpart2, ?_⟩
  rw [hpart2, Real.sinh_eq]
  congr 1
  ring
