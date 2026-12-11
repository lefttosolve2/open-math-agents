import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hf : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t)))
      (1 / (1 - Real.exp (-t))) := by
    simpa only [← mul_neg, Real.exp_nat_mul, one_div] using
      hasSum_geometric_of_lt_one (Real.exp_nonneg (-t)) hlt
  have hfactor : Real.exp (t / 2) * (1 - Real.exp (-t)) =
      Real.exp (t / 2) - Real.exp (-(t / 2)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have hratio : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [← hfactor, div_mul_eq_div_div,
      div_self (Real.exp_pos (t / 2)).ne', one_div]
  refine ⟨hf, hratio, ?_⟩
  rw [Real.sinh_eq]
  convert hratio using 2
  ring
