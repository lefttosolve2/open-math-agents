import OMAStatements.S_mo_343020

theorem OMA.solution : type_of% @OMA.S_mo_343020.main := by
  intro a b ha
  refine ⟨fun x => Real.sqrt a * x + b / (Real.sqrt a + 1), by fun_prop, ?_⟩
  intro x
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have hpos : 0 < Real.sqrt a + 1 := by positivity
  have h2 : (Real.sqrt a + 1) * (b / (Real.sqrt a + 1)) = b := mul_div_cancel₀ b (ne_of_gt hpos)
  show Real.sqrt a * (Real.sqrt a * x + b / (Real.sqrt a + 1)) + b / (Real.sqrt a + 1) = a * x + b
  linear_combination x * hs + h2
