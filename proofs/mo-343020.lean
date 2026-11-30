import OMAStatements.S_mo_343020

theorem OMA.solution : type_of% @OMA.S_mo_343020.main := by
  intro a b ha
  let r := Real.sqrt a
  have hr : r ^ 2 = a := Real.sq_sqrt ha
  have hd : r + 1 ≠ 0 := ne_of_gt (by linarith [Real.sqrt_nonneg a])
  refine ⟨fun x => r * x + b / (r + 1), (contDiff_const.mul contDiff_id).add contDiff_const, ?_⟩
  intro x
  calc
    r * (r * x + b / (r + 1)) + b / (r + 1) =
        r ^ 2 * x + (r + 1) * (b / (r + 1)) := by ring
    _ = a * x + b := by rw [hr, mul_div_cancel₀ b hd]
