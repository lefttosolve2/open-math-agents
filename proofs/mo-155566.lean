import OMAStatements.S_mo_155566
open MeasureTheory Set Real OMA.S_mo_155566
theorem ax (b z : ℝ) (hb : 0 < b) (m : Bool) : axial b z m = √(π / b) := by
  let f := fun s : ℝ => exp (-b * (s - z) ^ 2)
  have hf : Integrable f := (integrable_exp_neg_mul_sq hb).comp_sub_right z
  have hall : (∫ s, f s) = √(π / b) := by
    simpa [f] using (integral_sub_right_eq_self (fun x : ℝ => exp (-b * x ^ 2)) z).trans (integral_gaussian b)
  cases m with
  | false => exact hall
  | true =>
    change (∫ s in Ioi (0 : ℝ), f s + f (-s)) = _
    rw [integral_add hf.integrableOn hf.comp_neg.integrableOn]
    have h : (∫ s in Ioi (0 : ℝ), f (-s)) = ∫ s in Iic 0, f s := by
      simp
    rw [h]
    simpa using (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf).trans hall
theorem OMA.solution : type_of% @OMA.S_mo_155566.main := by
  intro J L D R d z hJ hL hD hR hd hz m
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [ax _ _ (by have : 0 < t := ht; positivity) m]
