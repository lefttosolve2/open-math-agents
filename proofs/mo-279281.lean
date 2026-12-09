import OMAStatements.S_mo_279281

/-! Counterexample to jaredwilder's proposed statement in PR #111396.
Source: https://mathoverflow.net/questions/279281
Proof credit: @thomasharvey94 -/

open MeasureTheory OMA.S_mo_279281

private theorem phi_strict : StrictMono Phi := by
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2)
  have hf : Integrable f := by
    convert integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num) using 1 <;>
      first | rfl | (funext u; dsimp [f]; congr 1; ring)
  intro a b hab
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (∫ u in Set.Iic a, f u) < ∫ u in Set.Iic b, f u
  rw [← sub_pos, intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  exact intervalIntegral.intervalIntegral_pos_of_pos hf.intervalIntegrable (fun u => Real.exp_pos _) hab

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279281.main) := by
  intro claimed
  have negAt (x : ℝ) : g 1 (-1) x < 0 := by
    simpa [g] using sub_neg.mpr (phi_strict (show -x + (-1) < -x by linarith))
  obtain ⟨x, y, _, hx, _⟩ := (claimed 1 (-1) (by norm_num) (by norm_num)).2.2 (negAt _)
  exact (negAt x).ne hx
