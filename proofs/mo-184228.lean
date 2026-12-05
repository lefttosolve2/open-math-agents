import OMAStatements.S_mo_184228
open OMA.S_mo_184228

theorem OMA.solution : type_of% @OMA.S_mo_184228.main := by
  have hcost (t x y : ℝ) (ht : 0 < t) :
      cost t x y = (x - y)^2 + t * Real.log (2 * Real.pi * t) := by
    have hp : 0 < 2 * Real.pi * t := by positivity
    have hs : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.2 hp
    have hlog :
        Real.log (2 * Real.pi * t) =
          Real.log (Real.sqrt (2 * Real.pi * t)) +
            Real.log (Real.sqrt (2 * Real.pi * t)) := by
      rw [← Real.log_mul (ne_of_gt hs) (ne_of_gt hs),
        Real.mul_self_sqrt (le_of_lt hp)]
    rw [cost, heat, Real.log_div (Real.exp_ne_zero _) (ne_of_gt hs),
      Real.log_exp, hlog]
    field_simp [ne_of_gt ht] <;> ring
  refine ⟨hcost, ?_⟩
  intro t ht C
  let a : ℝ := t * Real.log (2 * Real.pi * t) + C
  have hbound : a < 2 * (|a| + 1)^2 := by
    nlinarith only [le_abs_self a, abs_nonneg a, sq_nonneg (|a|)]
  refine ⟨0, |a| + 1, 2 * (|a| + 1), ?_⟩
  simp only [hcost, ht]
  dsimp only [a] at hbound ⊢
  nlinarith only [hbound]
