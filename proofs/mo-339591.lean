import OMAStatements.S_mo_339591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  have hQ : ∀ x : ℝ, OMA.S_mo_339591.Q x x x = 0 := fun x => by
    unfold OMA.S_mo_339591.Q; ring
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t ht0 ht
  have hpos : 0 < a₀ - 4 * t := by linarith
  have ha : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-4) t := by
    have h := ((hasDerivAt_id' t).const_mul (4:ℝ)).const_sub a₀
    exact h.congr_deriv (by norm_num)
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · exact ha.congr_deriv (by norm_num)
  · simp only [hQ, neg_zero]
    exact hasDerivAt_const t _
  · have h : HasDerivAt (fun s : ℝ => 2 / (a₀ - 4 * s))
        ((0 * (a₀ - 4 * t) - 2 * (-4)) / (a₀ - 4 * t) ^ 2) t :=
      (hasDerivAt_const t (2:ℝ)).div ha hpos.ne'
    refine h.congr_deriv ?_
    simp only [hQ]
    field_simp
    ring
  · intro _
    show 2 / a₀ < 2 / (a₀ - 4 * t)
    exact div_lt_div_of_pos_left (by norm_num) hpos (by linarith)
