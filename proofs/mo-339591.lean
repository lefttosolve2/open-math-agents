import OMAStatements.S_mo_339591
import Mathlib

/-! Take `a t = a₀ - 4 t` and `b` constant equal to `2 / a₀`. Since `Q x x x = 0`, the constant `b`
solves its equation, and `2 / a` has derivative `8 / a²`, which is the stated right-hand side. -/

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha
  have hQ : ∀ x : ℝ, OMA.S_mo_339591.Q x x x = 0 := by
    intro x
    unfold OMA.S_mo_339591.Q
    ring
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t _ ht
  have hpos : 0 < a₀ - 4 * t := by linarith
  have hd : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-2 * 2) t := by
    have h : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-4) t :=
      (hasDerivAt_const_mul (4 : ℝ)).const_sub a₀
    exact h.congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun _ : ℝ => 2 / a₀)
      (-OMA.S_mo_339591.Q (2 / a₀) (2 / a₀) (2 / a₀)) t := by
    rw [hQ, neg_zero]
    exact hasDerivAt_const (x := t) (c := 2 / a₀)
  have h4 : HasDerivAt (fun s : ℝ => 2 / (a₀ - 4 * s))
      (-OMA.S_mo_339591.Q (2 / (a₀ - 4 * t)) (2 / (a₀ - 4 * t)) (2 / (a₀ - 4 * t))
        + 2 * (2 / (a₀ - 4 * t)) ^ 2) t := by
    have h : HasDerivAt (fun s : ℝ => 2 / (a₀ - 4 * s))
        ((0 * (a₀ - 4 * t) - 2 * (-2 * 2)) / (a₀ - 4 * t) ^ 2) t :=
      (hasDerivAt_const (x := t) (c := (2 : ℝ))).fun_div hd hpos.ne'
    refine h.congr_deriv ?_
    rw [hQ, div_pow]
    ring
  have h5 : 0 < t → 2 / a₀ < 2 / (a₀ - 4 * t) := fun h =>
    (div_lt_div_iff₀ ha hpos).mpr (by linarith)
  exact ⟨hpos, hd, h3, h4, h5⟩
