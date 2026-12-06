import OMAStatements.S_mo_134290
import Mathlib

/-!
# Proof of MO 134290: Gluing of the cubic piece of Hofstadter's continuous extension

From `a = (9 - √89) / 4` we get `2 * a ^ 2 - 9 * a - 1 = 0` and `-1/4 < a < 0`. This verifies
`p 1 = 1`, `p 2 = 1`, `p 3 = 2`, the chain-rule derivative identity at `3`, and `0 < p x` for
all `x ≤ 3` via `p x = 1 + (x - 1) * (x - 2) * (a * x + 1 / 2 - 3 * a)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have ha_sq : 2 * a ^ 2 - 9 * a - 1 = 0 := by
    have h4 : 4 * a - 9 = -Real.sqrt 89 := by linarith
    have hsq : (4 * a - 9) ^ 2 = (-Real.sqrt 89) ^ 2 := congrArg (· ^ 2) h4
    rw [neg_sq, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have ha_neg : a < 0 := by
    have h9 : (9 : ℝ) < Real.sqrt 89 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have ha_lb : -1 / 4 < a := by
    have h10 : Real.sqrt 89 < 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hp1 : p 1 = 1 := by rw [hp]; ring
  have hp2 : p 2 = 1 := by rw [hp]; ring
  have hp3 : p 3 = 2 := by rw [hp]; ring
  have hderiv : ∀ x : ℝ, deriv p x = 3 * a * x ^ 2 + 2 * (1 / 2 - 6 * a) * x + (11 * a - 3 / 2) := by
    intro x
    have hp_fn : p = fun y => a * y ^ 3 + (1 / 2 - 6 * a) * y ^ 2 + (11 * a - 3 / 2) * y + 2 - 6 * a :=
      funext hp
    rw [hp_fn]
    have hd3 : HasDerivAt (fun y : ℝ => a * y ^ 3) (a * (3 * x ^ 2)) x :=
      ((hasDerivAt_pow 3 x).const_mul a).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 - 6 * a) * y ^ 2) ((1 / 2 - 6 * a) * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun y : ℝ => (11 * a - 3 / 2) * y) (11 * a - 3 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (11 * a - 3 / 2)
    have hd := (((hd3.add hd2).add hd1).add_const (2 : ℝ)).sub_const (6 * a)
    have hd' : HasDerivAt p (a * (3 * x ^ 2) + (1 / 2 - 6 * a) * (2 * x) + (11 * a - 3 / 2)) x :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp; rw [hp])
    rw [← hp_fn, hd'.deriv]
    ring
  refine ⟨hp1, hp2, ?_, ?_, ?_⟩
  · rw [hp1, hp2, hp3]
    norm_num only
    rw [hp2]
    norm_num
  · rw [hp1, hp2]
    norm_num only
    rw [hderiv 3, hderiv 2, hderiv 1]
    linear_combination -(1 / 2) * ha_sq
  · intro x hx
    have hfac : p x = 1 + (x - 1) * (x - 2) * (a * x + (1 / 2 - 3 * a)) := by
      rw [hp]; ring
    rw [hfac]
    have hlin : 1 / 2 ≤ a * x + (1 / 2 - 3 * a) := by nlinarith
    rcases le_or_gt x 1 with h1 | h1
    · have hprod : 0 ≤ (x - 1) * (x - 2) := by nlinarith
      nlinarith
    · rcases le_or_gt 2 x with h2 | h2
      · have hprod : 0 ≤ (x - 1) * (x - 2) := by nlinarith
        nlinarith
      · have hlin_ub : a * x + (1 / 2 - 3 * a) < 1 := by nlinarith
        have hlin_pos : 0 < a * x + (1 / 2 - 3 * a) := by linarith
        have hbox : (x - 1) * (2 - x) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (x - 3 / 2)]
        have hbox_nn : 0 ≤ (x - 1) * (2 - x) := by nlinarith
        nlinarith
