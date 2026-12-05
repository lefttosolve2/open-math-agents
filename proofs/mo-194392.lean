import OMAStatements.S_mo_194392
import Mathlib

/-!
Expanding the square, the integral over a..b of (f - c) ^ 2 equals the integral of f ^ 2 minus
2 c times the integral of f plus c ^ 2 (b - a). Splitting each integral over 0..L at P, the
claimed identity becomes an identity between rational expressions in eight integrals, which is
checked by field_simp and ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hsq : ∀ f : ℝ → ℝ, Continuous f → ∀ a b c : ℝ,
      ∫ s in a..b, (f s - c) ^ 2 =
        (∫ s in a..b, f s ^ 2) - 2 * c * (∫ s in a..b, f s) + c ^ 2 * (b - a) := by
    intro f hf a b c
    have e : (fun s => (f s - c) ^ 2) = fun s => (f s ^ 2 - 2 * c * f s) + c ^ 2 := by
      funext s; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hin : ∀ a b : ℝ, OMA.S_mo_194392.inertia X Y a b =
      ((∫ s in a..b, X s ^ 2) - 2 * OMA.S_mo_194392.center X a b * (∫ s in a..b, X s)
        + OMA.S_mo_194392.center X a b ^ 2 * (b - a)) +
      ((∫ s in a..b, Y s ^ 2) - 2 * OMA.S_mo_194392.center Y a b * (∫ s in a..b, Y s)
        + OMA.S_mo_194392.center Y a b ^ 2 * (b - a)) := by
    intro a b
    unfold OMA.S_mo_194392.inertia
    rw [intervalIntegral.integral_add, hsq X hX, hsq Y hY]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have eX : ∫ s in (0 : ℝ)..L, X s = (∫ s in (0 : ℝ)..P, X s) + ∫ s in P..L, X s :=
    (intervalIntegral.integral_add_adjacent_intervals (hX.intervalIntegrable _ _)
      (hX.intervalIntegrable _ _)).symm
  have eY : ∫ s in (0 : ℝ)..L, Y s = (∫ s in (0 : ℝ)..P, Y s) + ∫ s in P..L, Y s :=
    (intervalIntegral.integral_add_adjacent_intervals (hY.intervalIntegrable _ _)
      (hY.intervalIntegrable _ _)).symm
  have eX2 : ∫ s in (0 : ℝ)..L, X s ^ 2 =
      (∫ s in (0 : ℝ)..P, X s ^ 2) + ∫ s in P..L, X s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals ((hX.pow 2).intervalIntegrable _ _)
      ((hX.pow 2).intervalIntegrable _ _)).symm
  have eY2 : ∫ s in (0 : ℝ)..L, Y s ^ 2 =
      (∫ s in (0 : ℝ)..P, Y s ^ 2) + ∫ s in P..L, Y s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals ((hY.pow 2).intervalIntegrable _ _)
      ((hY.pow 2).intervalIntegrable _ _)).symm
  have hP0 : P ≠ 0 := ne_of_gt hP
  have hLP : L - P ≠ 0 := sub_ne_zero.mpr (ne_of_gt hPL)
  have hL : L ≠ 0 := ne_of_gt (lt_trans hP hPL)
  rw [hin, hin, hin]
  simp only [OMA.S_mo_194392.center, sub_zero]
  rw [eX, eY, eX2, eY2]
  field_simp
  ring
