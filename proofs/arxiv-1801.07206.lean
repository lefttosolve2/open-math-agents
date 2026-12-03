import OMAStatements.S_arxiv_1801_07206
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L _ lam k w q D E α hcont hderiv hineq
  have h1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have hcs_abs : |inner ℝ k (w t)| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm k (w t)
    have hprod : q t * inner ℝ k (w t) ≤ |q t| * (‖k‖ * ‖w t‖) := by
      calc q t * inner ℝ k (w t) ≤ |q t * inner ℝ k (w t)| := le_abs_self _
        _ = |q t| * |inner ℝ k (w t)| := abs_mul _ _
        _ ≤ |q t| * (‖k‖ * ‖w t‖) := mul_le_mul_of_nonneg_left hcs_abs (abs_nonneg _)
    have hsq : 0 ≤ (|q t| - ‖k‖ * ‖w t‖) ^ 2 := sq_nonneg _
    have hquad : |q t| * (‖k‖ * ‖w t‖) ≤ (q t) ^ 2 / 2 + ‖k‖ ^ 2 / 2 * E t := by
      have habs2 : |q t| ^ 2 = (q t) ^ 2 := sq_abs (q t)
      have : 0 ≤ (q t) ^ 2 - 2 * (|q t| * (‖k‖ * ‖w t‖)) + ‖k‖ ^ 2 * E t := by
        calc 0 ≤ (|q t| - ‖k‖ * ‖w t‖) ^ 2 := hsq
          _ = |q t| ^ 2 - 2 * (|q t| * (‖k‖ * ‖w t‖)) + ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by ring
          _ = (q t) ^ 2 - 2 * (|q t| * (‖k‖ * ‖w t‖)) + ‖k‖ ^ 2 * E t := by rw [habs2]
      linarith
    have hstep := hineq t ht
    dsimp only [α]
    linarith
  refine ⟨h1, ?_⟩
  intro t ht
  let g : ℝ → ℝ := fun s => E s * Real.exp (2 * α * s)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hcont.mul ((continuous_const.mul continuous_id).rexp.continuousOn)
  have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt g ((D s + 2 * α * E s) * Real.exp (2 * α * s)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hd1 : HasDerivAt E (D s) s := hderiv s hs
    have hd2 : HasDerivAt (fun x => Real.exp (2 * α * x)) (Real.exp (2 * α * s) * (2 * α)) s := by
      have hlin : HasDerivAt (fun x => 2 * α * x) (2 * α) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * α)
      exact hlin.exp
    have hd := hd1.mul hd2
    have heq : D s * Real.exp (2 * α * s) + E s * (Real.exp (2 * α * s) * (2 * α)) =
        (D s + 2 * α * E s) * Real.exp (2 * α * s) := by ring
    rwa [heq] at hd
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont ?_ ?_
    · intro s hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s hs).deriv]
      rw [interior_Ici] at hs
      have hds : D s + 2 * α * E s ≤ 0 := by linarith [h1 s hs]
      exact mul_nonpos_of_nonpos_of_nonneg hds (Real.exp_pos _).le
  have hle : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hle
  have hpos : 0 < Real.exp (-2 * α * t) := Real.exp_pos _
  calc E t = (E t * Real.exp (2 * α * t)) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have : 2 * α * t + -2 * α * t = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) := mul_le_mul_of_nonneg_right hle hpos.le
