import OMAStatements.S_mo_164805
import Mathlib

open OMA.S_mo_164805 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_164805.main := by
  intro Ω _ μ _ x y hx hy hxy
  have hsum : (fun ω => Real.exp (x ω) / (Real.exp (x ω) + Real.exp (y ω)) +
      Real.exp (y ω) / (Real.exp (x ω) + Real.exp (y ω))) = fun _ => (1 : ℝ) := by
    funext ω
    have h : Real.exp (x ω) + Real.exp (y ω) ≠ 0 := by positivity
    field_simp
  have hi := integral_add hx hy
  rw [hsum] at hi
  simp at hi
  linarith