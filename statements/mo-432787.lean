import Mathlib
/-! # Analytic continuation in the Hardy class across the boundary
https://mathoverflow.net/questions/432787 -/
namespace OMA.S_mo_432787
open Complex Set MeasureTheory
/-- Vertical-line L¹ mass, the Hardy integral for a vertical half-plane or strip. -/
noncomputable def mass (g : ℂ → ℂ) (x : ℝ) := ∫ y : ℝ, ‖g (x + y * I)‖
def U : Set ℂ := {z | 0 < z.re}
def D : Set ℂ := {z | -1 < z.re ∧ z.re < 0}
/-- Counterexample for p=1 with entire common continuation and ordinary (hence
nontangential) traces on the entire common boundary, the imaginary axis. -/
theorem main : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    IsOpen U ∧ IsConnected U ∧ IsOpen D ∧ IsConnected D ∧
    frontier U ∩ frontier D = {z : ℂ | z.re = 0} ∧
    (∀ x : ℝ, Integrable (fun y : ℝ => ‖g (x + y * I)‖)) ∧
    (∃ C : ℝ, ∀ x ∈ Ioo (-1 : ℝ) 0, mass g x ≤ C) ∧
    ¬ (∃ C : ℝ, ∀ x > (0 : ℝ), mass g x ≤ C) := by sorry
end OMA.S_mo_432787
