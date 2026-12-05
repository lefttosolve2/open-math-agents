import Mathlib
/-! # Holmgren's theorem on the boundary
https://mathoverflow.net/questions/424326

Counterexample on the open unit disk, observing the entire boundary circle during [1,2]. -/
namespace OMA.S_mo_424326
open Set
open scoped ContDiff
abbrev P := ℝ × ℝ × ℝ
noncomputable def dx (u : P → ℝ) (p : P) := deriv (fun x => u (x,p.2.1,p.2.2)) p.1
noncomputable def dy (u : P → ℝ) (p : P) := deriv (fun y => u (p.1,y,p.2.2)) p.2.1
noncomputable def dt (u : P → ℝ) (p : P) := deriv (fun t => u (p.1,p.2.1,t)) p.2.2
theorem main : ∃ u : P → ℝ, ContDiffOn ℝ ∞ u {p | p.1 < 2} ∧
    (∀ (x y t : ℝ), x^2+y^2 < 1 → t ∈ Ioo 0 4 →
      dt u (x,y,t) = dx (dx u) (x,y,t) + dy (dy u) (x,y,t)) ∧
    (∀ (x y t : ℝ), x^2+y^2 = 1 → t ∈ Icc 1 2 →
      u (x,y,t) = 0 ∧ dx u (x,y,t) = 0 ∧ dy u (x,y,t) = 0) ∧
    ∃ (x y t : ℝ), x^2+y^2 < 1 ∧ t ∈ Ioo 0 4 ∧ u (x,y,t) ≠ 0 := by sorry
end OMA.S_mo_424326
