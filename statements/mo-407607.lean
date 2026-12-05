import Mathlib

/-! # Solving second order hyperbolic pdes arising from combinatorics
https://mathoverflow.net/questions/407607 -/
namespace OMA.S_mo_407607

abbrev Plane := ℝ × ℝ
def X : Plane := (1,0)
def T : Plane := (0,1)
noncomputable def D (v : Plane) (u : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ u p v

open scoped ContDiff

theorem main :  ∀ a b c d f g : ℝ → ℝ,
    ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ c → ContDiff ℝ ∞ d →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∃ (U : Set Plane) (u : Plane → ℝ), IsOpen U ∧ (∀ x : ℝ, (x, (0:ℝ)) ∈ U) ∧
      ContDiffOn ℝ 2 u U ∧
      (∀ p ∈ U, D T (D T u) p - a p.1 * D T u p =
        D X (D X u) p + b p.1 * D X u p + c p.1 * u p + d p.1) ∧
      (∀ x, u (x,0) = f x ∧ D T u (x,0) = g x) ∧
      (∀ x, AnalyticAt ℝ (fun t => u (x,t)) 0) := by sorry
end OMA.S_mo_407607
