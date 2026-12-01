import Mathlib

/-! Does any non-Hausdorff manifold admit a metric tensor of signature $(p,q)$?
https://mathoverflow.net/questions/267820 -/
namespace OMA.S_mo_267820
open Topology Set

/-- Glue the two positive rays using `y = x²`. -/
def GlueRel (a b : Bool × ℝ) : Prop :=
  a = b ∨ (0 < a.2 ∧ 0 < b.2 ∧
    (if a.1 then a.2 else a.2 ^ 2) = (if b.1 then b.2 else b.2 ^ 2))

abbrev M := Quot GlueRel

def chartInv (b : Bool) (x : ℝ) : M := Quot.mk _ (b, x)

/-- In a one-dimensional atlas a continuous symmetric tensor has one
coefficient per chart. Its signature fixes the sign, and its change of
coordinates is pullback by the square of the transition derivative.
We rule out even continuous metrics, hence in particular smooth ones. -/
def HasMetric (s : ℝ) : Prop := ∃ g₁ g₂ : ℝ → ℝ,
  Continuous g₁ ∧ Continuous g₂ ∧
  (∀ x, 0 < s * g₁ x) ∧ (∀ x, 0 < s * g₂ x) ∧
  ∀ x > 0, g₁ x = (deriv (fun t : ℝ => t ^ 2) x) ^ 2 * g₂ (x ^ 2)

/-- A smooth atlas (given by inverse coordinate maps and both smooth
transitions) on a non-Hausdorff space admitting neither signature. -/
theorem main :
    ∃ (_ : TopologicalSpace M),
      IsOpenEmbedding (chartInv false) ∧ IsOpenEmbedding (chartInv true) ∧
      range (chartInv false) ∪ range (chartInv true) = univ ∧
      (∀ x y, chartInv false x = chartInv true y ↔ 0 < x ∧ y = x ^ 2) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => x ^ 2) (Ioi 0) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) ∧
      ¬ T2Space M ∧ ¬ HasMetric 1 ∧ ¬ HasMetric (-1) := by sorry
end OMA.S_mo_267820
