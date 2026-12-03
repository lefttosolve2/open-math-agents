import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Maximum Principles in Parabolic PDE with Neumann Condition

Source: https://mathoverflow.net/questions/341772

For the displayed reaction-diffusion equation, the comparison principle is stated for
classical subsolutions and supersolutions. It also allows a Dirichlet part of the boundary,
with comparison there imposed by an inequality between their traces. The homogeneous
Neumann problem has at most one classical solution, and any such solution is bounded
on the whole cylinder. For positive initial data bounded above by $M$, the solution
lies between zero and $M e^{Ct}$, where $|c| \le C$.

A solution is continuous up to the initial time and spatial boundary. Its time derivative
and its continuous second spatial derivatives are required in the open cylinder. The
normal derivative at a boundary point is read along an inward ray, with the sign
reversed. The gradient of any local $C^1$ defining function gives an outward normal.
Its length has no effect on the homogeneous condition.
-/

namespace OMA.S_mo_341772

open Set
open scoped Laplacian Gradient

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A local defining function is negative on the domain side of the boundary. -/
def LocalDefiningFunction {n : ℕ} (Ω : Set (Space n)) (x : Space n)
    (g : Space n → ℝ) : Prop :=
  (∃ U : Set (Space n), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 g U ∧
    (∀ y ∈ U, g y < 0 ↔ y ∈ Ω) ∧ (∀ y ∈ U, y ∈ frontier Ω → g y = 0)) ∧
    (∇ g x) ≠ 0

def HasC1Boundary {n : ℕ} (Ω : Set (Space n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ g : Space n → ℝ, LocalDefiningFunction Ω x g

def ClassicalOn {n : ℕ} (T : ℝ) (Ω : Set (Space n)) (u : ℝ → Space n → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Space n => u p.1 p.2) (Ico 0 T ×ˢ closure Ω) ∧
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s => u s x) t ∧ ContDiffAt ℝ 2 (u t) x

noncomputable def parabolicOperator {n : ℕ} (D : ℝ) (c u : ℝ → Space n → ℝ)
    (t : ℝ) (x : Space n) : ℝ :=
  deriv (fun s => u s x) t - D * (Δ (u t)) x - c t x * u t x

/-- The sign convention uses differentiation along the inward normal. -/
def InwardDerivative {n : ℕ} (u : Space n → ℝ) (x : Space n) (g : Space n → ℝ)
    (a : ℝ) : Prop :=
  HasDerivWithinAt (fun s : ℝ => u (x + s • (-(∇ g x)))) a (Ici 0) 0

def Solves {n : ℕ} (T D : ℝ) (Ω : Set (Space n))
    (c : ℝ → Space n → ℝ) (ρ : Space n → ℝ) (u : ℝ → Space n → ℝ) : Prop :=
  ClassicalOn T Ω u ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, parabolicOperator D c u t x = 0) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ∀ g, LocalDefiningFunction Ω x g →
    InwardDerivative (u t) x g 0) ∧
  (∀ x ∈ Ω, u 0 x = ρ x)

theorem main : ∀ (n : ℕ) (Ω : Set (Space n)) (T D C : ℝ)
    (c : ℝ → Space n → ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → HasC1Boundary Ω → 0 < T → 0 < D → 0 ≤ C →
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C) →
    (∀ (Γ : Set (Space n)) (u v : ℝ → Space n → ℝ),
      Γ ⊆ frontier Ω →
      ClassicalOn T Ω u → ClassicalOn T Ω v →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        parabolicOperator D c u t x ≤ parabolicOperator D c v t x) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
        ∃ a b : ℝ, b ≤ a ∧ InwardDerivative (u t) x g a ∧
          InwardDerivative (v t) x g b) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, u t x ≤ v t x) →
      (∀ x ∈ Ω, u 0 x ≤ v 0 x) →
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x) ∧
    (∀ (ρ : Space n → ℝ), (∀ x ∈ Ω, 0 < ρ x) →
      (∀ (u v : ℝ → Space n → ℝ), Solves T D Ω c ρ u → Solves T D Ω c ρ v →
        ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x = v t x) ∧
      (∀ u : ℝ → Space n → ℝ, Solves T D Ω c ρ u →
        (∀ M : ℝ, 0 ≤ M → (∀ x ∈ Ω, ρ x ≤ M) →
          ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x ∧ u t x ≤ M * Real.exp (C * t)) ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, |u t x| ≤ B))) := by
  sorry

end OMA.S_mo_341772
