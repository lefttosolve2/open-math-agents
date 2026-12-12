import Mathlib

/-!
# Distributional versus weak solutions

Source: https://mathoverflow.net/questions/366411/
Credit: @treybeathard-jpg

There is no single weak formulation specified in the question. For the family
−(Φ(u))″ = 0 on the line we compare two common choices. We only form the
nonlinearity pointwise on functions and require its local integrability.
The first weak formulation uses a locally integrable flux g = (Φ(u))′
and asks that its divergence vanish. The second also requires the unknown
to be locally H¹, as in a Sobolev formulation. On the line we use the
continuous representative, characterized by integration of its locally
square-integrable derivative. The loss in the converse occurs even for
a continuous unknown and a smooth polynomial Φ.
-/

namespace OMA.S_mo_366411
open MeasureTheory Set Filter
open scoped ContDiff Topology

def Test (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def Distributional (Φ u : ℝ → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable (Φ ∘ u) volume ∧
  ∀ φ, Test φ → ∫ x, Φ (u x) * deriv (deriv φ) x = 0

def FluxWeak (Φ u : ℝ → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable (Φ ∘ u) volume ∧
  ∃ g : ℝ → ℝ, LocallyIntegrable g volume ∧
    ∀ φ, Test φ →
      (∫ x, Φ (u x) * deriv φ x) = -(∫ x, g x * φ x) ∧
      (∫ x, g x * deriv φ x) = 0

def LocalH1 (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ ∃ g : ℝ → ℝ, ∀ a b : ℝ, a ≤ b →
    MemLp g 2 (volume.restrict (Icc a b)) ∧
    ∀ t ∈ Icc a b, u t - u a = ∫ x in a..t, g x

def SobolevWeak (Φ u : ℝ → ℝ) : Prop :=
  LocalH1 u ∧ FluxWeak Φ u

theorem main :
    (∀ Φ u : ℝ → ℝ, Distributional Φ u ↔ FluxWeak Φ u) ∧
    (∀ Φ u : ℝ → ℝ, SobolevWeak Φ u → Distributional Φ u) ∧
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x, (u x) ^ 3 = x) ∧
      Distributional (fun y => y ^ 3) u ∧ ¬ SobolevWeak (fun y => y ^ 3) u := by
  sorry

end OMA.S_mo_366411
