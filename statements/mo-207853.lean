import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Adjoint of the wave operator in Sobolev spaces

Source: https://mathoverflow.net/questions/207853
Question by yess, proof by @siddsg7. Pedro Lauridsen Ribeiro's comments
point out the domain issue for L².

Fix a Hilbert Sobolev norm and operator domain first. The Lorentzian
contraction of gradients does not in general define a Hilbert norm.
For any dense realization the adjoint is the inverse Sobolev Riesz
map applied to the continuous extension of the transposed functional.
The norm bound below tests for precisely the adjoint domain.
In particular, the closure of compactly supported smooth tests in
Hᵏ is H₀ᵏ by definition. If this is proper then in full Hᵏ one gets
a relation: all weak answers differ by the orthogonal complement.
Either use the closure or specify a denser realization with boundary
conditions, which must enter the transpose calculation.

For an invariant test domain write A for the differential expression,
j for the inclusion into L², and G for the operator obtained from the
Sobolev form by integration by parts. For example, G = 1 - Δ in the
Riemannian H¹ metric and G = 1 - ρ⁻¹ ∑ ∂ᵢ(ρ ∂ᵢ) for the coordinate
H¹ product with density ρ. For Hᵏ sum the corresponding terms through
order k. With L² formal symmetry, the exact test for Sobolev symmetry
is AG = GA on tests. Thus polynomial choices G = P(A) commute.
Even then self-adjointness requires equality of domains.

Counterexamples on the compact four-torus, all coordinates mod 2π.
Pull back the flat metrics 2 dx dy + dz² + dw² and dx²+dy²+dz²+dw²
along the shear (x,y,z,w) ↦ (x,y+sin x,z,w). These are flat in the
displayed new coordinates, with volume density one. On smooth periodic
functions independent of z,w, the derivatives at fixed new coordinates
are X = ∂x - cos(x) ∂y and Y = ∂y. The operators are 2XY and X²+Y².
Use exactly the positive coordinate H¹ pairing in the question,
dividing out the harmless spectator volume (2π)². The explicit pairs
of trigonometric tests have strictly positive combined symmetry defect.
Thus even vanishing full curvature does not suffice for that pairing.
-/

namespace OMA.S_mo_207853
open Real LinearPMap

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Weak (T : H →ₗ.[ℝ] H) (v w : H) : Prop :=
  ∀ u : T.domain, inner ℝ w (u : H) = inner ℝ v (T u)

def DomainRule (T : H →ₗ.[ℝ] H) : Prop :=
  (∀ v : H, (∃ w, Weak T v w) ↔
    ∃ C : ℝ, ∀ u : T.domain, |inner ℝ v (T u)| ≤ C * ‖(u : H)‖) ∧
  (∀ v w z : H, Weak T v w → (Weak T v z ↔ z - w ∈ T.domainᗮ)) ∧
  ((∀ v w z : H, Weak T v w → Weak T v z → w = z) ↔ Dense (T.domain : Set H))

def Graph (T : H →ₗ.[ℝ] H) : Prop :=
  (∀ v : H, v ∈ T.adjoint.domain ↔
    ∃ C : ℝ, ∀ u : T.domain, |inner ℝ v (T u)| ≤ C * ‖(u : H)‖) ∧
  (∀ (v : H) (F : StrongDual ℝ H),
    (∀ u : T.domain, F u = inner ℝ v (T u)) ↔
    ∃ h : v ∈ T.adjoint.domain, T.adjoint ⟨v,h⟩ = (InnerProductSpace.toDual ℝ H).symm F) ∧
  (IsSelfAdjoint T ↔ T.IsFormalAdjoint T ∧ T.adjoint.domain = T.domain)

def OnTests (T : H →ₗ.[ℝ] H) (j : H →ₗ[ℝ] E)
    (A G : T.domain →ₗ[ℝ] T.domain) : Prop :=
  (∀ v w : H, (∃ h : v ∈ T.adjoint.domain, T.adjoint ⟨v,h⟩ = w) ↔
    ∀ u : T.domain, inner ℝ (j w) (j (G u)) = inner ℝ (j v) (j (G (A u)))) ∧
  (T.IsFormalAdjoint T ↔ ∀ u, A (G u) = G (A u))

def Rule : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H), DomainRule T ∧ (Dense (T.domain : Set H) → Graph T ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (j : H →ₗ[ℝ] E),
      Function.Injective j → ∀ (A G : T.domain →ₗ[ℝ] T.domain),
        (∀ u, T u = (A u : H)) →
        (∀ v : H, ∀ u : T.domain, inner ℝ v (u : H) = inner ℝ (j v) (j (G u))) →
        (∀ u w : T.domain, inner ℝ (j (A u)) (j w) = inner ℝ (j u) (j (A w))) →
        OnTests T j A G)

abbrev Test := ℝ → ℝ → ℝ

noncomputable def dx (f : Test) : Test := fun x y => deriv (fun t => f t y) x
noncomputable def dy (f : Test) : Test := fun x y => deriv (f x) y
noncomputable def X (f : Test) : Test := fun x y => dx f x y - cos x * dy f x y
noncomputable def wave (f : Test) : Test := fun x y => 2 * X (dy f) x y
noncomputable def lap (f : Test) : Test := fun x y => X (X f) x y + dy (dy f) x y

noncomputable def energy (f g : Test) : Test :=
  fun x y => f x y * g x y + dx f x y * dx g x y + dy f x y * dy g x y

noncomputable def defect (L : Test → Test) (f g : Test) : Test :=
  fun x y => energy (L f) g x y - energy f (L g) x y

noncomputable def total (L : Test → Test) (f g u v : Test) : ℝ :=
  ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, defect L f g x y + defect L u v x y

def FlatExamples : Prop :=
  let f : Test := fun _ y => cos y
  let u : Test := fun _ y => sin y
  0 < total wave f (fun x y => cos x * cos y) u (fun x y => cos x * sin y) ∧
  0 < total lap f (fun x y => -(sin x * sin y)) u (fun x y => sin x * cos y)


noncomputable def pair (f g : Test) : ℝ :=
  ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, energy f g x y

def SmoothPeriodic (f : Test) : Prop :=
  ContDiff ℝ ⊤ f.uncurry ∧
  ∀ x y, f (x + 2*π) y = f x y ∧ f x (y + 2*π) = f x y

def Fails (L : Test → Test) : Prop :=
  ∃ f g : Test, SmoothPeriodic f ∧ SmoothPeriodic g ∧ pair (L f) g ≠ pair f (L g)

def Claim : Prop := Rule ∧ FlatExamples ∧ Fails wave ∧ Fails lap

theorem main : Claim := by
  sorry
end OMA.S_mo_207853
