import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Poisson's equation in a domain with a shrinking hole

Source: https://mathoverflow.net/questions/499024
Author: Cauchy's Sequence (11 August 2025).
Formalization credit: @momiji555 (Codex, gpt-6.1-sol).

The full source asks for convergence to |Omega| / Cap(omega), not merely for
subsequential convergence to an unspecified constant. We use the variational
formulation displayed in the question. Functions are extended by zero through
the hole and convergence is in L2(Omega), the topology used in the posted
answer and the author's discussion. No star-shapedness assumption from that
partial answer is imposed.

Smooth bounded open sets are encoded by smooth defining functions with nonzero
gradient on their boundaries. The open sets need not be balls or convex.
As in the question, a family of solutions is given; existence is not added to
the claim. In particular no connectedness condition absent from the source is
inserted. All sufficiently small positive scales are considered, with the
closed scaled hole contained in Omega.

The H1 predicate below spells out the weak-gradient definition on an open set.
The available Mathlib Sobolev definition concerns global Bessel-potential
spaces, so it is not substituted for this bounded-domain space. Test functions
for the variational equation range over H1(Omega) and vanish on the hole only;
this imposes the inner Dirichlet and natural outer Neumann conditions.

Capacity is the unnormalized Newtonian variational capacity, with energy
integral |gradient phi|^2 and no factor 1/2. Thus a unit ball in dimension N has
capacity N*(N-2) times its volume. For concentric balls of outer radius R, the
predicted constant is R^N/(N*(N-2)), agreeing with the source's radial check.
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators ContDiff

namespace OMA.S_mo_499024

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A global defining-function description of a smooth bounded open set. -/
def SmoothBounded (N : ℕ) (U : Set (Space N)) : Prop :=
  Bornology.IsBounded U ∧ ∃ rho : Space N → ℝ,
    ContDiff ℝ ∞ rho ∧ U = {x | rho x < 0} ∧
      ∀ x ∈ frontier U, gradient rho x ≠ 0

def Scaled (N : ℕ) (sigma : ℝ) (U : Set (Space N)) : Set (Space N) :=
  (fun x => sigma • x) '' U

/-- u and g represent an H1 function and its weak gradient on U. -/
def HasH1Gradient (N : ℕ) (U : Set (Space N))
    (u : Space N → ℝ) (g : Space N → Space N) : Prop :=
  MemLp u 2 (volume.restrict U) ∧ MemLp g 2 (volume.restrict U) ∧
    ∀ (i : Fin N) (phi : Space N → ℝ),
      ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ x in U, u x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
          -(∫ x in U, (g x) i * phi x)

/-- The zero extension through the scaled hole vanishes there almost everywhere. -/
def ZeroInHole (N : ℕ) (U omega : Set (Space N)) (sigma : ℝ)
    (u : Space N → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict U), x ∈ Scaled N sigma omega → u x = 0

/-- The mixed Dirichlet--Neumann Poisson problem in weak form. -/
def WeakSolution (N : ℕ) (U omega : Set (Space N)) (sigma : ℝ)
    (u : Space N → ℝ) (g : Space N → Space N) : Prop :=
  HasH1Gradient N U u g ∧ ZeroInHole N U omega sigma u ∧
    ∀ (v : Space N → ℝ) (h : Space N → Space N),
      HasH1Gradient N U v h → ZeroInHole N U omega sigma v →
        (∫ x in U, inner ℝ (g x) (h x)) =
          sigma ^ (N - 2) * ∫ x in U, v x

/-- Newtonian capacity with the energy normalization in the source. -/
noncomputable def Capacity (N : ℕ) (omega : Set (Space N)) : ℝ :=
  sInf {a : ℝ | ∃ phi : Space N → ℝ,
    ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧
      (∀ x ∈ closure omega, 1 ≤ phi x) ∧ a = ∫ x, ‖gradient phi x‖ ^ 2}

/-- The zero-extended solutions converge in L2 to the stated capacity constant. -/
theorem main :
    ∀ N : ℕ, 2 < N → ∀ U omega : Set (Space N),
      SmoothBounded N U → SmoothBounded N omega → 0 ∈ U → 0 ∈ omega →
      ∀ (u : ℝ → Space N → ℝ) (g : ℝ → Space N → Space N),
        (∀ᶠ sigma in 𝓝[>] (0 : ℝ),
          Scaled N sigma (closure omega) ⊆ U ∧
            WeakSolution N U omega sigma (u sigma) (g sigma)) →
        Tendsto
          (fun sigma => eLpNorm
            (fun x => u sigma x - (volume U).toReal / Capacity N omega)
            2 (volume.restrict U))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end OMA.S_mo_499024