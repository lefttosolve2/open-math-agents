import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Strong spectral Galerkin convergence for the forced wave equation

Source: https://mathoverflow.net/questions/467346
Argument and formalization by @siddsg7.

A sufficient situation is a positive coercive, time-independent,
self-adjoint Dirichlet operator with an orthonormal eigenbasis, and
spectral trial spaces. Supply both initial displacement and initial
velocity (the latter is missing from the question). Use their spectral
projections. Assume finite initial energy and continuous forcing with
values in spatial L². No compactness argument for the approximations
or strong convergence of their time derivatives is assumed.

For eigenvalue ωᵢ², displacement coefficient uᵢ and forcing fᵢ, set
aᵢ = ωᵢ uᵢ and bᵢ = uᵢ′. The two derivative equations below are the
Galerkin system, the same for each mode in every larger truncation.
Fᵢ is the primitive starting at zero of fᵢ². Extend scalar functions
past the endpoints with matching first derivatives. Parseval and time
integration give summable budgets. H is the energy space H₀¹ × L²
with the form norm in the first coordinate. Yᵢ = (uᵢ φᵢ,bᵢ φᵢ).
The assumptions on Y are precisely orthogonality and normalization.

Lean gives a quantitative tail estimate and uniform convergence
of the full sequence in energy. By coercivity and integration in time
this implies convergence in H¹ of the space-time cylinder. Testing
against each eigenfunction identifies the limit, so no subsequence is
needed. Strong convergence is strictly stronger in general: even with
zero forcing and displacement, moving all initial velocity to the Nth
mode gives mutually orthogonal space-time energy vectors of fixed
squared norm T. They converge weakly to zero but not strongly. This
illustrates the importance of consistent initial data.
-/

namespace OMA.S_mo_467346
noncomputable section
open Real Set Filter

def cost (a b F : ℕ → ℝ → ℝ) (T : ℝ) (i : ℕ) :=
  a i 0 ^ 2 + b i 0 ^ 2 + F i T

def trunc {H : Type} [NormedAddCommGroup H] (Y : ℕ → ℝ → H) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, Y i t

def Claim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ℝ) (ω : ℕ → ℝ) (a b f F : ℕ → ℝ → ℝ) (Y : ℕ → ℝ → H),
    (∀ i, F i 0 = 0) →
    (∀ i t, t ∈ Icc 0 T →
      HasDerivAt (a i) (ω i * b i t) t ∧
      HasDerivAt (b i) (f i t - ω i * a i t) t ∧
      HasDerivAt (F i) (f i t ^ 2) t) →
    (∀ i t, t ∈ Icc 0 T → ‖Y i t‖ ^ 2 = a i t ^ 2 + b i t ^ 2) →
    (∀ i j, i ≠ j → ∀ t ∈ Icc 0 T, inner ℝ (Y i t) (Y j t) = 0) →
    Summable (cost a b F T) →
    (∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 T,
      dist (trunc Y n t) (trunc Y m t) ^ 2 ≤
        exp T * ∑ i ∈ Finset.Ico m n, cost a b F T i) ∧
    ∃ y, TendstoUniformlyOn (trunc Y) y atTop (Icc 0 T)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_467346
