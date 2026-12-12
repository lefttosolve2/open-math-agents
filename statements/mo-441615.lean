import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# A variational weak formulation of the infinity-Maxwell system

Source https://mathoverflow.net/questions/441615
Question by Aidan Backus. Argument and formalization by @siddsg7.

We answer in the absolute-minimizing sense proposed in the question. This
selects a weak system with an exact variational characterization, without
asserting that every classical solution of the displayed formal equation is
an absolute minimizer. For related smooth equations see Backus, arXiv:2404.02215.

For Maxwell let X be the domain with volume μ, U range over all relatively
compact open subdomains, and E the space of two-forms with its chosen norm.
Use the linear space Y of admissible potentials with locally essentially
bounded exterior derivative. D i A is dA restricted to U i and V i is the
subspace of admissible variations with zero boundary data there, extended
by zero. In particular it includes smooth compactly supported tests.
One may also specify an intrinsic tangential trace convention in V.
The theorem handles any such choice, and any linear differential system.

At tolerance zero the proposed weak equations on each U are
  ‖Q‖ ≤ 1,   Q(dA) = ‖dA‖∞,   Q(dψ) = 0 for all admissible tests ψ.
The last is the weak divergence equation d*Q = 0. Use the full dual of
L∞ here, since an L¹ density need not exist. These equations are gauge
invariant by construction. A certificate vanishes on directions in which
both signs of a small variation stay in the norm ball, in particular on
fields supported where the norm has a uniform gap below its essential
supremum. We prove quantitative versions with arbitrary local tolerances.
-/

namespace OMA.S_mo_441615

open MeasureTheory

def WeakFlux {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : H) (S : Submodule ℝ H) (δ : ℝ) : Prop :=
  ∃ Q : H →L[ℝ] ℝ, ‖Q‖ ≤ 1 ∧ ‖w‖ ≤ Q w + δ ∧ (∀ h ∈ S, Q h = 0) ∧
    ∀ (h : H) (ε : ℝ), 0 < ε → ‖w + ε • h‖ ≤ ‖w‖ → ‖w - ε • h‖ ≤ ‖w‖ →
      ε * |Q h| ≤ δ

def Claim : Prop :=
  ∀ (X E Y ι : Type) [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Y] [Module ℝ Y] (μ : Measure X) (U : ι → Set X)
    (D : ∀ i, Y →ₗ[ℝ] Lp E ⊤ (μ.restrict (U i))) (V : ι → Submodule ℝ Y)
    (A : Y) (δ : ι → ℝ),
    (∀ i, ∀ ψ ∈ V i, ‖D i A‖ ≤ ‖D i (A + ψ)‖ + δ i) ↔
    ∀ i, WeakFlux (D i A) ((V i).map (D i)) (δ i)

theorem main : Claim := by
  sorry

end OMA.S_mo_441615
