import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.DenseEmbedding

/-!
# Two confining oscillators force p=q=2, endpoints included
Source: https://mathoverflow.net/questions/483867
Compare https://mathoverflow.net/a/483880 and samuelmichelich's desk note.

The question is which estimates follow from confinement alone, with
constants allowed to depend on V. Dimension one already suffices.
Put a=1/p and b=1/q, using zero for infinity. Use two different
potentials ω²x², and the following classical oscillator data on
X=L²(ℝ). Test the proposed estimates on Schwartz functions only.

* U, at ω=2π, fixes the dense Hermite span D because the eigenphases
  exp(iω(2k+1)) are one. We use density only in L², never in L∞.
* V, at ω=π/4, after removing a global phase, is the scaled inverse
  Fourier transform (the Hermite eigenphases left over are i^k).
  Hence for G(t)(x)=exp(-ω x² exp(-2t)/2), one has
  V G(t) = exp(t) G(-t) by Gaussian integration.
* A,B are the p,q norms on these test functions, extended arbitrarily
  elsewhere. Their scaling laws hold also at infinity.

From these data we prove that simultaneous bounds force a=b=1/2.
Thus any other pair fails already on these tests for at least one
of the two smooth confining potentials. Sufficiency for 2,2 is the
unitarity in the question.
-/

open Real
namespace OMA.S_mo_483867

theorem main : ∀ {I X : Type} [TopologicalSpace X] [T2Space X]
    (D : I → X) (U V : X → X) (G : ℝ → X) (A B : X → ℝ)
    (a b c d : ℝ), DenseRange D → Continuous U → (∀ i, U (D i) = D i) →
    0 < c → 0 < d → (∀ t, A (G t) = c * exp (a*t)) →
    (∀ t, B (G t) = d * exp (b*t)) →
    (∀ t, B (V (G t)) = exp t * B (G (-t))) →
    (∃ K > 0, ∀ t, B (U (G t)) ≤ K * A (G t)) →
    (∃ L > 0, ∀ t, B (V (G t)) ≤ L * A (G t)) →
    a = 1/2 ∧ b = 1/2 := by
  sorry

end OMA.S_mo_483867
