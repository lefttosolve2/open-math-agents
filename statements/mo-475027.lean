import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Compact embeddings for higher Bochner–Sobolev derivatives

Source https://mathoverflow.net/questions/475027 by MathsGoose.
Argument and formalization by @siddsg7.

Here is a sufficient condition for every order k=m+1. On a finite
interval, rescaled to [0,1], assume X embeds compactly in W. Take
u bounded in L∞(X), and for 1 ≤ j ≤ k let the jth time derivative
be bounded in L^{p_j}(Y_j), where Y_j embeds continuously in W
and p_j > 1, including infinity. Then the family is relatively
compact in C^m(W). In particular for k=2 one can take W=Y=Z and
need no compact embedding between Y and Z.

We state the stronger representative form that only needs a common
modulus of continuity at each level. Indeed the one-dimensional
Bochner fundamental theorem gives continuous representatives with
increments equal to integrals of the next derivative. Hölder bounds
the jth increment by C |t−s|^(1−1/p_{j+1}). The lower representatives
have continuous next derivative, including one-sided derivatives at
the endpoints. Values of u are in the compact closure of the image
of the bounded X-ball, first a.e. and then everywhere by continuity.
These are exactly the inputs below. No compactness of the ranges of
positive derivatives is an input.

Use actual derivatives on the interval. Pack all the continuous
representatives into the finite product with the uniform norm.
The derivative graph is closed in this product by the fundamental
theorem of calculus, so compact closure here gives C^m compactness.
We propagate precompactness of the values one derivative at a time
by uniform difference quotients, and then use Arzelà–Ascoli.
-/

namespace OMA.S_mo_475027

open Set
open scoped BoundedContinuousFunction

noncomputable section

abbrev T := Icc (0:ℝ) 1

variable {W I : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def Modulus (f : I → ℝ → W) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ i x y, x ∈ T → y ∈ T → |x-y| < δ → ‖f i x - f i y‖ < ε

def Values (f : I → ℝ → W) : Set W := {z | ∃ i, ∃ t ∈ T, f i t = z}

def Claim : Prop :=
  ∀ {W I : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (m : ℕ) (F : ℕ → I → ℝ → W),
    IsCompact (closure (Values (F 0))) →
    (∀ j ≤ m, Modulus (F j)) →
    (∀ j < m, ∀ i t, t ∈ T → HasDerivWithinAt (F j i) (F (j+1) i t) T t) →
    ∀ J : I → Fin (m+1) → T →ᵇ W,
    (∀ i j t, J i j t = F j.val i t.val) →
    IsCompact (closure (range J))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_475027
