import Mathlib

/-!
# The Geometry of Pattern Groups

Source: https://arxiv.org/abs/2608.11103, Proposition 2.1(2)
Authors: João Dias and Claudio Alexandre Piedade

The product of two elementary upper unitriangular matrices at the same
position is the elementary matrix whose parameter is their sum. This states
part (2) of the proposition, generalized from finite fields to arbitrary rings.
-/

namespace OMA.S_arxiv_2608_11103

def elementary {n : Type} [Fintype n] [DecidableEq n] {R : Type} [Ring R]
    (i j : n) (t : R) : Matrix n n R := 1 + Matrix.single i j t

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (R : Type) [Ring R]
    (i j : n), i ≠ j → ∀ a b : R,
    elementary i j a * elementary i j b = elementary i j (a + b) := by
  sorry

end OMA.S_arxiv_2608_11103