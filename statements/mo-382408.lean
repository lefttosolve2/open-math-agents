import Mathlib

/-!
# Biholomorphic inequivalence of the Euclidean ball and bidisc

Use of Invariant metric/distances to classify domains in complex n-space.
The Euclidean ball and bidisc in complex dimension two are the concrete
example in the answer by Jarnicki and Pflug's quoted introduction.
https://mathoverflow.net/questions/382408

The bidisc is the unit ball for the maximum norm on the product of two
complex planes. A biholomorphism would give complex differentiable inverse
maps between the two open unit balls.
-/

namespace OMA.S_mo_382408

noncomputable section

open Metric Set

abbrev Euclidean := EuclideanSpace ℂ (Fin 2)
abbrev BidiscAmbient := ℂ × ℂ

theorem main : ¬ ∃ (f : Euclidean → BidiscAmbient) (g : BidiscAmbient → Euclidean),
    DifferentiableOn ℂ f (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
    MapsTo f (ball 0 1) (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
    LeftInvOn g f (ball 0 1) ∧ RightInvOn g f (ball 0 1) := by
  sorry

end

end OMA.S_mo_382408
