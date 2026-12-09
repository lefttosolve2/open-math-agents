import Mathlib

/-!
# Do commuting homeomorphisms of the $2$-disk have a common fixed point?

Source: https://mathoverflow.net/questions/189236
Credit: @nlhoahiep

Question, as the source states it: "Are there commuting homeomorphisms of the $2$-ball $B^2$
without a common fixed point?" (Problem 2.20 in Kirby's list, attributed to Lima; the
MathOverflow title asks the complementary question "Do commuting homeomorphisms of the
$2$-disk have a common fixed point?").

Conventions (standard readings, none stated otherwise in the source):
* The $2$-ball $B^2$ (also called the $2$-disk in the title) is the closed unit $2$-ball
  `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` endowed with the subspace topology
  from `EuclideanSpace ℝ (Fin 2)`. (The open $2$-ball is homeomorphic to `ℝ²` and trivially
  admits fixed-point-free commuting translations.)
* "Commuting homeomorphisms" means a pair `f, g : Disk2 ≃ₜ Disk2` of arbitrary (not
  necessarily orientation-preserving) self-homeomorphisms of $B^2$ satisfying pointwise
  commutativity `∀ x, f (g x) = g (f x)`.
* A common fixed point of `f` and `g` is a point `x : Disk2` with `f x = x ∧ g x = x`.

`main` states the positive answer to Kirby's Problem 2.20 (the existence of two commuting
homeomorphisms of $B^2$ without a common fixed point, matching the source's own usage of
"positive"; equivalently, the negation of the MathOverflow title question).
-/

namespace OMA.S_mo_189236

/-- The closed unit $2$-ball $B^2 \subset \mathbb{R}^2$ with its subspace topology. -/
abbrev Disk2 : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem main :
    ∃ f g : Disk2 ≃ₜ Disk2,
      (∀ x, f (g x) = g (f x)) ∧ ¬ ∃ x, f x = x ∧ g x = x := by
  sorry

end OMA.S_mo_189236
