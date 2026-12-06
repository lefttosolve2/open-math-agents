import OMAStatements.S_oeis_a387045
import Mathlib

/-!
# Reduction `oeis-a387045.R1`

The statement asks that the set of `k` for which the circles enclosing exactly `k` interior
lattice points have no largest radius (only a supremum) is infinite.

We split the infinitude into two pieces.

* `H1` is a purely order-theoretic fact: an infinite tail of the target set already makes the
  whole set infinite. This is the routine half of the reduction.
* `H2` is the open remainder: the target set is infinite above every bound, i.e. every tail is
  infinite. This is the actual lattice-geometric content of the conjecture, through the varying
  centers that can realise a given count `k` while the radius tends to its supremum without
  being attained.

The reduction is sound: `main` deduces the target from `H1` applied to the `N = 0` instance
of `H2`.
-/

open OMA.S_oeis_a387045

namespace OMA.R_oeis_a387045_R1

/-- Infinite tails of the target set upgrade to infinitude of the target set. -/
def H1 : Prop :=
  ∀ N : ℕ,
    ({k : ℕ | ¬ ∃ r ∈ radii k, ∀ s ∈ radii k, s ≤ r} ∩ Set.Ici N).Infinite →
      {k : ℕ | ¬ ∃ r ∈ radii k, ∀ s ∈ radii k, s ≤ r}.Infinite

/-- The open remainder: every tail of the target set is infinite, i.e. there are infinitely
many target values of `k` above any fixed bound. -/
def H2 : Prop :=
  ∀ N : ℕ, ({k : ℕ | ¬ ∃ r ∈ radii k, ∀ s ∈ radii k, s ≤ r} ∩ Set.Ici N).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387045.main := by
  intro h1 h2
  exact h1 0 (h2 0)

end OMA.R_oeis_a387045_R1
