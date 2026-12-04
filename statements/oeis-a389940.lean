import Mathlib

/-!
# A389940: Gaps between radii in coprime tangent sphere configurations

Source: https://oeis.org/A389940
Credit: @bufoproover

A positive integer k occurs in A389940 if at least one configuration of four
mutually externally tangent spheres, all tangent to a common plane, has a
sphere of radius k. The four radii are positive integers with collective gcd 1;
equal radii are allowed. We take the plane to be z = 0 and put all four centers
above it, each at height equal to its radius. External tangency means that the
distance between two distinct spheres' centers is the sum of their radii. ([oeis.org](https://oeis.org/A389940))

List the qualifying radii in increasing order, without repetition, starting
with a(1). The conjecture that the general increase in successive gap sizes
continues to infinity is interpreted here as convergence of a(n+1) - a(n) to
infinity as n tends to infinity: every natural bound is eventually met by
every gap. This does not require the gaps to increase monotonically. The
source's separate remark about finding specific terms algorithmically is not
part of this conjecture. ([oeis.org](https://oeis.org/A389940))

The gap index n ranges over positive naturals. Mathlib's Nat.nth is
zero-indexed, so a(n) is taken at index n - 1. If there are only finitely many
terms, the default zero values of Nat.nth give eventually zero gaps and do
not satisfy the conjecture. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Nth.html))
-/

namespace OMA.S_oeis_a389940

def IsTerm (k : ℕ) : Prop :=
  ∃ (r : Fin 4 → ℕ) (c : Fin 4 → EuclideanSpace ℝ (Fin 3)),
    (∀ i, 0 < r i) ∧
    Finset.univ.gcd r = 1 ∧
    (∃ i, r i = k) ∧
    (∀ i, WithLp.ofLp (c i) (2 : Fin 3) = (r i : ℝ)) ∧
    Pairwise (fun i j => dist (c i) (c j) = (r i : ℝ) + (r j : ℝ))

theorem main :
    Filter.Tendsto
      (fun n : PNat => Nat.nth IsTerm (n : ℕ) - Nat.nth IsTerm ((n : ℕ) - 1))
      Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a389940
