import Mathlib

/-!
# A255517: Number A(n,k) of rooted identity trees with n nodes and k-colored non-root nodes; square array A(n,k), n>=0, k>=0, read by antidiagonals

Source: https://oeis.org/A255517
Credit: @bufoproover

For nonnegative integers n and k, A(n,k) counts unordered rooted trees on n
vertices whose non-root vertices each have one of k named colors. Colors may be
repeated or unused, and the root is uncolored. Two trees count as the same if
there is a graph isomorphism preserving the root and each vertex color. A tree
is an identity tree if every such automorphism fixes every vertex. In the
representation on Fin n, the root is the unique vertex with color none, and
each other vertex has a color from Fin k. Thus A(0,k) = 0, A(1,k) = 1, and
A(n,0) = 0 for n > 1. Reading by antidiagonals lists the entries by n + k;
the conjecture uses the two array indices directly.

In the comment dated February 24, 2015, Vaclav Kotesovec gives numerical values
of the limit of A(n,k)^(1/n) as n tends to infinity for k = 1 through 10 and
k = 100. Writing L(k) for this real limit at fixed k, the conjecture is that
L(k) is asymptotic to k * exp(1): the ratio L(k) / (k * exp(1)) tends to 1
as k tends to infinity through the natural numbers. The inner limit at k = 0
is 0. The expressions at n = 0 and k = 0 in the respective limit sequences
use Lean's totalized real division and do not affect either limit.
-/

namespace OMA.S_oeis_a255517

abbrev ColoredIdentityTree (n k : ℕ) :=
  {T : SimpleGraph (Fin n) × (Fin n → Option (Fin k)) //
    T.1.IsTree ∧
      (∃! r : Fin n, T.2 r = none) ∧
      (∀ e : SimpleGraph.Iso T.1 T.1,
        (∀ v : Fin n, T.2 (e v) = T.2 v) → ∀ v : Fin n, e v = v)}

noncomputable def A (n k : ℕ) : ℕ :=
  Nat.card (Quot (fun T U : ColoredIdentityTree n k =>
    ∃ e : SimpleGraph.Iso T.val.1 U.val.1,
      ∀ v : Fin n, U.val.2 (e v) = T.val.2 v))

theorem main :
    ∃ L : ℕ → ℝ,
      (∀ k : ℕ, Filter.Tendsto
        (fun n : ℕ => Real.rpow (A n k : ℝ) (1 / (n : ℝ)))
        Filter.atTop (nhds (L k))) ∧
      Filter.Tendsto (fun k : ℕ => L k / ((k : ℝ) * Real.exp 1))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a255517
