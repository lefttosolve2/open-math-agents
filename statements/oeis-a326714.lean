import Mathlib

/-!
# A326714: a(n) = binomial(n,2) + (2-adic valuation of n).

Source: https://oeis.org/A326714
Credit: @moopmopper

Comment in the entry (Sebastian Jeon and Tanya Khovanova, Dec 2019): 2^a(n) is conjectured to
be the order of the smallest n-symmetric graph.

Conventions:
* Offset 1: the claim is for every n >= 1, with a(n) = `n.choose 2 + padicValNat 2 n`.
* n-symmetric (Jeon and Khovanova, 3-Symmetric Graphs, arXiv:2003.03870): a graph on m vertices
  is n-symmetric when, for every graph H on n vertices, the number of copies of H in it equals
  the expected number in the random graph G(m, 1/2). We encode this with labeled induced
  copies: a graph G on `Fin m` is n-symmetric iff for every graph L on `Fin n`, the number of
  injections f from `Fin n` to `Fin m` with G.Adj (f i) (f j) iff L.Adj i j (for all i, j),
  multiplied by 2^(n choose 2), equals m(m-1)...(m-n+1) = `m.descFactorial n`. This is
  equivalent to the unlabeled formulation (the labeled count of L is |Aut H| times the number of
  induced copies of its isomorphism type H, on both sides), and, since induced and
  not-necessarily-induced counts over all n-vertex graphs determine each other by an invertible
  linear change that commutes with expectation, also to the non-induced formulation.
* A graph with fewer than n vertices is vacuously n-symmetric (all counts are 0), so the
  smallest order is taken over m >= n, matching the entry's companion comment that 2^a(n) is
  the smallest integer m >= n with 2^binomial(n,2) dividing binomial(m,n).
* The order of the smallest n-symmetric graph is the least m >= n such that some graph on
  `Fin m` is n-symmetric; the conjecture says this least element exists and equals 2^a(n).
-/

namespace OMA.S_oeis_a326714

/-- A326714: `a n = binomial(n, 2) + v_2(n)`. -/
def a (n : ℕ) : ℕ := n.choose 2 + padicValNat 2 n

/-- A graph `G` on `Fin m` is `n`-symmetric: for every graph `L` on `Fin n`, the number of
injections `f : Fin n ↪ Fin m` along which `G` induces exactly `L` equals the expected number
`m.descFactorial n / 2 ^ (n.choose 2)` in the random graph `G(m, 1/2)` (stated without division). -/
def IsNSymmetric (n m : ℕ) (G : SimpleGraph (Fin m)) : Prop :=
  ∀ L : SimpleGraph (Fin n),
    Nat.card {f : Fin n ↪ Fin m // ∀ i j, G.Adj (f i) (f j) ↔ L.Adj i j} * 2 ^ (n.choose 2) =
      m.descFactorial n

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {m : ℕ | n ≤ m ∧ ∃ G : SimpleGraph (Fin m), IsNSymmetric n m G} (2 ^ a n) := by
  sorry

end OMA.S_oeis_a326714
