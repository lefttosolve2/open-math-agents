import Mathlib

/-!
# A differential-compatible local formula for Steenrod squares
Source: https://mathoverflow.net/questions/414330

For mod-two cochains with the standard higher cup products, the corrected
formula is Sq^x(a) = a cup_(n-x) a + a cup_(n-x+1) da.
We state this uniformly for graded cochain groups with higher cup products:
`G n` is the degree-n subgroup of total cochains and `cup k` is the local
higher cup operation, extended by zero to negative indices. The hypotheses
are its degree law, right zero law, and standard differential identity.
The formula uses only local higher cup operations and the simplicial
coboundary. It has the required degree, agrees with the usual representative
on cocycles, and commutes exactly with the coboundary.
-/

namespace OMA.S_mo_414330

theorem main : ∀ (C : Type*) [AddCommGroup C],
    (∀ a : C, a + a = 0) →
    ∀ (G : ℤ → AddSubgroup C) (d : C →+ C), (∀ a, d (d a) = 0) →
    (∀ n a, a ∈ G n → d a ∈ G (n+1)) →
    ∀ (cup : ℤ → C → C → C), (∀ k a, cup k a 0 = 0) →
    (∀ k p q a b, a ∈ G p → b ∈ G q → cup k a b ∈ G (p+q-k)) →
    (∀ k a b, d (cup k a b) = cup k (d a) b + cup k a (d b) +
      cup (k-1) a b + cup (k-1) b a) → ∀ (x : ℕ),
    ∃ S : ℤ → C → C, (∀ n a, S n a = cup (n-x) a a + cup (n-x+1) a (d a)) ∧
      (∀ n a, a ∈ G n → S n a ∈ G (n+x)) ∧
      (∀ n a, d a = 0 → S n a = cup (n-x) a a) ∧
      (∀ n a, d (S n a) = S (n+1) (d a)) := by
  sorry

end OMA.S_mo_414330
