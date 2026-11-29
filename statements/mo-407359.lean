import Mathlib

/-!
# Probability that k random subsets of a fixed size cover a set

Source: https://mathoverflow.net/questions/407359

Let `A = {1, …, n}` and choose `k` subsets `A_1, …, A_k` of `A`, each of size `d`, uniformly
and independently at random. The question asks for the probability that `A_1 ∪ … ∪ A_k = A`.
An answer computes it by inclusion-exclusion:
`P = ∑_{r=0}^{n} (-1)^r C(n, r) C(n - r, d)^k / C(n, d)^k`.

Here the ground set is `Fin n`, a choice of the `k` subsets is a `k`-tuple of `d`-element
finsets, and the probability under the uniform distribution is the number of covering tuples
divided by the number of all tuples. The statement is that this probability equals the
formula above, for every `n`, `d ≤ n` and `k`.
-/

namespace OMA.S_mo_407359

/-- A choice of `k` subsets of `Fin n`, each with exactly `d` elements. -/
abbrev Choice (n d k : ℕ) : Type := Fin k → {s : Finset (Fin n) // s.card = d}

/-- The chosen subsets cover the whole ground set. -/
def Covers {n d k : ℕ} (A : Choice n d k) : Prop :=
  (Finset.univ.biUnion fun i => (A i).1) = Finset.univ

instance {n d k : ℕ} : DecidablePred (@Covers n d k) := fun _ => by
  unfold Covers
  infer_instance

theorem main : ∀ n d k : ℕ, d ≤ n →
    ((Finset.univ.filter (@Covers n d k)).card : ℚ) / (Fintype.card (Choice n d k) : ℚ) =
      (∑ r ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n - r).choose d : ℚ) ^ k) /
        (n.choose d : ℚ) ^ k := by
  sorry

end OMA.S_mo_407359
