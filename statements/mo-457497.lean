import Mathlib

/-!
# Binary codes with upper and lower bound on pairwise distance

Source: https://mathoverflow.net/questions/457497

The Gilbert–Varshamov bound gives a lower bound on the size of a binary code of length `n`
with minimum pairwise distance `d`. The question asks for an analogue when pairwise distances
are also bounded above by `D` (with `d = n/8`, `D = n/2` as an explicit example).

The answer gives the generalized Gilbert–Varshamov bound restricted to an anticode `S` of
diameter at most `D`: any maximal `d`-separated subset `C ⊆ S` has pairwise distances in
`[d, D]` and satisfies `|S| ≤ |C| * ∑_{i < d} C(n, i)`. Taking `S` to be a Hamming ball of
radius `D / 2` gives `∑_{i ≤ D/2} C(n, i) ≤ |C| * ∑_{i < d} C(n, i)`.
-/

namespace OMA.S_mo_457497

/-- Generalized Gilbert–Varshamov bound for binary codes with both lower and upper bounds on
pairwise Hamming distance:
1. For any subset `S` of `{0, 1}^n` of diameter at most `D` and any `d ≥ 1`, there exists
   `C ⊆ S` whose distinct pairs have Hamming distance in `[d, D]` and
   `S.card ≤ C.card * ∑ i ∈ Finset.range d, Nat.choose n i`.
2. Instantiating `S` as a Hamming ball of radius `D / 2` yields such a code `C` with
   `∑ i ∈ Finset.range (D / 2 + 1), Nat.choose n i ≤ C.card * ∑ i ∈ Finset.range d, Nat.choose n i`. -/
theorem main :
    (∀ (n d D : ℕ), 0 < d →
      ∀ S : Finset (Fin n → Bool),
        (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ D) →
        ∃ C ⊆ S,
          (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y ∧ hammingDist x y ≤ D) ∧
          S.card ≤ C.card * ∑ i ∈ Finset.range d, Nat.choose n i) ∧
    (∀ (n d D : ℕ), 0 < d →
      ∃ C : Finset (Fin n → Bool),
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y ∧ hammingDist x y ≤ D) ∧
        ∑ i ∈ Finset.range (D / 2 + 1), Nat.choose n i ≤
          C.card * ∑ i ∈ Finset.range d, Nat.choose n i) := by
  sorry

end OMA.S_mo_457497
