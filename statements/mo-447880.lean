import Mathlib

/-!
# Counting A+A-A with partial multiplicity

Source: https://mathoverflow.net/questions/447880
Credit: @zarnab222-dev

The question recalls: given a finite set A of positive numbers, is the set A+A-A always richer in positive than in
negative elements? This fails for the set itself (Tao), but is true if one counts with multiplicity.
This states the multiplicity version for every nonempty finite set A of positive reals: the number of triples
(a, b, c) in A x A x A with a + b - c > 0 is strictly larger than the number of triples with a + b - c < 0.
Counting the elements of A+A-A with multiplicity means counting such representing triples.
-/

namespace OMA.S_mo_447880

theorem main : ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, 0 < a) →
    ((A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 - t.2.2 < 0)).card <
      ((A ×ˢ A ×ˢ A).filter (fun t => 0 < t.1 + t.2.1 - t.2.2)).card := by
  sorry

end OMA.S_mo_447880
