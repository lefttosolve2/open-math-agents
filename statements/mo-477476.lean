import Mathlib

/-!
# Encoding independent sets by real quadratic equations

https://mathoverflow.net/questions/477476#477504

The answer reduces Independent Set to feasibility over the reals.
There is a variable for each vertex, a quadratic equation for each
vertex and edge, and a linear equation prescribing the set size.
-/

namespace OMA.S_mo_477476

theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      (∃ x : Fin n → ℝ,
        (∀ i, x i * (x i - 1) = 0) ∧
        (∀ i j, G.Adj i j → x i * x j = 0) ∧
        (∑ i, x i) = (k : ℝ)) ↔
      ∃ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) ∧ s.card = k := by
  sorry

end OMA.S_mo_477476
