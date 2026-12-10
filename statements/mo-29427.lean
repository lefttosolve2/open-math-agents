import Mathlib

namespace OMA.S_mo_29427

/-- Finite Ramsey's theorem for 2-colorings of the edges of complete graphs:
for all natural numbers `k` and `l`, there exists `N` such that for any `n ≥ N` and any
symmetric 2-coloring `c` of the edges of `K_n`, there is either a monochromatic `true`-clique
of size `k` or a monochromatic `false`-clique of size `l`. -/
theorem main :
    ∀ k l : ℕ, ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ c : Fin n → Fin n → Bool,
        (∀ x y, c x y = c y x) →
        (∃ s : Finset (Fin n), s.card = k ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y = true) ∨
        (∃ s : Finset (Fin n), s.card = l ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y = false) := by
  sorry

end OMA.S_mo_29427
