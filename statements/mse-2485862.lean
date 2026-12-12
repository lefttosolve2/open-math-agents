import Mathlib

/-!
# Every triple in the recursively defined set S has even sum

The question defines `S` recursively: `(0,0,2) ∈ S`, and `(a,b,c) ∈ S` gives `(a+1,b+1,c) ∈ S` and `(a+1,b,c+1) ∈ S`; it asks to prove `a + b + c` is even for every `(a,b,c) ∈ S`.
Formalized here with `S` as the smallest set closed under these rules (the intersection of all such sets of natural triples).

Source: https://math.stackexchange.com/questions/2485862
-/

namespace OMA.S_mse_2485862

theorem main : ∀ p : ℕ × ℕ × ℕ, p ∈ ⋂₀ {T : Set (ℕ × ℕ × ℕ) | (0, 0, 2) ∈ T ∧ ∀ a b c : ℕ, (a, b, c) ∈ T → (a + 1, b + 1, c) ∈ T ∧ (a + 1, b, c + 1) ∈ T} → Even (p.1 + p.2.1 + p.2.2) := by
  sorry

end OMA.S_mse_2485862
