import Mathlib

/-!
# Extending Brualdi's transportation theorem to countably many rows

Source: https://mathoverflow.net/questions/283744

Brualdi's exact support condition extends to countably many rows and finitely many
columns. For every row set K and column set L such that the pattern allows no entries
from K to the complement of L, the row mass of K is at most the column mass of L.
Equality holds exactly when the pattern also allows no entries from the complement of
K to L. Including endpoint cuts accounts for the requirement that a row or column
with positive margin have an allowed entry.

Lean uses natural-number rows and Fin n columns, with W i listing the permitted
positive entries of row i. Both margins are positive and have total mass one.
The theorem characterizes existence with exact pattern, including the clause for
tight cuts. Petrov's example in the MathOverflow comments explains why the cut
inequality alone is insufficient. For sufficiency, group rows with identical
allowed columns, solve the finite exact-pattern problem, and split the resulting
rows in proportion to their original masses. The finite support criterion is due
to Brualdi (Combinatorial Matrix Classes, Theorem 8.1.7).
-/

namespace OMA.S_mo_283744

open scoped BigOperators

/-- Brualdi's cut condition, with the tight-cut clause for an exact pattern. -/
def CutCondition {n : ℕ} (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Finset (Fin n)) : Prop :=
  ∀ (K : Set ℕ) (L : Finset (Fin n)), (∀ i ∈ K, W i ⊆ L) →
    (∑' i : K, r i) ≤ ∑ j ∈ L, s j ∧
    ((∑' i : K, r i) = ∑ j ∈ L, s j ↔
      ∀ i ∉ K, ∀ j ∈ L, j ∉ W i)

theorem main :
    ∀ (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Finset (Fin n)),
      (∀ i, 0 < r i) → (∀ j, 0 < s j) → Summable r →
      (∑' i, r i) = 1 → (∑ j, s j) = 1 →
      ((∃ a : ℕ → Fin n → ℝ,
        (∀ i j, 0 ≤ a i j) ∧
        (∀ i, ∑ j, a i j = r i) ∧
        (∀ j, Summable (fun i => a i j) ∧ (∑' i, a i j) = s j) ∧
        (∀ i j, 0 < a i j ↔ j ∈ W i)) ↔ CutCondition r s W) := by
  sorry

end OMA.S_mo_283744
