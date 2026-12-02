import Mathlib
/-! # Interpreting mincost flow dual variables
Source: https://mathoverflow.net/questions/426953
The dual prices certify lower bounds; equality is exactly complementary slackness.
At equality the vertex prices are Johnson potentials: every residual arc has
nonnegative reduced cost (reverse arcs have negated original cost).
-/
namespace OMA.S_mo_426953
 theorem main : ∀ (V : Type) [Fintype V] (f q c lam : V → V → ℝ)
    (p d : V → ℝ),
    (∀ i j, 0 ≤ f i j ∧ f i j ≤ q i j) →
    (∀ i, (∑ j, f i j) - (∑ j, f j i) = d i) →
    (∀ i j, lam i j ≤ 0 ∧ lam i j + p i - p j ≤ c i j) →
    let P := ∑ i, ∑ j, f i j * c i j
    let D := (∑ i, ∑ j, lam i j * q i j) + ∑ i, p i * d i
    D ≤ P ∧
    (P = D ↔ ∀ i j, f i j * (c i j - lam i j - p i + p j) = 0 ∧
      (-lam i j) * (q i j - f i j) = 0) ∧
    (P = D → ∀ i j,
      (f i j < q i j → 0 ≤ c i j - p i + p j) ∧
      (0 < f i j → 0 ≤ -c i j + p i - p j)) := by sorry
end OMA.S_mo_426953
