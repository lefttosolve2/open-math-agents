import Mathlib

/-!
# Gap criterion for a truncated bivariate monomial
Lemma 2.3 of “Lefschetz properties for monomial complete intersections”.
For q ≥ 1 and 0 ≤ r ≤ 2q−2, a decomposition r = a+b with 0 ≤ a,b < q and
 a−b ≥ Δ exists exactly when Δ ≤ θ_q(r), where θ_q(r) = r for r < q and
 2q−2−r otherwise.
Source: https://arxiv.org/abs/2609.09534, Lemma 2.3
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2609_09534

def theta (q r : ℤ) : ℤ := if r < q then r else 2*q-2-r

theorem main : ∀ q r Δ : ℤ, 1 ≤ q → 0 ≤ r → r ≤ 2*q-2 → 0 ≤ Δ →
    ((∃ a b : ℤ, r=a+b ∧ Δ ≤ a-b ∧ 0 ≤ a ∧ a < q ∧ 0 ≤ b ∧ b < q) ↔
     Δ ≤ theta q r) := by sorry

end OMA.S_arxiv_2609_09534