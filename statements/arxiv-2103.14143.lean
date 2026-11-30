import Mathlib

/-!
# Dimension dependence of the conductivity exponent

Ben Weinkove, *The insulated conductivity problem, effective gradient
estimates and the maximum principle*, the claims immediately after (1.4).
https://arxiv.org/abs/2103.14143

The quadratic that defines the gradient-estimate exponent has a unique
positive root in dimensions at least four. Those roots lie between zero
and one and increase to one. Dimensions two and three have no positive root.
-/

namespace OMA.S_arxiv_2103_14143

open Filter
open scoped Topology

noncomputable def quadratic (n x : ℝ) : ℝ :=
  (n - 2) * x ^ 2 + (n ^ 2 - 4 * n + 5) * x - (n ^ 2 - 5 * n + 5)

theorem main :
    (∃ γ : ℕ → ℝ,
      (∀ n, 4 ≤ n → 0 < γ n ∧ γ n < 1 ∧ quadratic n (γ n) = 0 ∧
        ∀ x, 0 < x → quadratic n x = 0 → x = γ n) ∧
      StrictMonoOn γ (Set.Ici 4) ∧ Tendsto γ atTop (𝓝 1)) ∧
    (∀ n : ℕ, n = 2 ∨ n = 3 → ∀ x, 0 < x → quadratic n x ≠ 0) := by
  sorry

end OMA.S_arxiv_2103_14143
