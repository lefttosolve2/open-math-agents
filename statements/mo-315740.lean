import Mathlib

namespace OMA.S_mo_315740

/-- The number `m_H` of permutations `σ ∈ Sₙ` with `σ(v) = (a_{σ(1)}, …, a_{σ(n)})` in the
hyperplane `H = {x | ∑ cᵢ xᵢ = 0}` through the origin. -/
noncomputable def mH {n : ℕ} (a c : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∑ i, c i * a (σ i) = 0).card

/-- The asker's guess: for `v = (a₁, …, aₙ)` with distinct positive entries (`n ≥ 2`), the
maximum of `m_H` over hyperplanes `H` through the origin is `(n - 1)!`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a → (∀ i, 0 < a i) →
      (∀ c : Fin n → ℝ, c ≠ 0 → mH a c ≤ (n - 1).factorial) ∧
        ∃ c : Fin n → ℝ, c ≠ 0 ∧ mH a c = (n - 1).factorial := by
  sorry

end OMA.S_mo_315740
