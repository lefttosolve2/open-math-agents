import Mathlib

/-!
# No nontrivial finite abelian group is divisible

The question: prove that no finite abelian group is divisible. Stated for nontrivial finite additive groups (the trivial group is divisible); divisible means every element is an `n`-fold multiple for every `n ≥ 1`. Take `g ≠ 0` and `n = |G|`: then `g = |G|·x = 0`.

Source: https://math.stackexchange.com/questions/956595
-/

namespace OMA.S_mse_956595

theorem main : ∀ (G : Type) [AddCommGroup G] [Fintype G] [Nontrivial G], ¬ ∀ (g : G) (n : ℕ), 0 < n → ∃ x : G, n • x = g := by
  sorry

end OMA.S_mse_956595
