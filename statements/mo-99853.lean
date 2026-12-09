import Mathlib

theorem main {V : Type*} (E : V → V → Prop) (c : V → V → ℕ)
    (hc : ∀ v w, E v w → 1 ≤ c v w)
    (W : V → ℕ → ℕ → Prop)
    (hW : ∀ v a b, W v a b ↔ ∃ w, E v w ∧ c v w ≤ a ∧ ¬ W w b (a - c v w)) :
    ∀ v a a' b b', a ≤ a' → b' ≤ b → W v a b → W v a' b' := by
  sorry