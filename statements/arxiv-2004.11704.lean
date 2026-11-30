import Mathlib

/-!
# Explicit solution on the activation interval

Marina Ghisi and Massimo Gobbino, *Finite vs infinite derivative loss for abstract
wave equations with singular time-dependent propagation speed*, the explicit
solution on the activation interval in the proof of Proposition 4.8,
with coefficient (4.24) and terminal velocity (4.28).
https://arxiv.org/abs/2004.11704

On this interval the background speed is γ². The sine multiplied by the
exponential of the integrated activation solves the mode equation and
gives the prescribed initial data and exact terminal velocity.
-/

open Set

namespace OMA.S_arxiv_2004_11704

noncomputable def mode (γ l a : ℝ) (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin (γ * l * t) / (γ * l) *
    Real.exp (∫ s in a..t, ε s * Real.sin (γ * l * s) ^ 2 / (8 * γ ^ 2))

noncomputable def speed (γ l : ℝ) (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ ^ 2 - ε t / (4 * γ * l) * Real.sin (2 * (γ * l * t)) -
    deriv ε t / (8 * γ ^ 2 * l ^ 2) * Real.sin (γ * l * t) ^ 2 -
    ε t ^ 2 / (64 * γ ^ 4 * l ^ 2) * Real.sin (γ * l * t) ^ 4

theorem main :
    ∀ (γ l a b : ℝ) (ε : ℝ → ℝ) (m n : ℕ),
      0 < γ → 0 < l → 0 < a → a < b →
      γ * l * a = (m : ℝ) * (2 * Real.pi) →
      γ * l * b = (n : ℝ) * (2 * Real.pi) →
      Differentiable ℝ ε →
      (∀ t ∈ Icc a b, deriv (deriv (mode γ l a ε)) t +
        l ^ 2 * speed γ l ε t * mode γ l a ε t = 0) ∧
      mode γ l a ε a = 0 ∧ deriv (mode γ l a ε) a = 1 ∧
      mode γ l a ε b = 0 ∧ deriv (mode γ l a ε) b =
        Real.exp (∫ s in a..b, ε s * Real.sin (γ * l * s) ^ 2 / (8 * γ ^ 2)) := by
  sorry

end OMA.S_arxiv_2004_11704
