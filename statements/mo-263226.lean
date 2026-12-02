import Mathlib
/-! # Equivalence classes of Wilson lines in SU(2) Chern-Simons theory
https://mathoverflow.net/questions/263226

In doubled-spin coordinates, a torus state is tested against the integrable
labels in the modular S basis (equivalently by the Hopf pairing). We omit the
common nonzero normalization of every entry. -/
namespace OMA.S_mo_263226
noncomputable def row (k a : ℕ) (b : Fin (k+1)) : ℝ :=
  Real.sin (Real.pi * (a+1 : ℕ) * (b.val+1 : ℕ) / (k+2 : ℕ))

theorem main : ∀ k : ℕ, 0 < k →
    (∀ (a : ℕ) (b : Fin (k+1)), row k (a+(k+2)) b = (-1 : ℝ)^(b.val+1) * row k a b) ∧
    ¬ ∃ c : ℝ, ∀ b : Fin (k+1), row k (0+(k+2)) b = c * row k 0 b := by sorry
end OMA.S_mo_263226
