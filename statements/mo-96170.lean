import Mathlib

/-!
# Compact sublevel sets at zero Fayet–Iliopoulos parameter

https://mathoverflow.net/questions/96170

The first compactness claim for the displayed potential, with the real
parameter r set to zero and with sigma fixed. Transversality of the
homogeneous polynomial means that its partial derivatives have no common
zero away from the origin.
-/

namespace OMA.S_mo_96170

open MvPolynomial

noncomputable def potential {d : ℕ} (n : ℕ) (G : MvPolynomial (Fin d) ℂ)
    (e : ℝ) (σ : ℂ) (s : Fin d → ℂ) (p : ℂ) : ℝ :=
  ‖eval s G‖ ^ 2 + ‖p‖ ^ 2 * (∑ i, ‖eval s (pderiv i G)‖ ^ 2) +
    e ^ 2 / 2 * ((∑ i, ‖s i‖ ^ 2) - (n : ℝ) ^ 2 * ‖p‖ ^ 2) +
    2 * ‖σ‖ ^ 2 * ((∑ i, ‖s i‖ ^ 2) + (n : ℝ) ^ 2 * ‖p‖ ^ 2)

theorem main : ∀ (d n : ℕ) (G : MvPolynomial (Fin d) ℂ),
    G ≠ 0 → G.IsHomogeneous n →
    (∀ s : Fin d → ℂ, (∀ i, eval s (pderiv i G) = 0) → s = 0) →
    ∀ (e E : ℝ) (σ : ℂ),
      IsCompact {x : (Fin d → ℂ) × ℂ | potential n G e σ x.1 x.2 ≤ E} := by
  sorry

end OMA.S_mo_96170
