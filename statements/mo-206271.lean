import Mathlib

open scoped ContDiff

/-!
# Projectivized gradients on the flat two-torus

https://mathoverflow.net/questions/206271 asks whether a Laplace eigenfunction
has a smoothly extending projectivized gradient, and asserts this for flat
tori in its edit. This states that assertion for the rectangular flat
two-tori using periodic lifts to the plane. The real projective line is
represented by the unit circle through the doubled-angle parametrization.
-/

namespace OMA.S_mo_206271

def TorusPeriodic (a b : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, f (p.1 + a, p.2) = f p ∧ f (p.1, p.2 + b) = f p

noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => f (p.1, y)) p.2

noncomputable def flatLaplacian (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX f) p + partialY (partialY f) p

noncomputable def direction (u v : ℝ) : ℝ × ℝ :=
  ((u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2), 2 * u * v / (u ^ 2 + v ^ 2))

theorem main : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (f : ℝ × ℝ → ℝ) (μ : ℝ),
    TorusPeriodic a b f → ContDiff ℝ ∞ f → f ≠ 0 →
    (∀ p, flatLaplacian f p = μ * f p) →
    ∃ s : ℝ × ℝ → ℝ × ℝ,
      TorusPeriodic a b (Prod.fst ∘ s) ∧ TorusPeriodic a b (Prod.snd ∘ s) ∧
      ContDiff ℝ ∞ s ∧ (∀ p, (s p).1 ^ 2 + (s p).2 ^ 2 = 1) ∧
      ∀ p, partialX f p ≠ 0 ∨ partialY f p ≠ 0 →
        s p = direction (partialX f p) (partialY f p) := by
  sorry

end OMA.S_mo_206271
