import Mathlib

/-!
# Scalar parabolic Hölder and interpolation bounds

Alix Deruelle and Tristan Ozuch, *Orbifold singularity formation along ancient
and immortal Ricci flows*, Lemma D.2. https://arxiv.org/abs/2410.16075

The rescaled temporal Hölder seminorm is taken with the right endpoint held
fixed, as in Definition D.1. A positive radius in the stated range of the
local scale admits both the derivative bound and the weighted interpolation bound.
-/

namespace OMA.S_arxiv_2410_16075

noncomputable def timeHolder (f : ℝ → ℝ) (α t r : ℝ) : ℝ :=
  sSup ((fun s : ℝ => |f s - f t| / ((t - s) / r ^ 2) ^ α) '' Set.Ico (t - r ^ 2) t)

theorem main : ∀ {ι : Type*} (ρ₀ : ι → ℝ) (f : ℝ → ℝ) (T α t r : ℝ),
    ContDiffOn ℝ 1 f (Set.Iio T) → t < T → 0 < α → α < 1 / 2 → 0 < r →
    r ∈ Set.Ioo (⨅ x, ρ₀ x) (⨆ x, ρ₀ x) →
    let I := Set.Icc (t - r ^ 2) t
    let A := 2 * sSup ((fun s => |f s|) '' I)
    let B := r ^ 2 * sSup ((fun s => |deriv f s|) '' I)
    timeHolder f α t r ≤ B ∧ timeHolder f α t r ≤ A ^ (1 - α) * B ^ α := by
  sorry

end OMA.S_arxiv_2410_16075
