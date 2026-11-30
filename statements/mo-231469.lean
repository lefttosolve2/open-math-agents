import Mathlib

/-!
# A second-derivative kernel for differences of slope jumps

https://mathoverflow.net/questions/231469/using-wavelets-to-capture-the-l2-norm-of-f

Silvia Ghinassi asks how the difference of the two slope jumps on the halves
of an interval relates to the second derivative. On every interval partitioned
into four pieces of length h, the coefficient is the pairing with the right
hat minus the left hat, divided by h. A hat vanishes at its endpoints and
rises linearly to height h at the midpoint.
-/

namespace OMA.S_mo_231469

noncomputable def slopeJump (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (f (a + h) - f a) / h - (f (a + 2 * h) - f (a + h)) / h

noncomputable def hatPairing (g : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (∫ t in a..(a + h), (t - a) * g t) +
  (∫ t in (a + h)..(a + 2 * h), (a + 2 * h - t) * g t)

theorem main : ∀ (f : ℝ → ℝ) (a h : ℝ), ContDiff ℝ 2 f → 0 < h →
    slopeJump f a h - slopeJump f (a + 2 * h) h =
      (hatPairing (deriv (deriv f)) (a + 2 * h) h -
        hatPairing (deriv (deriv f)) a h) / h := by
  sorry

end OMA.S_mo_231469
