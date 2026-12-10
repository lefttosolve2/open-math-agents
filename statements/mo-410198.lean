import Mathlib

/-!
# A map that is affine in each variable separately has no local extremum unless constant
Source: https://mathoverflow.net/questions/410198
The asker considers f : R^n -> R^m that is linear (degree at most 1, i.e. affine) in each variable
separately, and asks whether such a map can have a local extremum / local boundary point. For the
scalar case m = 1 (the case of the title) the answer is no: if a function R^n -> R that is affine
in each variable separately has a local maximum or a local minimum at a point a, then it is
constant (so it has no extremum in the sense of a genuinely non-constant map).
-/

namespace OMA.S_mo_410198

theorem main : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    (∀ (x : Fin n → ℝ) (i : Fin n), ∃ b c : ℝ, ∀ t : ℝ, f (Function.update x i t) = b * t + c) →
    ∀ a : Fin n → ℝ, (IsLocalMax f a ∨ IsLocalMin f a) → ∀ x, f x = f a := by
  sorry

end OMA.S_mo_410198
