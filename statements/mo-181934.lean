import Mathlib

open scoped ContDiff

/-!
# The normal derivative is discontinuous in the H¹ norm

riem, A distributional normal derivative for functions in H¹, MathOverflow 181934.
https://mathoverflow.net/questions/181934

On the smooth bounded domain (0,1), the outward normal derivative at the
right endpoint agrees with the ordinary derivative for smooth functions.
There are smooth functions of arbitrarily small squared H¹ norm whose
outward normal derivative there is 1. Thus even that component of the
classical normal trace has no extension continuous in the H¹ topology.
-/

namespace OMA.S_mo_181934

noncomputable def energy (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, u x ^ 2 + deriv u x ^ 2

theorem main : ¬ ∃ normalTrace : (ℝ → ℝ) → ℝ,
    (∀ u, ContDiff ℝ ∞ u → normalTrace u = deriv u 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u, ContDiff ℝ ∞ u → energy u < δ → |normalTrace u| < ε) := by
  sorry

end OMA.S_mo_181934
