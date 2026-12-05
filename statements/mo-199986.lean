import Mathlib

/-!
# The middle coefficient in a telescoping zeta series

Source: https://mathoverflow.net/questions/199986/

The question asks how the middle numerator affects the second series in the
post. We vary that numerator over all complex constants for each fixed
(s) in the open critical strip. We identify its exact contribution to the
leading summand and determine exactly which choice gives a convergent series.
The endpoint term at (n=1) uses the author's convention (0^{1-s}=0).
-/

open Complex Filter Topology

namespace OMA.S_mo_199986

/-- The summand inside the second zeta series, with middle numerator `c`. -/
noncomputable def summand (s c : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) / ((n : ℂ) + 1) ^ s - c / (n : ℂ) ^ s -
    ((n : ℂ) - 1) ^ (1 - s)

theorem main :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → ∀ c : ℂ,
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ s * summand s c (n + 1))
      atTop (𝓝 (1 - 2 * s - c)) ∧
    (Summable (fun n : ℕ => summand s c (n + 1)) ↔ c = 1 - 2 * s) := by
  sorry

end OMA.S_mo_199986
