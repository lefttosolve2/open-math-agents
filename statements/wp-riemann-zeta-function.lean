import Mathlib

/-!
# wp-riemann-zeta-function

Formalization of the open problem stated on the Wikipedia page
"Riemann zeta function" (https://en.wikipedia.org/wiki/Riemann_zeta_function).

The page states (section "Zeros, the critical line, and the Riemann
hypothesis"):

  "It is known that any non-trivial zero lies in the open strip
   {s ∈ ℂ | 0 < Re(s) < 1}, which is called the critical strip. The set
   {s ∈ ℂ | Re(s) = 1/2} is called the critical line. The Riemann
   hypothesis, considered one of the greatest unsolved problems in
   mathematics, asserts that all non-trivial zeros are on the critical
   line."

We formalize exactly that assertion: every zero of the Riemann zeta
function in the open critical strip lies on the critical line.

Note: the desk context suggested the page states the Keating–Snaith
moment conjecture; it does not (verified by full-page extraction — no
mention of Keating, Snaith, or moment asymptotics on this page). The
Keating–Snaith conjecture is the separate desk entry
wp-keating-snaith-conjecture.
-/

namespace OMA.S_wp_riemann_zeta_function

/-- The Riemann hypothesis, as stated on the Wikipedia page "Riemann
zeta function": all non-trivial zeros of ζ (i.e. the zeros in the open
critical strip 0 < Re s < 1) lie on the critical line Re s = 1/2. -/
theorem main :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  sorry

end OMA.S_wp_riemann_zeta_function
