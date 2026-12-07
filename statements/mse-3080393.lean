import Mathlib

/-!
# a + b = c + d and a³ + b³ = c³ + d³ give a²⁰⁰⁹ + b²⁰⁰⁹ = c²⁰⁰⁹ + d²⁰⁰⁹

The question: if `a + b = c + d` and `a³ + b³ = c³ + d³`, prove `a²⁰⁰⁹ + b²⁰⁰⁹ = c²⁰⁰⁹ + d²⁰⁰⁹`. The statement takes `a, b, c, d` real. If `a + b = 0` then `b = −a`, `d = −c` and both sides vanish (odd power). Otherwise `a³ + b³ = (a + b)³ − 3ab(a + b)` gives `ab = cd`, so `(c − a)(c − b) = 0` and `{c, d} = {a, b}`.

Source: https://math.stackexchange.com/questions/3080393
-/

namespace OMA.S_mse_3080393

theorem main : ∀ a b c d : ℝ, a + b = c + d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → a ^ 2009 + b ^ 2009 = c ^ 2009 + d ^ 2009 := by
  sorry

end OMA.S_mse_3080393
