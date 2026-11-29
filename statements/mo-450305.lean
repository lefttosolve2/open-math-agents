import Mathlib

/-!
# Supremum of |cos(2 p pi x) - cos(2 q pi x)| on [0,1]
The question asks for the value of M = sup_{x in [0,1]} |cos(2 p pi x) - cos(2 q pi x)|
for natural numbers p != q. This file formalizes only the special case where p and q have
different parity (p + q odd, which forces p != q): then M = 2.

Source: https://mathoverflow.net/questions/450305

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_450305

theorem main : ∀ p q : ℕ, Odd (p + q) →
    sSup ((fun x : ℝ => |Real.cos (2 * p * Real.pi * x) - Real.cos (2 * q * Real.pi * x)|) ''
      Set.Icc (0 : ℝ) 1) = 2 := by sorry

end OMA.S_mo_450305
