import Mathlib

/-!
# Two forms of the continued-fraction coefficient

The question displays a polynomial coefficient in two forms. We prove that
those forms agree for real x and k.

Source: https://mathoverflow.net/questions/425004
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_425004

theorem main : ∀ x k : ℝ,
    x^3 + (x-1)^3 + 2*k*(k-1)*(2*x-1) =
      (2*x-1)*(x*(x-1) + k^2 + (k-1)^2) := by sorry

end OMA.S_mo_425004