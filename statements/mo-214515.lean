import Mathlib

/-!
# Division identities and a counterexample over positive rationals

The question lists several candidate division identities. We verify three of
them for nonzero rationals and show that the listed identity (a/b)/c = (c/b)/a
fails at the positive rational values a = 1, b = 2, c = 3.

Source: https://mathoverflow.net/questions/214515
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_214515

theorem main :
    (∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a/(b/c) = c/(b/a) ∧ a/a = b/b ∧ a/(b/b) = a) ∧
    ((1 : ℚ)/2)/3 ≠ (3/2)/1 := by sorry

end OMA.S_mo_214515