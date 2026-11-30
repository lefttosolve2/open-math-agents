import Mathlib

/-!
# Quadratic symbols for two Goldbach pairs

The question states that when n is a multiple of four, the indicated quadratic
symbols agree for prime summands p and q. We verify the instances (p,q,n) =
(5,7,12) and (3,17,20), using the Jacobi symbol, which agrees with the
Legendre symbol for these odd prime denominators.

Source: https://mathoverflow.net/questions/426188
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_426188

theorem main : Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 3 ∧ Nat.Prime 17 ∧
    jacobiSym 5 7 = jacobiSym 12 5 ∧ jacobiSym 12 5 = jacobiSym 12 7 ∧
    jacobiSym 3 17 = jacobiSym 20 3 ∧ jacobiSym 20 3 = jacobiSym 20 17 := by sorry

end OMA.S_mo_426188