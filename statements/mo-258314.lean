import Mathlib

/-!
Title: Transcendence of the p-adic number `∑ n, a ^ (2 ^ n)`
Source: https://mathoverflow.net/questions/258314

The question asks whether the displayed series is transcendental over `ℚ` for every
algebraic p-adic number of norm less than one.  This statement records that
universal claim, using `PadicComplex p` for the ambient p-adic field and
`IsAlgebraic ℚ a` for the algebraicity hypothesis.
-/
namespace OMA.S_mo_258314

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (a : PadicComplex p),
      IsAlgebraic ℚ a → ‖a‖ < 1 →
        Transcendental ℚ (∑' n : ℕ, a ^ (2 ^ n)) := by
  sorry

end OMA.S_mo_258314
