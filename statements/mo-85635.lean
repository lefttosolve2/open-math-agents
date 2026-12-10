import Mathlib

namespace OMA.S_mo_85635

/-- Euler's Totient Theorem: if `a` and `n` are coprime natural numbers,
then `a ^ φ(n) ≡ 1 [MOD n]`. -/
theorem main :
    ∀ {a n : ℕ}, a.Coprime n → a ^ n.totient ≡ 1 [MOD n] := by
  sorry

end OMA.S_mo_85635
