import Mathlib

namespace OMA.S_mo_286613

/-- Chinese Remainder Theorem: for coprime moduli `m` and `n` and any `a, b : ℕ`, there exists
`x : ℕ` satisfying `x ≡ a [MOD m]` and `x ≡ b [MOD n]`. -/
theorem main :
    ∀ {m n : ℕ} (a b : ℕ), Nat.Coprime m n → ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  sorry

end OMA.S_mo_286613
