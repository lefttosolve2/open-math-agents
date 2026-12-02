import Mathlib

/-!
# Infinitely many n with 3 not dividing φ(n)

The question asks for a proof that there are infinitely many integers `n` such that `3` does not divide `φ(n)`.
Formalized here: for every `N` there is `n > N` with `¬ 3 ∣ φ(n)`.

Source: https://math.stackexchange.com/questions/512706
-/

namespace OMA.S_mse_512706

theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ¬ 3 ∣ Nat.totient n := by
  sorry

end OMA.S_mse_512706
