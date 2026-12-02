import Mathlib

/-!
# Vandermonde's identity

The question asks how to prove Vandermonde's identity `∑_{k=0}^n C(R,k) C(M,n-k) = C(R+M,n)`.
Formalized here: that identity for natural numbers `R, M, n`.

Source: https://math.stackexchange.com/questions/337923
-/

namespace OMA.S_mse_337923

theorem main : ∀ R M n : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.choose R k * Nat.choose M (n - k) = Nat.choose (R + M) n := by
  sorry

end OMA.S_mse_337923
