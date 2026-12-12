import Mathlib

/-!
# The degree of the finite field with p^n elements over F_p is n

The question asks for a proof that `[F_{p^m} : F_p] = m`.
Formalized here: for a prime `p` and `n ≠ 0`, the dimension of `GaloisField p n` over `ZMod p` is `n`.

Source: https://math.stackexchange.com/questions/2847780
-/

namespace OMA.S_mse_2847780

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), n ≠ 0 → Module.finrank (ZMod p) (GaloisField p n) = n := by
  sorry

end OMA.S_mse_2847780
