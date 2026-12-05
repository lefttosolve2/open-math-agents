import Mathlib

/-!
# Equivalence of the Diffie-Hellman shared secret

The question asks to prove that `(g^b mod p)^a mod p = (g^a mod p)^b mod p`, where `p` is a prime, `g` a primitive root of `p`, and `a, b` integers. Formalized for natural exponents `a, b`; the identity holds for every natural `g`, so the primitive-root hypothesis is not needed.

Source: https://math.stackexchange.com/questions/61358
-/

namespace OMA.S_mse_61358

theorem main : ∀ p g a b : ℕ, p.Prime → (g ^ b % p) ^ a % p = (g ^ a % p) ^ b % p := by
  sorry

end OMA.S_mse_61358
