import Mathlib

/-!
# Multiplicative order of the next prime modulo a primorial

Source: https://mathoverflow.net/questions/364413
Credit: @marcusbuffett

Question (MathOverflow 364413, 2020). Let `q` be a prime and `r` the next prime after `q`.
What is the multiplicative order of `r` modulo the primorial `∏_{p ≤ q, p prime} p`, i.e. the
least `k ≥ 1` with `r^k ≡ 1` modulo that product?

`main` states the answer given on the question: this order is the least common multiple of
the multiplicative orders of `r` modulo the individual primes `p ≤ q`.

Conventions:
* The primorial is Mathlib's `primorial q = ∏_{p ≤ q, p prime} p`.
* "`r` is the next prime after `q`" means `r` is prime, `q < r`, and no prime lies strictly
  between `q` and `r`.
* The multiplicative order of `r` modulo `m` is `orderOf (r : ZMod m)`.
-/

namespace OMA.S_mo_364413

/-- The order of the next prime `r` modulo the primorial of `q` is the lcm of its orders
modulo the primes `p ≤ q`. -/
theorem main :
    ∀ q r : ℕ, q.Prime → r.Prime → q < r → (∀ p, q < p → p < r → ¬ p.Prime) →
      orderOf (r : ZMod (primorial q)) =
        ((Finset.range (q + 1)).filter Nat.Prime).lcm (fun p => orderOf (r : ZMod p)) := by
  sorry

end OMA.S_mo_364413
