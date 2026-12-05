import Mathlib

/-!
# If a and b are coprime and p^k divides ab, then p^k divides a or b

The question: let `p` be a prime and `a, b` coprime. Prove that if `p^k ∣ ab` then `p^k ∣ a` or `p^k ∣ b`. The source takes `k` positive; the statement holds for every `k`. Since `a, b` are coprime, `p` misses one of them, and `p^k` is coprime to that one.

Source: https://math.stackexchange.com/questions/4290516
-/

namespace OMA.S_mse_4290516

theorem main : ∀ p k a b : ℕ, p.Prime → Nat.Coprime a b → p ^ k ∣ a * b → p ^ k ∣ a ∨ p ^ k ∣ b := by
  sorry

end OMA.S_mse_4290516
