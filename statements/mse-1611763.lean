import Mathlib

/-!
# A prime p with p² dividing 2^(p-1) - 1

The question asks whether there is a prime `p` with `p² ∣ 2^(p-1) − 1`.
Formalized here: yes, `p = 1093` (a Wieferich prime).

Source: https://math.stackexchange.com/questions/1611763
-/

namespace OMA.S_mse_1611763

theorem main : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  sorry

end OMA.S_mse_1611763
