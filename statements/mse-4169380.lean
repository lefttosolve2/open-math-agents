import Mathlib

/-!
# m ~ n iff gcd(m,n) = m is not an equivalence relation on Z

The question asks to show that the relation `m ∼ n` if `gcd(m, n) = m` on `ℤ` is not an equivalence relation.
Formalized here: `fun m n : ℤ => (Int.gcd m n : ℤ) = m` is not an `Equivalence`.

Source: https://math.stackexchange.com/questions/4169380
-/

namespace OMA.S_mse_4169380

theorem main : ¬ Equivalence (fun m n : ℤ => (Int.gcd m n : ℤ) = m) := by
  sorry

end OMA.S_mse_4169380
