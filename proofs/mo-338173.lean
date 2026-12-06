import OMAStatements.S_mo_338173
import Mathlib

/-!
# Proof of mo-338173

Proves that the Newton-recursion sequence `P e1 e2 e3 (n - 1)` equals
`x^n + y^n + z^n` for all `n ≥ 1` by strong induction on `k = n - 1`, checking
the base cases `k = 0, 1, 2` directly and using the cubic identity
`t^(k+4) = e1 * t^(k+3) - e2 * t^(k+2) + e3 * t^(k+1)` in the inductive step.
-/

namespace OMA.P_mo_338173

open OMA.S_mo_338173

private lemma P_eq_pow_sum (x y z : ℤ) (k : ℕ) :
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
      x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | _ | k
      · simp [P]
      · simp [P]; ring
      · simp [P]; ring
      · rw [P, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        ring

theorem main_proof : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by
  intro x y z n hn
  have heq := P_eq_pow_sum x y z (n - 1)
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [h1] using heq

end OMA.P_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := OMA.P_mo_338173.main_proof
