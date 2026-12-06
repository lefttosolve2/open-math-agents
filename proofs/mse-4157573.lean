import OMAStatements.S_mse_4157573
import Mathlib.Tactic

/-!
# Proof for MSE 4157573 (Congruence for Euler odd-perfect-number difference)

We prove `OMA.S_mse_4157573.main`: since `m` is odd, `m^2 ≡ 1 (mod 4)`, and since
`p ≡ 1 (mod 4)`, `p^k ≡ 1 (mod 4)` by induction on `k`. Hence `4 ∣ m^2 - p^k`, so
`m^2 - p^k` cannot equal `6`.
-/

/-- Proves `OMA.S_mse_4157573.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hm_sq : m ^ 2 % 4 = 1 := by
    have hq : m = 2 * ((m - 1) / 2) + 1 := by omega
    set q := (m - 1) / 2
    have hm2 : m ^ 2 = 4 * (q * (q + 1)) + 1 := by
      rw [hq]
      ring
    omega
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ, Int.mul_emod, ih, hp]
        norm_num
  have hmod : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, hm_sq, hpk]
    norm_num
  exact ⟨hmod, by omega⟩
