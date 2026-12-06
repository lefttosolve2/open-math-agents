import OMAStatements.S_mse_4499061
import Mathlib.Tactic

/-!
# Proof for MSE 4499061 (Factoring 2^p - 1 - 2^(p-1) for odd prime p)

We prove `OMA.S_mse_4499061.main`: writing `p = 2 * k + 1` with `k ≥ 1`, we verify
`(2^p - 1) - 2^(p-1) = (2^k + 1) * (2^k - 1)`, their difference is `2`, and they are
coprime since `2^k - 1` is odd.
-/

/-- Proves `OMA.S_mse_4499061.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  set k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2
    · exact hodd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hk1 : 1 ≤ k := by omega
  have hp_eq : p = k * 2 + 1 := by omega
  have hp1_eq : p - 1 = k * 2 := by omega
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hpow_p : 2 ^ p = 2 * (2 ^ k) ^ 2 := by
    rw [hp_eq, pow_succ', pow_mul]
  have hpow_p1 : 2 ^ (p - 1) = (2 ^ k) ^ 2 := by
    rw [hp1_eq, pow_mul]
  refine ⟨?_, by omega, ?_⟩
  · rw [hpow_p, hpow_p1]
    set m : ℕ := 2 ^ k
    have hm1 : 1 ≤ m := by omega
    have hm_ge4 : 4 ≤ m ^ 2 := by nlinarith
    have hm_sq : m ^ 2 ≤ 2 * m ^ 2 - 1 := by omega
    have hm_sq2 : 1 ≤ 2 * m ^ 2 := by omega
    zify [hm1, hm_sq, hm_sq2]
    ring
  · have hsum : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
    rw [hsum, Nat.coprime_self_add_left]
    have hdvd2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have hnot2 : ¬ 2 ∣ 2 ^ k - 1 := by
      rcases hdvd2 with ⟨m, hm⟩
      omega
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
