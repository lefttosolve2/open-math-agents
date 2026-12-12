import OMAStatements.S_mse_311239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311239.main := by
  intro n
  have key : ∀ m : ℕ, 2 ^ m * ∏ i ∈ Finset.Icc 1 m, (2 * i - 1) = Nat.factorial m * Nat.centralBinom m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), pow_succ, Nat.factorial_succ]
      have hc := Nat.succ_mul_centralBinom_succ k
      have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [e]
      calc 2 ^ k * 2 * ((∏ i ∈ Finset.Icc 1 k, (2 * i - 1)) * (2 * k + 1))
          = (2 ^ k * ∏ i ∈ Finset.Icc 1 k, (2 * i - 1)) * (2 * (2 * k + 1)) := by ring
        _ = Nat.factorial k * Nat.centralBinom k * (2 * (2 * k + 1)) := by rw [ih]
        _ = Nat.factorial k * ((k + 1) * Nat.centralBinom (k + 1)) := by rw [hc]; ring
        _ = (k + 1) * Nat.factorial k * Nat.centralBinom (k + 1) := by ring
  rw [key]
  exact Dvd.intro _ rfl
