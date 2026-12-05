import OMAStatements.S_mse_1542583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1542583.main := by
  intro p hp h17
  have key : ∀ m : ℕ, p ^ 32 % m = 1 % m → m ∣ p ^ 32 - 1 := fun m h =>
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))).mp h.symm
  have nd : ∀ q : ℕ, q ≤ 17 → 1 < q → p % q ≠ 0 := by
    intro q hq hq1 h
    have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)
    omega
  have d64 : 64 ∣ p ^ 32 - 1 := by
    apply key
    have h2 := nd 2 (by norm_num) (by norm_num)
    rw [Nat.pow_mod]
    have hlt : p % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have hodd : p % 64 % 2 = 1 := by omega
    generalize p % 64 = r at hlt hodd ⊢
    interval_cases r <;> first | omega | norm_num
  have d3 : 3 ∣ p ^ 32 - 1 := by
    apply key
    have h3 := nd 3 (by norm_num) (by norm_num)
    rw [Nat.pow_mod]
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize p % 3 = r at hlt h3 ⊢
    interval_cases r <;> first | omega | norm_num
  have d5 : 5 ∣ p ^ 32 - 1 := by
    apply key
    have h5 := nd 5 (by norm_num) (by norm_num)
    rw [Nat.pow_mod]
    have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize p % 5 = r at hlt h5 ⊢
    interval_cases r <;> first | omega | norm_num
  have d17 : 17 ∣ p ^ 32 - 1 := by
    apply key
    have h17' := nd 17 (by norm_num) (by norm_num)
    rw [Nat.pow_mod]
    have hlt : p % 17 < 17 := Nat.mod_lt _ (by norm_num)
    generalize p % 17 = r at hlt h17' ⊢
    interval_cases r <;> first | omega | norm_num
  have a1 : 5 * 17 ∣ p ^ 32 - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 d17
  have a2 : 3 * (5 * 17) ∣ p ^ 32 - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 a1
  have a3 : 64 * (3 * (5 * 17)) ∣ p ^ 32 - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d64 a2
  have e : (16320 : ℕ) = 64 * (3 * (5 * 17)) := by norm_num
  rw [e]
  exact a3
