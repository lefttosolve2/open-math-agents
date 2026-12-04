import OMAStatements.S_mse_1667450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1667450.main := by
  intro a b n ha hab hn
  have hba : 0 < b - a := by linarith
  have hb : 0 < b := by linarith
  have hg : (∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)) * (b - a) = b ^ (n + 1) - a ^ (n + 1) := by
    have := geom_sum₂_mul b a (n + 1)
    simpa using this
  have key : (b ^ (n + 1) - a ^ (n + 1)) / (b - a) = ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) := by
    rw [← hg]
    field_simp
  have hle : ∀ i ∈ Finset.range (n + 1), a ^ n ≤ b ^ i * a ^ (n - i) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : a ^ n = a ^ i * a ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab.le i) (by positivity)
  have hge : ∀ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) ≤ b ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : b ^ n = b ^ i * b ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le (n - i)) (by positivity)
  rw [key]
  constructor
  · have h := Finset.sum_lt_sum hle ⟨n, Finset.mem_range.mpr (by omega), by
      rw [Nat.sub_self, pow_zero, mul_one]
      exact pow_lt_pow_left₀ hab ha.le (by omega)⟩
    simpa [Finset.sum_const, Finset.card_range] using h
  · have h := Finset.sum_lt_sum hge ⟨0, Finset.mem_range.mpr (by omega), by
      rw [pow_zero, one_mul, Nat.sub_zero]
      exact pow_lt_pow_left₀ hab ha.le (by omega)⟩
    simpa [Finset.sum_const, Finset.card_range] using h
