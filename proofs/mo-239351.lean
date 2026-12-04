import OMAStatements.S_mo_239351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have hcmp : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    intro n
    have h : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    calc q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq0 hq1.le h
      _ = q * q ^ n := pow_succ' q n
  have hgeo : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hsum : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) hcmp hgeo
  refine ⟨hsum, ?_⟩
  have hle : (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
    hsum.tsum_le_tsum hcmp hgeo
  have hval : (∑' n : ℕ, q * q ^ n) = q / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [hval] at hle
  exact hle
