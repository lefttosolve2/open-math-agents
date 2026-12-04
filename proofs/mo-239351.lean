import OMAStatements.S_mo_239351

namespace OMA.P_mo_239351
open OMA.S_mo_239351

theorem solution : ∀ q : ℝ, 0 ≤ q → q < 1 →
    Summable (fun n : ℕ => q^((n+1)^2)) ∧
    (∑' n : ℕ, q^((n+1)^2)) ≤ q/(1-q) := by
  intro q hq hq1
  have hgeom : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    intro n
    have hexp : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    calc q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq (le_of_lt hq1) hexp
      _ = q * q ^ n := by rw [pow_succ']
  have hsum : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq _) hle hgeom
  refine ⟨hsum, ?_⟩
  calc (∑' n : ℕ, q ^ ((n + 1) ^ 2))
      ≤ ∑' n : ℕ, q * q ^ n := hsum.tsum_le_tsum hle hgeom
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq hq1]
    _ = q / (1 - q) := by rw [div_eq_mul_inv]

end OMA.P_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := OMA.P_mo_239351.solution
