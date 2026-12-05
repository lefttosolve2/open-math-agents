import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have hg : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    intro n
    have h1 : q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) :=
      pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
    calc q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := h1
      _ = q * q ^ n := by ring
  have hs : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) hle hg
  refine ⟨hs, ?_⟩
  calc (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
        hs.tsum_le_tsum hle hg
    _ = q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by rw [div_eq_mul_inv]
