import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have hgeom : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    intro n
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 (le_of_lt hq1) (by nlinarith)
  have hsum : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) hle hgeom
  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
      hsum.tsum_le_tsum hle hgeom
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := div_eq_mul_inv q (1 - q) |>.symm
