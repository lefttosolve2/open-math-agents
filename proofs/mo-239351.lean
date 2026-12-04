import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq₀ hq₁
  have hgeom := summable_geometric_of_lt_one hq₀ hq₁
  have hmajorant : Summable (fun n : ℕ => q * q ^ n) := hgeom.mul_left q
  have hle (n : ℕ) : q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    rw [← pow_succ']
    apply pow_le_pow_of_le_one hq₀ hq₁.le
    simpa only [pow_two] using Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n)
  have hsum : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq₀ _) hle hmajorant
  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
      hsum.tsum_le_tsum hle hmajorant
    _ = q / (1 - q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]
