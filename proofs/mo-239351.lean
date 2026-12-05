import OMAStatements.S_mo_239351
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq hq1
  have hgeom : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    intro n
    have hpow : (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
    have h1 : q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) :=
      pow_le_pow_of_le_one hq hq1.le hpow
    rw [pow_succ' q n] at h1
    exact h1
  have hsum : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq _) hle hgeom
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' n : ℕ, q ^ ((n + 1) ^ 2) ≤ ∑' n : ℕ, q * q ^ n :=
    hsum.tsum_le_tsum hle hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1] at htsum_le
  simpa [div_eq_mul_inv] using htsum_le
