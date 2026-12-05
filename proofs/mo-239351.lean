import OMAStatements.S_mo_239351
open OMA.S_mo_239351
namespace OMAAux_S_mo_239351

theorem main_aux : ∀ q : ℝ, 0 ≤ q → q < 1 →
    Summable (fun n : ℕ => q^((n+1)^2)) ∧
    (∑' n : ℕ, q^((n+1)^2)) ≤ q/(1-q)  := by
  intro q hq hq1
  have hgeo : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq hq1).mul_right q
  have hle : ∀ n : ℕ, q^((n+1)^2) ≤ q^(n+1) := by
    intro n
    apply pow_le_pow_of_le_one hq hq1.le
    nlinarith
  have hs : Summable (fun n : ℕ => q^((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq _) hle hgeo
  refine ⟨hs, ?_⟩
  refine (hs.tsum_le_tsum hle hgeo).trans_eq ?_
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
  rw [div_eq_inv_mul]
end OMAAux_S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by exact @OMAAux_S_mo_239351.main_aux
