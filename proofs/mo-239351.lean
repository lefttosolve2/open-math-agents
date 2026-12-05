import OMAStatements.S_mo_239351
import Mathlib

open OMA.S_mo_239351 in
theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have hle : ∀ n : ℕ, q^((n+1)^2) ≤ q^(n+1) := by
    intro n
    apply pow_le_pow_of_le_one h0 h1.le
    nlinarith
  have hs : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right q
  have hs2 : Summable (fun n : ℕ => q^((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _) hle hs
  refine ⟨hs2, ?_⟩
  calc (∑' n : ℕ, q^((n+1)^2)) ≤ ∑' n : ℕ, q^(n+1) := hs2.tsum_le_tsum hle hs
    _ = q/(1-q) := by
      have := tsum_geometric_of_lt_one h0 h1
      simp_rw [pow_succ]
      rw [tsum_mul_right, this]; field_simp
