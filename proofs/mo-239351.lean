import OMAStatements.S_mo_239351
import Mathlib

open OMA.S_mo_239351


theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have hg' : (fun n : ℕ => q^(n+1)) = fun n => q * q^n := funext fun n => by ring
  have hg : Summable (fun n : ℕ => q^(n+1)) := by
    rw [hg']; exact (summable_geometric_of_lt_one h0 h1).mul_left q
  have hle : ∀ n : ℕ, q^((n+1)^2) ≤ q^(n+1) := fun n => pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  have hs : Summable (fun n : ℕ => q^((n+1)^2)) := Summable.of_nonneg_of_le (fun n => by positivity) hle hg
  refine ⟨hs, ?_⟩
  calc ∑' n : ℕ, q^((n+1)^2) ≤ ∑' n : ℕ, q^(n+1) := Summable.tsum_le_tsum hle hs hg
    _ = q/(1-q) := by
      rw [hg', tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]
