import OMAStatements.S_mo_414497
import Mathlib

open OMA.S_mo_414497

theorem OMA.solution : type_of% @OMA.S_mo_414497.main := by
  intro x k hx hk
  have hx0 : 0 < x := by linarith
  have hr : ‖x⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hx0]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * (x⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hs1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) := by
    have := (summable_nat_add_iff 1).2 hs
    refine this.congr (fun n => ?_)
    simp [div_eq_mul_inv, inv_pow]
  have hle : ∀ n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by
    intro n
    have h1 : ((Nat.totient (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (n + 1)
    have h2 : ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k ≤ (((n + 1 : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hs0 : Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hs1
  exact ⟨hs0, hs1, hs0.tsum_le_tsum hle hs1⟩
