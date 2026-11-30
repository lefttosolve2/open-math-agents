import OMAStatements.S_mo_414497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414497.main := by
  intro x k hx hk
  have hx0 : 0 < x := by linarith
  have hr : ‖(1 / x : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one hx0]
    linarith
  have h0 : Summable (fun n : ℕ => ((n : ℝ)) ^ k * (1 / x) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) := by
    have h := (summable_nat_add_iff 1).mpr h0
    refine h.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hle : ∀ n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1) ≤
      (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by
    intro n
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.totient_le (n + 1)
  have h2 : Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle h1
  exact ⟨h2, h1, Summable.tsum_le_tsum hle h2 h1⟩
