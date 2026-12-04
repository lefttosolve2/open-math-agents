import OMAStatements.S_mo_479063
import Mathlib

open Nat in
/-- The double family: `f n m = (1/(m+1))^(2(n+1)) / (2(n+1))!`. -/
noncomputable def OMA.f479063 (n m : ℕ) : ℝ :=
  (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

theorem OMA.nn479063 (n m : ℕ) : 0 ≤ OMA.f479063 n m := by
  unfold OMA.f479063
  positivity

theorem OMA.sumpow479063 (k : ℕ) (hk : 1 < k) :
    Summable fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)
  have e : (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ k) = fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ)) ^ k := by
    funext m
    push_cast
    rw [one_div_pow]
  rw [e]
  exact h

theorem OMA.hm479063 (m : ℕ) :
    HasSum (fun n => OMA.f479063 n m) (Real.cosh (1 / ((m : ℝ) + 1)) - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh (1 / ((m : ℝ) + 1)))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  exact h

theorem OMA.hn479063 (n : ℕ) : Summable fun m => OMA.f479063 n m :=
  (OMA.sumpow479063 (2 * (n + 1)) (by omega)).div_const _

theorem OMA.bound479063 (n : ℕ) :
    ∑' m, OMA.f479063 n m ≤ (∑' m : ℕ, (1 / ((m : ℝ) + 1)) ^ 2) * (1 ^ n / (n.factorial : ℝ)) := by
  rw [← tsum_mul_right]
  refine (OMA.hn479063 n).tsum_le_tsum (fun m => ?_) ((OMA.sumpow479063 2 (by norm_num)).mul_right _)
  unfold OMA.f479063
  have hb0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hb1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 : (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) ≤ (1 / ((m : ℝ) + 1)) ^ 2 :=
    pow_le_pow_of_le_one hb0 hb1 (by omega)
  have h2 : (n.factorial : ℝ) ≤ ((2 * (n + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h3 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [one_pow, mul_one_div]
  exact div_le_div₀ (pow_nonneg hb0 2) h1 h3 h2

theorem OMA.summ479063 : Summable (Function.uncurry OMA.f479063) := by
  refine (summable_prod_of_nonneg (fun p => OMA.nn479063 p.1 p.2)).2 ⟨fun n => OMA.hn479063 n, ?_⟩
  exact Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => OMA.nn479063 n m)
    OMA.bound479063 ((Real.summable_pow_div_factorial 1).mul_left _)

theorem OMA.zeta479063 (n : ℕ) :
    riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ)
      = ((∑' m, OMA.f479063 n m : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  have e : (fun j : ℕ => 1 / (j : ℂ) ^ (2 * (n + 1)))
      = fun j : ℕ => (((1 / (j : ℝ) ^ (2 * (n + 1)) : ℝ)) : ℂ) := by
    funext j
    push_cast
    rfl
  have hs : Summable fun j : ℕ => 1 / (j : ℝ) ^ (2 * (n + 1)) :=
    Real.summable_one_div_nat_pow.2 (by omega)
  have h2 : ∑' j : ℕ, 1 / (j : ℝ) ^ (2 * (n + 1)) = ∑' m : ℕ, (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) := by
    rw [hs.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * (n + 1)) = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega), div_zero]
    rw [h0, zero_add]
    refine tsum_congr fun m => ?_
    push_cast
    rw [one_div_pow]
  rw [e, ← Complex.ofReal_tsum, h2]
  unfold OMA.f479063
  rw [tsum_div_const]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  show ∑' n : ℕ, riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
      ((∑' n : ℕ, (Real.cosh (1 / ((n : ℝ) + 1)) - 1) : ℝ) : ℂ)
  rw [tsum_congr OMA.zeta479063, ← Complex.ofReal_tsum]
  congr 1
  rw [← OMA.summ479063.tsum_comm]
  exact tsum_congr fun m => (OMA.hm479063 m).tsum_eq
