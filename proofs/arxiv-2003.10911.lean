import OMAStatements.S_arxiv_2003_10911
import Mathlib

private lemma factorB (x : ℝ) (hx : 0 ≤ x) (h : 2*x ≤ 1) : Real.exp (- (2*x)) ≤ 1-x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have H := Real.add_one_le_exp (2*x)
  calc
    1 ≤ (1-x)*(2*x+1) := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by linarith)

private lemma boundsB (n q : ℕ) (h : 2*q ≤ n) : (n:ℝ)^q * Real.exp (-((q:ℝ)^2/n)) ≤ (n.descFactorial q:ℝ) ∧ (n.descFactorial q:ℝ) ≤ (n:ℝ)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hq : q ≤ n := by omega
    have ht : (2:ℝ)*q ≤ n := by exact_mod_cast (show 2*q ≤ n by omega)
    have hf := factorB ((q:ℝ)/n) (by positivity) (by rw [← mul_div_assoc, div_le_iff₀ hn]; linarith)
    have hf' : (n:ℝ)*Real.exp (- (2*(q/n:ℝ))) ≤ n-q := by
      have hh := mul_le_mul_of_nonneg_left hf hn.le
      field_simp [hn.ne'] at hh ⊢
      nlinarith
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hq, pow_succ, Nat.cast_succ]
    constructor
    · calc
        _ ≤ ((n:ℝ)^q*n)*Real.exp (-((q:ℝ)^2/n) + -(2*(q/n:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          field_simp [hn.ne']; nlinarith
        _ = ((n:ℝ)*Real.exp (-(2*(q/n:ℝ))))*((n:ℝ)^q*Real.exp (-((q:ℝ)^2/n))) := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul hf' hl (by positivity) (by apply sub_nonneg.mpr; exact_mod_cast hq)
    · rw [mul_comm ((n:ℝ)^q)]
      exact mul_le_mul (by simp) hu (by positivity) hn.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q h
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity), boundsB n q h⟩
  linarith [Real.add_one_le_exp (-((q:ℝ)^2/n))]
