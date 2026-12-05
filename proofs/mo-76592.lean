import OMAStatements.S_mo_76592
import Mathlib

private lemma term_bound (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have h := Real.abs_sin_le_abs (x := x / 2)
  rw [abs_div] at h
  norm_num at h ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  let z : α → ℂ := fun i => Complex.exp (Complex.I * θ i)
  have hsum : ‖(∑ i ∈ S, z i) - S.card‖ ≤ ∑ i ∈ S, |θ i| := by
    calc
      ‖(∑ i ∈ S, z i) - S.card‖ = ‖∑ i ∈ S, (z i - 1)‖ := by simp [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ S, ‖z i - 1‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, |θ i| := Finset.sum_le_sum fun i _ => term_bound (θ i)
  have h := norm_sub_norm_le (S.card : ℂ) (∑ i ∈ S, z i)
  rw [Complex.norm_natCast, norm_sub_rev] at h
  change (S.card : ℝ) - _ ≤ ‖∑ i ∈ S, z i‖
  linarith
