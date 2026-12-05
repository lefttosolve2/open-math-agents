import OMAStatements.S_mo_224713
import Mathlib

-- Proof against a statement another account has sent (pull request 139905); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set r := Real.exp (-a) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  set f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hf
  have hexp : ∀ n : ℕ, Real.exp (-a * n) = r ^ n := by
    intro n; rw [hr, ← Real.exp_nat_mul]; ring_nf
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ r ^ n := by
    intro n
    simp only [hf, norm_mul]
    have h1 : ‖((Real.exp (-a * n) : ℝ) : ℂ)‖ = r ^ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : ‖((n : ℂ) + 1) ^ (-s)‖ ≤ 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · simp only [Complex.neg_re]; linarith
    rw [h1]
    calc r ^ n * ‖((n : ℂ) + 1) ^ (-s)‖ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = r ^ n := mul_one _
  have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hsum : Summable f := Summable.of_norm_bounded hgeo hnorm
  have hf0 : f 0 = 1 := by simp [hf]
  have hsplit : (∑' n, f n) - 1 = ∑' n, f (n + 1) := by
    rw [hsum.tsum_eq_zero_add, hf0]; ring
  have hbound : ‖(∑' n, f n) - 1‖ ≤ r / (1 - r) := by
    rw [hsplit]
    have hs1 : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := (summable_nat_add_iff 1).mpr hgeo
    calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' n, r ^ (n + 1) := Summable.tsum_le_tsum (fun n => hnorm (n + 1)) hs1.norm hg1
      _ = r / (1 - r) := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1]
        field_simp
  refine ⟨hsum, hbound, fun hlog h0 => ?_⟩
  have hrhalf : r < 1 / 2 := by
    rw [hr]
    have : Real.exp (-a) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    linarith
  have hlt : r / (1 - r) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rw [h0, zero_sub, norm_neg, norm_one] at hbound
  linarith
