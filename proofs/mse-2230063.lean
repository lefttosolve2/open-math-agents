import OMAStatements.S_mse_2230063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2230063.main := by
  rintro ⟨L, hL⟩
  have hlin : Filter.Tendsto (fun n : ℕ => -(2 * Real.pi) * (n : ℝ)) Filter.atTop Filter.atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  have hu : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * Real.pi) * n)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp hlin, Filter.Eventually.of_forall (fun n => Real.exp_pos _)⟩
  have hv : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * Real.pi) * n + Real.pi / 2)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot_add_const_right _ _ hlin),
      Filter.Eventually.of_forall (fun n => Real.exp_pos _)⟩
  have e1 : ∀ n : ℕ, Real.sin (Real.log (Real.exp (-(2 * Real.pi) * n))) = 0 := by
    intro n
    rw [Real.log_exp, neg_mul, Real.sin_neg, neg_eq_zero,
      show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have e2 : ∀ n : ℕ, Real.sin (Real.log (Real.exp (-(2 * Real.pi) * n + Real.pi / 2))) = 1 := by
    intro n
    rw [Real.log_exp, Real.sin_add_pi_div_two, neg_mul, Real.cos_neg,
      show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi n
  have h1 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds L) := (hL.comp hu).congr (fun n => e1 n)
  have h2 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds L) := (hL.comp hv).congr (fun n => e2 n)
  have hL0 := tendsto_nhds_unique tendsto_const_nhds h1
  have hL1 := tendsto_nhds_unique tendsto_const_nhds h2
  linarith
