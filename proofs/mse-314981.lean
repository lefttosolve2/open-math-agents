import OMAStatements.S_mse_314981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_314981.main := by
  refine ⟨fun i => Real.exp (-(1 / 2 : ℝ) ^ (i + 1)), fun n => ⟨Real.exp_pos _, ?_⟩, Real.exp (-1), Real.exp_pos _, ?_⟩
  · show Real.exp (-(1 / 2 : ℝ) ^ (n + 1)) < 1
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    linarith
  · have hp : ∀ n : ℕ, ∏ i ∈ Finset.range n, Real.exp (-(1 / 2 : ℝ) ^ (i + 1)) = Real.exp (-(1 - (1 / 2 : ℝ) ^ n)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih, ← Real.exp_add]
        congr 1
        ring
    have g1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have g2 : Filter.Tendsto (fun n : ℕ => -(1 - (1 / 2 : ℝ) ^ n)) Filter.atTop (nhds (-(1 - 0))) :=
      (tendsto_const_nhds.sub g1).neg
    have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (-(1 - (1 / 2 : ℝ) ^ n))) Filter.atTop (nhds (Real.exp (-(1 - 0)))) :=
      (Real.continuous_exp.tendsto _).comp g2
    rw [sub_zero] at hlim
    exact hlim.congr (fun n => (hp n).symm)
