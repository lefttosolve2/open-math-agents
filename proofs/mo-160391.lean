import OMAStatements.S_mo_160391
import Mathlib

-- Problem: mo-160391
-- Upstream: https://mathoverflow.net/questions/160391
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_160391
open OMA.S_mo_160391 Filter Topology

noncomputable def F (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (1 - z * z - (n : ℂ) * (z + 1))

lemma F_diff (n : ℕ) : Differentiable ℂ (F n) := by
  unfold F
  fun_prop

lemma weighted_bound (n : ℕ) (ε : ℝ) (z : sector) :
    Real.exp (ε * ‖(z : ℂ)‖) * ‖F n z‖ ≤ Real.exp (1 + ε ^ 2 - n) := by
  have hs : ‖(z : ℂ)‖ < (5 / 4 : ℝ) * (z : ℂ).re := z.property
  have hr : 0 ≤ (z : ℂ).re := by
    linarith [norm_nonneg (z : ℂ)]
  have hs' : (4 / 5 : ℝ) * ‖(z : ℂ)‖ ≤ (z : ℂ).re := by linarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (4 / 5 : ℝ) * ‖(z : ℂ)‖) hr).2 hs'
  have hnorm := Complex.sq_norm (z : ℂ)
  rw [Complex.normSq_apply] at hnorm
  have hzz : ‖(z : ℂ)‖ ^ 2 / 4 ≤ ((z : ℂ) * (z : ℂ)).re := by
    rw [Complex.mul_re]
    nlinarith [sq_nonneg ‖(z : ℂ)‖]
  rw [F, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.add_re, zero_mul, sub_zero]
  have hn : 0 ≤ (n : ℝ) * (z : ℂ).re := mul_nonneg (Nat.cast_nonneg n) hr
  nlinarith [sq_nonneg (‖(z : ℂ)‖ / 2 - ε), hzz]

noncomputable def tests (n : ℕ) : SectorTest where
  value z := F n z
  holomorphic := ⟨F n, (F_diff n).differentiableOn, fun _ => rfl⟩
  rapid ε _ := ⟨Real.exp (1 + ε ^ 2 - n), fun z => weighted_bound n ε z⟩

lemma tests_decay : VanishesInDecay tests := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + ε ^ 2 - Real.log δ)
  filter_upwards [eventually_ge_atTop N] with n hn z
  have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine (weighted_bound n ε z).trans_lt ?_
  rw [← Real.exp_log hδ]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma F_eval (n : ℕ) : F n (-1) = 1 := by
  simp [F]

end OMA.Aux_mo_160391

theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  open OMA.S_mo_160391 OMA.Aux_mo_160391 Filter Topology in
  intro ⟨L, hcont, heval⟩
  have h := hcont tests tests_decay
  have heq : (fun n => L (tests n)) = fun _ : ℕ => (1 : ℂ) := by
    funext n
    rw [heval (F n) (tests n) (F_diff n) (fun _ => rfl), F_eval]
  rw [heq] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
