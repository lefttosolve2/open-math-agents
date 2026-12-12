import OMAStatements.S_mo_160391

open OMA.S_mo_160391
open Filter Topology

namespace OMA.P_mo_160391

noncomputable def entire (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (1 - z * z - (n : ℂ) * (z + 1))

lemma entire_diff (n : ℕ) : Differentiable ℂ (entire n) := by
  unfold entire
  fun_prop

lemma bound (n : ℕ) (e : ℝ) (z : sector) :
    Real.exp (e * ‖(z : ℂ)‖) * ‖entire n z‖ ≤
      Real.exp (1 + e ^ 2 - (n : ℝ)) := by
  let w : ℂ := z
  change Real.exp (e * ‖w‖) * ‖entire n w‖ ≤ _
  have hs : ‖w‖ < (5 / 4 : ℝ) * w.re := z.property
  have hr : 0 ≤ w.re := by linarith [norm_nonneg w]
  have hsq : ‖w‖ ^ 2 < ((5 / 4 : ℝ) * w.re) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg w) (by positivity)).2 hs
  have hnorm := Complex.sq_norm_sub_sq_re w
  have hquad : ‖w‖ ^ 2 / 4 ≤ w.re * w.re - w.im * w.im := by
    nlinarith [sq_nonneg ‖w‖]
  unfold entire
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hn : 0 ≤ (n : ℝ) * w.re := mul_nonneg (Nat.cast_nonneg n) hr
  nlinarith [sq_nonneg (‖w‖ / 2 - e)]

noncomputable def test (n : ℕ) : SectorTest where
  value z := entire n z
  holomorphic := ⟨entire n, (entire_diff n).differentiableOn, fun _ => rfl⟩
  rapid e _ := ⟨Real.exp (1 + e ^ 2 - (n : ℝ)), bound n e⟩

lemma test_vanishes : VanishesInDecay test := by
  intro e he δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + e ^ 2 - Real.log δ)
  apply eventually_atTop.2
  refine ⟨N, fun n hn z => ?_⟩
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine (bound n e z).trans_lt ?_
  rw [← Real.exp_log hδ, Real.exp_lt_exp]
  linarith

lemma entire_at_neg_one (n : ℕ) : entire n (-1) = 1 := by
  unfold entire
  have h : (1 : ℂ) - (-1) * (-1) - (n : ℂ) * ((-1) + 1) = 0 := by ring
  rw [h, Complex.exp_zero]

end OMA.P_mo_160391

open OMA.P_mo_160391

theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  rintro ⟨L, hcont, hpair⟩
  have ht := hcont test test_vanishes
  have hL : (fun n => L (test n)) = fun _ => (1 : ℂ) := by
    funext n
    rw [hpair (entire n) (test n) (entire_diff n) (fun _ => rfl), entire_at_neg_one]
  rw [hL] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
