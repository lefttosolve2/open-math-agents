import OMAStatements.S_mo_257897
import Mathlib

namespace OMA.P_mo_257897
open OMA.S_mo_257897 Set Filter Topology

private lemma hasDerivAt_const_on_Ioo_eq {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt g 0 x) :
    ∀ x ∈ Ioo 0 Real.pi, g x = g (Real.pi / 2) := by
  have hcont : ContinuousOn g (Ioo 0 Real.pi) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  intro x hx
  rcases lt_trichotomy x (Real.pi / 2) with hlt | rfl | hgt
  · have hsub : Icc x (Real.pi / 2) ⊆ Ioo 0 Real.pi :=
      fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hpi2.2⟩
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
      (hcont.mono hsub) (fun z hz => hg z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
    have hne : Real.pi / 2 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hdiff : g (Real.pi / 2) - g x = 0 := by
      have hmul := congrArg (fun t => t * (Real.pi / 2 - x)) hc
      simpa [div_mul_cancel₀ _ hne] using hmul.symm
    linarith
  · rfl
  · have hsub : Icc (Real.pi / 2) x ⊆ Ioo 0 Real.pi :=
      fun z hz => ⟨lt_of_lt_of_le hpi2.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hgt
      (hcont.mono hsub) (fun z hz => hg z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
    have hne : x - Real.pi / 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have hdiff : g x - g (Real.pi / 2) = 0 := by
      have hmul := congrArg (fun t => t * (x - Real.pi / 2)) hc
      simpa [div_mul_cancel₀ _ hne] using hmul.symm
    linarith

private lemma no_zero_dirichlet_mode : ¬ ∃ u, Mode (fun _ => 1) D 0 u := by
  rintro ⟨u, hcont, ⟨x0, hx0, hne⟩, ⟨hu0, hupi⟩, hdiff⟩
  have hderiv1 : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (fun y => deriv u y) 0 x := by
    intro x hx
    have h := (hdiff x hx).2
    simpa using h
  set c : ℝ := deriv u (Real.pi / 2)
  have hc_eq : ∀ x ∈ Ioo 0 Real.pi, deriv u x = c :=
    hasDerivAt_const_on_Ioo_eq hderiv1
  let v : ℝ → ℝ := fun y => u y - c * y
  have hv_cont : ContinuousOn v (Icc 0 Real.pi) :=
    hcont.sub (continuous_const.mul continuous_id).continuousOn
  have hv_deriv : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt v 0 x := by
    intro x hx
    have hu := ((hdiff x hx).1.hasDerivAt)
    rw [hc_eq x hx] at hu
    have hlin : HasDerivAt (fun y => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsub : HasDerivAt (fun y => u y - c * y) (c - c) x := hu.sub hlin
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) Real.pi_pos
    hv_cont (fun z hz => hv_deriv z hz)
  have hpi_ne : Real.pi - 0 ≠ 0 := sub_ne_zero.mpr Real.pi_pos.ne'
  have hv_pi : v Real.pi - v 0 = 0 := by
    have hmul := congrArg (fun t => t * (Real.pi - 0)) hξ
    simpa [div_mul_cancel₀ _ hpi_ne] using hmul.symm
  have hc0 : c = 0 := by
    have h0 : v 0 = 0 := by simp [v, hu0]
    have hpi : v Real.pi = - (c * Real.pi) := by simp [v, hupi]
    rw [h0, hpi] at hv_pi
    have hmul0 : c * Real.pi = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right Real.pi_pos.ne'
  have hsub0 : Icc 0 x0 ⊆ Icc 0 Real.pi :=
    fun z hz => ⟨hz.1, le_trans hz.2 (le_of_lt hx0.2)⟩
  have hsub0_oo : Ioo 0 x0 ⊆ Ioo 0 Real.pi :=
    fun z hz => ⟨hz.1, lt_trans hz.2 hx0.2⟩
  obtain ⟨η, -, hη⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) hx0.1
    (hv_cont.mono hsub0) (fun z hz => hv_deriv z (hsub0_oo hz))
  have hx0_ne : x0 - 0 ≠ 0 := sub_ne_zero.mpr hx0.1.ne'
  have hv_x0 : v x0 - v 0 = 0 := by
    have hmul := congrArg (fun t => t * (x0 - 0)) hη
    rw [div_mul_cancel₀ _ hx0_ne] at hmul
    linarith
  have hux0 : u x0 = 0 := by
    have h0 : v 0 = 0 := by simp [v, hu0]
    have hx : v x0 = u x0 := by simp [v, hc0]
    linarith
  exact hne hux0

theorem proof_main : ∃ (k : ℝ → ℝ) (kn : ℕ → ℝ → ℝ),
    (∀ x, k x = 1) ∧ (∀ n, kn n = k) ∧
    (∀ n, Mode (kn n) N 0 (fun _ => 1)) ∧ Mode k D 1 Real.sin ∧
    (¬ ∃ u, Mode k D 0 u) ∧ (¬ ∃ a, Mode k D a (fun _ => 1)) ∧
    ¬ ∃ a u, Mode k D a u ∧ Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 a) := by
  refine ⟨fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨continuousOn_const, ?_, ⟨hasDerivAt_const 0 1, hasDerivAt_const Real.pi 1⟩, ?_⟩
    · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_ne_zero⟩
    · intro x _
      refine ⟨differentiableAt_const 1, ?_⟩
      simpa [deriv_const] using hasDerivAt_const x (0 : ℝ)
  · refine ⟨Real.continuous_sin.continuousOn, ?_, ⟨Real.sin_zero, Real.sin_pi⟩, ?_⟩
    · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
    · intro x _
      refine ⟨Real.differentiableAt_sin, ?_⟩
      have hfn : (fun y => (1 : ℝ) * deriv Real.sin y) = Real.cos := by
        funext y
        simp [Real.deriv_sin]
      rw [hfn]
      simpa using Real.hasDerivAt_cos x
  · exact no_zero_dirichlet_mode
  · rintro ⟨a, -, -, ⟨h0, -⟩, -⟩
    norm_num at h0
  · rintro ⟨a, u, hmode, htend⟩
    have ha : a = 0 := (tendsto_const_nhds_iff.mp htend).symm
    subst ha
    exact no_zero_dirichlet_mode ⟨u, hmode⟩

end OMA.P_mo_257897

theorem OMA.solution : type_of% @OMA.S_mo_257897.main := OMA.P_mo_257897.proof_main
