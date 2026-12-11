import OMAStatements.S_mo_411911
import Mathlib

open Set
open scoped ContDiff Laplacian

lemma mo411911_psi_d1 (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos ((y - Real.pi / 2) / 2))
      (-(1 / 2) * Real.sin ((x - Real.pi / 2) / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - Real.pi / 2) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).sub_const (Real.pi / 2)).div_const 2
  have h2 := (Real.hasDerivAt_cos ((x - Real.pi / 2) / 2)).comp x h1
  rw [show -(1 / 2) * Real.sin ((x - Real.pi / 2) / 2)
    = -Real.sin ((x - Real.pi / 2) / 2) * (1 / 2) by ring]
  exact h2

lemma mo411911_psi_d2 (x : ℝ) :
    HasDerivAt (fun y : ℝ => -(1 / 2) * Real.sin ((y - Real.pi / 2) / 2))
      (-(1 / 4) * Real.cos ((x - Real.pi / 2) / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - Real.pi / 2) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).sub_const (Real.pi / 2)).div_const 2
  have h2 := ((Real.hasDerivAt_sin ((x - Real.pi / 2) / 2)).comp x h1).const_mul (-(1 / 2) : ℝ)
  rw [show -(1 / 4) * Real.cos ((x - Real.pi / 2) / 2)
    = -(1 / 2) * (Real.cos ((x - Real.pi / 2) / 2) * (1 / 2)) by ring]
  exact h2

lemma mo411911_lap_psi (x : ℝ) :
    (Δ (fun y : ℝ => Real.cos ((y - Real.pi / 2) / 2))) x
      = -(1 / 4) * Real.cos ((x - Real.pi / 2) / 2) := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv (fun y : ℝ => Real.cos ((y - Real.pi / 2) / 2))
      = fun y : ℝ => -(1 / 2) * Real.sin ((y - Real.pi / 2) / 2) :=
    funext fun y => (mo411911_psi_d1 y).deriv
  rw [this]
  exact (mo411911_psi_d2 x).deriv

lemma mo411911_lap_sin (x : ℝ) : (Δ Real.sin) x = -Real.sin x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411911.main) := by
  intro h
  have hpi := Real.pi_pos
  have key := h ℝ (Ioo 0 Real.pi) (fun _ => 1 / 4) Real.sin
    (fun y : ℝ => Real.cos ((y - Real.pi / 2) / 2)) (3 / 4)
    isOpen_Ioo (isConnected_Ioo hpi) (Metric.isBounded_Ioo 0 Real.pi)
    contDiffOn_const (fun _ _ => by norm_num)
    Real.contDiff_sin.contDiffOn Real.continuous_sin.continuousOn
    (fun x hx => Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    (fun x hx => by
      rw [frontier_Ioo hpi] at hx
      rcases hx with rfl | hx
      · exact Real.sin_zero
      · rw [mem_singleton_iff] at hx; rw [hx]; exact Real.sin_pi)
    (by norm_num)
    (fun x _ => by rw [mo411911_lap_sin]; ring)
    (Real.contDiff_cos.comp (by fun_prop)).contDiffOn
    (by fun_prop)
    (fun x _ => by rw [mo411911_lap_psi]; ring)
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h1 : (1 : ℝ) ≤ sSup ((fun x : ℝ => |Real.cos ((x - Real.pi / 2) / 2)|) '' Ioo 0 Real.pi) := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact Real.abs_cos_le_one _
    · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp
  have h2 : sSup ((fun x : ℝ => |Real.cos ((x - Real.pi / 2) / 2)|) '' frontier (Ioo 0 Real.pi))
      ≤ Real.sqrt 2 / 2 := by
    rw [frontier_Ioo hpi]
    apply csSup_le
    · exact ⟨_, 0, by simp, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have e1 : (0 - Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
      have e2 : (Real.pi - Real.pi / 2) / 2 = Real.pi / 4 := by ring
      have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
      rcases hx with rfl | hx
      · simp only []
        rw [e1, Real.cos_neg, Real.cos_pi_div_four, abs_of_nonneg hpos]
      · rw [mem_singleton_iff] at hx
        simp only [hx]
        rw [e2, Real.cos_pi_div_four, abs_of_nonneg hpos]
  have h3 := h1.trans (key.le.trans h2)
  linarith
