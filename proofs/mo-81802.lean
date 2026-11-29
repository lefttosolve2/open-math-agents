import OMAStatements.S_mo_81802
import Mathlib

namespace OMA.P_mo_81802

open OMA.S_mo_81802 Set

private theorem main : ¬ ∃ (g : E → E) (C : ℝ), 0 < C ∧ ContDiff ℝ ⊤ g ∧
    (∀ x, ‖x‖ ≤ 1 → g x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → g x = x) ∧
    (∀ (x : E) (j : Fin 3),
      (∑ k : Fin 3, |fderiv ℝ (diagDeriv g k) x (axis j)|) ≤
        C * ∑ i : Fin 3, |diagDeriv g i x|) := by
  rintro ⟨g, C, _, hg, hzero, hid, hbound⟩
  let line (t : ℝ) : E := t • axis 0
  have hline (t : ℝ) : HasDerivAt line (axis 0) t := by
    simpa [line] using (hasDerivAt_id t).smul_const (axis 0)
  have hdiag (i : Fin 3) : ContDiff ℝ ⊤ (diagDeriv g i) :=
    (EuclideanSpace.proj i).contDiff.comp
      ((ContinuousLinearMap.apply ℝ E (axis i)).contDiff.comp (hg.fderiv_right (by simp)))
  let D (t : ℝ) (i : Fin 3) := diagDeriv g i (line t)
  let D' (t : ℝ) (i : Fin 3) := fderiv ℝ (diagDeriv g i) (line t) (axis 0)
  have hD (t : ℝ) : HasDerivAt D (D' t) t := hasDerivAt_pi.mpr fun i ↦
    ((hdiag i).differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)
  let P := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let F (t : ℝ) := P (D t)
  let F' (t : ℝ) := P (D' t)
  have hF (t : ℝ) : HasDerivAt F (F' t) t :=
    P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hD t)
  have hfBound (t : ℝ) : ‖F' t‖ ≤ C * ‖F t‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simpa [F, F', P, D, D', Real.norm_eq_abs] using hbound (line t) 0
  have hg0 : g =ᶠ[nhds (0 : E)] fun _ ↦ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    exact hzero x hx'.le
  have hfd0 : fderiv ℝ g 0 = 0 := by rw [hg0.fderiv_eq]; simp
  have hD0 : D 0 = 0 := by ext i; simp [D, diagDeriv, line, hfd0]
  have hF0 : F 0 = 0 := by simp [F, hD0]
  have hcontinuity : Continuous F := continuous_iff_continuousAt.mpr
    (fun t ↦ (hF t).continuousAt)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := 3) (δ := 0) (K := C) (ε := 0) hcontinuity.continuousOn
    (fun t _ ↦ (hF t).hasDerivWithinAt) (by simp [hF0])
    (fun t _ ↦ by simpa using hfBound t) 3 (by norm_num)
  have hF3 : F 3 = 0 := norm_eq_zero.mp <|
    le_antisymm (by simpa [gronwallBound_ε0_δ0] using hG) (norm_nonneg _)
  have hD3 : D 3 = 0 := P.injective (by simpa [F] using hF3)
  have hnorm : ‖line 3‖ = 3 := by simp [line, norm_smul, axis, PiLp.norm_single]
  have hg3 : g =ᶠ[nhds (line 3)] id := by
    have hmem : line 3 ∈ {x : E | (2 : ℝ) < ‖x‖} := by norm_num [hnorm]
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hmem] with x hx
    exact hid x hx.le
  have hfd3 : fderiv ℝ g (line 3) = ContinuousLinearMap.id ℝ E := by
    rw [hg3.fderiv_eq, fderiv_id]
  have he := congrFun hD3 0
  simp [D, diagDeriv, hfd3, axis, PiLp.single_apply] at he

end OMA.P_mo_81802

theorem OMA.solution : type_of% @OMA.S_mo_81802.main := OMA.P_mo_81802.main
