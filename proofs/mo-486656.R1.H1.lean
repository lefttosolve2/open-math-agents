import OMAReductions.R_mo_486656_R1

/-!
# Proof of `OMA.R_mo_486656_R1.H1`

If `φ` is generated near the origin by smooth germs `u, v` with `u 0 = v 0 = 0`,
`jac u v = 1`, `A φ = u * dx v`, and `B φ = u * dy v`, then `A φ 0 = B φ 0 = 0`.
Moreover `jac u v 0 = 1` gives `fderiv ℝ u 0 ≠ 0` and either `dx v 0 ≠ 0` or `dy v 0 ≠ 0`.
In the first case `fderiv ℝ (A φ) 0 = dx v 0 • fderiv ℝ u 0 ≠ 0` and `dx v ≠ 0` near `0`
forces `A φ = 0 → u = 0 → B φ = 0`; the second case gives `Tests (B φ) (A φ)` symmetrically.
-/

namespace OMA.P_mo_486656_R1_H1

open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

private lemma dir_deriv_diffAt {v : GermFun} (hv : ContDiffAt ℝ ∞ v 0) (e : Plane) :
    DifferentiableAt ℝ (fun z => (fderiv ℝ v z) e) 0 := by
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ v) 0 := hv.fderiv_right (by norm_cast)
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) 0 := hfd1.differentiableAt (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp 0 hfd

private lemma fderiv_zero_mul {u g : GermFun} (hu0 : u 0 = 0)
    (hu : DifferentiableAt ℝ u 0) (hg : DifferentiableAt ℝ g 0) :
    fderiv ℝ (fun z => u z * g z) 0 = g 0 • fderiv ℝ u 0 := by
  have hmul : HasFDerivAt (fun z => u z * g z) (u 0 • fderiv ℝ g 0 + g 0 • fderiv ℝ u 0) 0 :=
    hu.hasFDerivAt.mul hg.hasFDerivAt
  rw [hmul.fderiv, hu0, zero_smul, zero_add]

theorem main_proof : OMA.R_mo_486656_R1.H1 := by
  rintro φ ⟨u, v, hu, hv, hu0, _, hrel⟩
  have h0 : jac u v 0 = 1 ∧ A φ 0 = u 0 * dx v 0 ∧ B φ 0 = u 0 * dy v 0 := hrel.self_of_nhds
  have hA0 : A φ 0 = 0 := by rw [h0.2.1, hu0, zero_mul]
  have hB0 : B φ 0 = 0 := by rw [h0.2.2, hu0, zero_mul]
  have hjac : dx u 0 * dy v 0 - dy u 0 * dx v 0 = 1 := h0.1
  have hfu_ne : fderiv ℝ u 0 ≠ 0 := by
    intro hzero
    have hdxu : dx u 0 = 0 := by simp [dx, hzero]
    have hdyu : dy u 0 = 0 := by simp [dy, hzero]
    rw [hdxu, hdyu] at hjac
    norm_num at hjac
  have hdv_or : dx v 0 ≠ 0 ∨ dy v 0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2] at hjac
    norm_num at hjac
  have hu_diff : DifferentiableAt ℝ u 0 := hu.self_of_nhds.differentiableAt (by simp)
  have hdxv_diff : DifferentiableAt ℝ (dx v) 0 := dir_deriv_diffAt hv.self_of_nhds (1, 0)
  have hdyv_diff : DifferentiableAt ℝ (dy v) 0 := dir_deriv_diffAt hv.self_of_nhds (0, 1)
  have hEqA : A φ =ᶠ[𝓝 0] fun z => u z * dx v z := hrel.mono fun _ h => h.2.1
  have hEqB : B φ =ᶠ[𝓝 0] fun z => u z * dy v z := hrel.mono fun _ h => h.2.2
  refine ⟨hA0, hB0, ?_⟩
  rcases hdv_or with hdx_ne | hdy_ne
  · left
    refine ⟨?_, ?_⟩
    · rw [hEqA.fderiv_eq, fderiv_zero_mul hu0 hu_diff hdxv_diff]
      exact smul_ne_zero hdx_ne hfu_ne
    · filter_upwards [hrel, hdxv_diff.continuousAt.eventually_ne hdx_ne] with z hz hne hAz
      have hmul0 : u z * dx v z = 0 := hz.2.1.symm.trans hAz
      have huz : u z = 0 := (mul_eq_zero.mp hmul0).resolve_right hne
      rw [hz.2.2, huz, zero_mul]
  · right
    refine ⟨?_, ?_⟩
    · rw [hEqB.fderiv_eq, fderiv_zero_mul hu0 hu_diff hdyv_diff]
      exact smul_ne_zero hdy_ne hfu_ne
    · filter_upwards [hrel, hdyv_diff.continuousAt.eventually_ne hdy_ne] with z hz hne hBz
      have hmul0 : u z * dy v z = 0 := hz.2.2.symm.trans hBz
      have huz : u z = 0 := (mul_eq_zero.mp hmul0).resolve_right hne
      rw [hz.2.1, huz, zero_mul]

end OMA.P_mo_486656_R1_H1

theorem OMA.solution : OMA.R_mo_486656_R1.H1 :=
  OMA.P_mo_486656_R1_H1.main_proof
