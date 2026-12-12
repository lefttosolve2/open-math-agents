import OMAStatements.S_mo_394192
import Mathlib

namespace OMA.P394192

noncomputable def N (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

noncomputable def g (z : ℂ) : ℝ := (N z - 1) * (N z - 4)

theorem N_eq (z : ℂ) : N z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, N]; ring

theorem N_an : AnalyticOnNhd ℝ N Set.univ := by
  intro z _
  exact ((Complex.reCLM.analyticAt z).pow 2).add ((Complex.imCLM.analyticAt z).pow 2)

theorem g_an : AnalyticOnNhd ℝ g Set.univ := by
  intro z _
  have h := N_an z trivial
  exact (h.sub analyticAt_const).mul (h.sub analyticAt_const)

theorem g_smul (t : ℝ) (z : ℂ) : g (t • z) = (t ^ 2 * N z - 1) * (t ^ 2 * N z - 4) := by
  simp only [g, N, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem g_reg (z : ℂ) (hz : g z = 0) : fderiv ℝ g z ≠ 0 := by
  intro h0
  have hd := (g_an z trivial).differentiableAt.hasFDerivAt
  rw [h0] at hd
  have hl := (hasDerivAt_id (1 : ℝ)).smul_const z
  have h := hd.comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
  have hp := (hasDerivAt_pow 2 (1 : ℝ)).mul_const (N z)
  have hp' := (hp.sub_const 1).mul (hp.sub_const 4)
  have hu := h.unique (hp'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => g_smul t z))
  rcases mul_eq_zero.mp (show (N z - 1) * (N z - 4) = 0 from hz) with hn | hn <;>
    norm_num [sub_eq_zero.mp hn] at hu

theorem g_cpt : IsCompact (g ⁻¹' {0}) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_singleton.preimage (continuousOn_univ.mp g_an.continuousOn)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    have hz' : (N z - 1) * (N z - 4) = 0 := hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [N_eq] at hz'
    have hn := norm_nonneg z
    rcases mul_eq_zero.mp hz' with h | h <;> nlinarith

theorem avg (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u Set.univ)
    (heq : Set.EqOn u N (g ⁻¹' {0})) (R : ℝ) (hR : 0 < R) (hg : (R ^ 2 - 1) * (R ^ 2 - 4) = 0) :
    u 0 = R ^ 2 := by
  have h1 := (hu.mono (Set.subset_univ _)).circleAverage_eq (c := 0) (R := R)
  rw [← h1, Real.circleAverage_congr_sphere (f₂ := fun _ => R ^ 2), Real.circleAverage_const]
  intro z hz
  rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
  have hz0 : g z = 0 := by
    show (N z - 1) * (N z - 4) = 0
    rw [N_eq, hz]; exact hg
  rw [heq hz0, N_eq, hz]

end OMA.P394192

open OMA.P394192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro h
  obtain ⟨u, hu, heq⟩ := h g g_an g_reg g_cpt N N_an
  have h1 := avg u hu heq 1 one_pos (by norm_num)
  have h2 := avg u hu heq 2 two_pos (by norm_num)
  norm_num [h1] at h2
