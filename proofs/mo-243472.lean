import OMAStatements.S_mo_243472
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro hmain
  have hsvd0 : OMA.S_mo_243472.IsSVD (0 : OMA.S_mo_243472.Mat 1 1) 1 0 1 := by
    refine ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ => le_refl 0, by simp⟩
  obtain ⟨u, d, v, hu0, _, hv0, hev, hTu, _, hTv⟩ := hmain 1 1 0 1 1 0 1 hsvd0
  obtain ⟨au, _, hdu, _⟩ := hTu 0 0
  obtain ⟨av, _, hdv, _⟩ := hTv 0 0
  have hupos : ∀ᶠ t in nhds (0 : ℝ), 0 < u t 0 0 := by
    have hc : ContinuousAt (fun t => u t 0 0) 0 := hdu.continuousAt
    have h0 : (0 : ℝ) < u 0 0 0 := by rw [hu0]; simp
    exact hc.eventually (Ioi_mem_nhds h0)
  have hvpos : ∀ᶠ t in nhds (0 : ℝ), 0 < v t 0 0 := by
    have hc : ContinuousAt (fun t => v t 0 0) 0 := hdv.continuousAt
    have h0 : (0 : ℝ) < v 0 0 0 := by rw [hv0]; simp
    exact hc.eventually (Ioi_mem_nhds h0)
  have hcomb : ∀ᶠ t in nhds (0 : ℝ),
      OMA.S_mo_243472.IsSVD ((0 : OMA.S_mo_243472.Mat 1 1) + t • 1) (u t) (d t) (v t) ∧
      0 < u t 0 0 ∧ 0 < v t 0 0 :=
    hev.and (hupos.and hvpos)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hcomb
  set t : ℝ := -(δ / 2)
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hsvdt, hut, hvt⟩ := hδ ht_dist
  have hdnn : 0 ≤ d t 0 0 := hsvdt.2.2.2.1 0 0
  have heq : t = u t 0 0 * d t 0 0 * v t 0 0 := by
    have h := congrArg (fun M => M 0 0) hsvdt.2.2.2.2
    simpa [Matrix.mul_apply] using h
  have hnn : 0 ≤ t := by
    rw [heq]
    exact mul_nonneg (mul_nonneg (le_of_lt hut) hdnn) (le_of_lt hvt)
  dsimp only [t] at hnn
  linarith
