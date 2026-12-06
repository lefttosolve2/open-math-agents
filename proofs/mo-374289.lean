import OMAStatements.S_mo_374289
import Mathlib
open Set OMA.S_mo_374289

theorem OMA.solution : type_of% @OMA.S_mo_374289.main := by
  intro n hn D hD hc hr h K hKD hK
  obtain ⟨r,hr⟩ := hr
  obtain ⟨C,hC,hi⟩ := h r hr
  let H := hull D K
  have sub : H ⊆ D := fun _ hz => hz.1
  have incl : closure H ⊆ D := by
    intro w hw
    by_contra hnw
    have hf : w ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨closure_mono sub hw, hnw⟩
    let A := fderiv ℝ r w
    let L : E n →ₗ[ℂ] ℂ := {
      toFun := fun x => ((A x : ℂ) - Complex.I * (A (Complex.I • x) : ℂ)) / 2
      map_add' := by intro x y; simp [smul_add]; ring
      map_smul' := by
        intro c x
        have decomp (b : ℂ) : b • x = b.re • x + b.im • (Complex.I • x) := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
        rw [← mul_smul, decomp c, decomp (Complex.I * c)]
        simp [Complex.mul_re, Complex.mul_im]
        apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im] <;> ring }
    let T := L.toContinuousLinearMap
    have ht : Differentiable ℂ (fun z => T (z-w)) := T.differentiable.comp (differentiable_id.sub (differentiable_const w))
    have hnz (z) (hz : z ∈ D) : T (z-w) ≠ 0 := by
      have hzw : z ≠ w := fun e => hnw (e ▸ hz)
      have hp : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hp)) (hi w hf z (subset_closure hz)))
    have hd := ht.differentiableOn.inv (fun z hz => hnz z hz)
    obtain ⟨M,hM⟩ := hK.bddAbove_image ((hd.continuousOn.mono hKD).norm)
    have bound : H ⊆ {z | 1 ≤ M * ‖T (z-w)‖} := by
      intro z hz
      have hh := hz.2 _ hd M (fun x hx => hM (mem_image_of_mem _ hx))
      simp only [Pi.inv_apply, norm_inv] at hh
      exact (div_le_iff₀ (norm_pos_iff.mpr (hnz z hz.1))).mp (by simpa [one_div] using hh)
    have hb := closure_minimal bound (isClosed_le continuous_const (continuous_const.mul ht.continuous.norm)) hw
    norm_num at hb
  have closed : IsClosed H := by
    apply isClosed_of_closure_subset
    intro z hz
    refine ⟨incl hz, ?_⟩
    intro f hf M hM
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact le_of_tendsto ((hf.continuousOn.continuousAt (hD.mem_nhds (incl hz))).norm.continuousWithinAt (s := H)) (by filter_upwards [self_mem_nhdsWithin] with x hx; exact hx.2 f hf M hM)
  obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_norm.continuousOn)
  apply (isCompact_closedBall (0 : E n) (Real.sqrt (n * R^2))).of_isClosed_subset closed
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i : Fin n, R^2 := Finset.sum_le_sum fun i _ => by
      let p := EuclideanSpace.proj (𝕜 := ℂ) i
      have hp := hz.2 p p.differentiable.differentiableOn R (fun x hx => le_trans (PiLp.norm_apply_le x i) (hR (mem_image_of_mem _ hx)))
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = _ := by simp
