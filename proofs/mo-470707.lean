import OMAStatements.S_mo_470707

/-!
# Extending a smooth section along the initial curve of a smooth homotopy

Given a smooth family of curves `γ : [0, 1] × [0, 1] → M` and a smooth section `s(t)` along
`γ(t, 0)`, we cover `[0, 1] × {0}` by finitely many open strips
`{|t - tᵢ| < 2 δᵢ} × [0, η)` mapping into local trivializations `eᵢ` of `V` around `γ(tᵢ, 0)`.
Using `ContDiffBump` functions on `ℝ`, we build smooth nonnegative weights `wᵢ(t, λ)` summing
to `1` on `[0, 1] × {0}` and vanishing identically on a neighborhood of the complement of each
strip, and glue the local trivialized extensions `eᵢ⁻¹(γ(t, λ), pr₂(eᵢ(γ(t, 0), s(t))))`.
-/

namespace OMA.P_mo_470707

open Bundle
open scoped Manifold ContDiff Topology

lemma unitInterval_val_contMDiff :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  have hproj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have h_atlas := ChartedSpace.chart_mem_atlas (H := EuclideanHalfSpace 1) x
  rcases h_atlas with hx | hx
  · have hx' : chartAt (EuclideanHalfSpace 1) x = IccLeftChart (0 : ℝ) 1 := hx
    have hex : extChartAt (𝓡∂ 1) x = (IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      dsimp only [extChartAt]; rw [hx']
    have hey : extChartAt 𝓘(ℝ, ℝ) y = (OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) := by
      dsimp only [extChartAt]; rw [chartAt_self_eq]
    refine hproj.contDiffOn.congr fun z hz => ?_
    have hz1 := hz.1
    rw [hex, OpenPartialHomeomorph.extend_target] at hz1
    have h_ran : z ∈ Set.range ↑(𝓡∂ 1) := hz1.2
    have h_tgt : ((𝓡∂ 1).symm z).1 0 < 1 - 0 := hz1.1
    have h_symm_val : ((𝓡∂ 1).symm z).1 0 = z 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) ((𝓡∂ 1).right_inv h_ran)
    have hz0 : 0 ≤ z 0 := by
      rcases h_ran with ⟨w, hw⟩
      rw [← hw]
      exact w.2
    have hz1' : z 0 < 1 := by linarith
    change ((extChartAt 𝓘(ℝ, ℝ) y) ((Subtype.val ((extChartAt (𝓡∂ 1) x).symm z)))) = z 0
    rw [hex, hey]
    simp [IccLeftChart, h_symm_val]
    linarith
  · have hx' : chartAt (EuclideanHalfSpace 1) x = IccRightChart (0 : ℝ) 1 := hx
    have hex : extChartAt (𝓡∂ 1) x = (IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      dsimp only [extChartAt]; rw [hx']
    have hey : extChartAt 𝓘(ℝ, ℝ) y = (OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) := by
      dsimp only [extChartAt]; rw [chartAt_self_eq]
    refine ((contDiff_const (c := (1 : ℝ))).sub hproj).contDiffOn.congr fun z hz => ?_
    have hz1 := hz.1
    rw [hex, OpenPartialHomeomorph.extend_target] at hz1
    have h_ran : z ∈ Set.range ↑(𝓡∂ 1) := hz1.2
    have h_tgt : ((𝓡∂ 1).symm z).1 0 < 1 - 0 := hz1.1
    have h_symm_val : ((𝓡∂ 1).symm z).1 0 = z 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) ((𝓡∂ 1).right_inv h_ran)
    have hz0 : 0 ≤ z 0 := by
      rcases h_ran with ⟨w, hw⟩
      rw [← hw]
      exact w.2
    have hz1' : z 0 < 1 := by linarith
    change ((extChartAt 𝓘(ℝ, ℝ) y) ((Subtype.val ((extChartAt (𝓡∂ 1) x).symm z)))) = 1 - z 0
    rw [hex, hey]
    simp [IccRightChart, h_symm_val]
    linarith

lemma clmAt_eq_triv_snd {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [e.IsLinear ℝ]
    {b : M} (hb : b ∈ e.baseSet) (v : V b) :
    e.continuousLinearMapAt ℝ b v = (e ⟨b, v⟩).2 := by
  classical
  rw [Trivialization.continuousLinearMapAt_apply]
  change (if hb : b ∈ e.toPretrivialization.baseSet then
      (Pretrivialization.linearEquivAt ℝ e.toPretrivialization b hb).toLinearMap else 0) v =
    (e ⟨b, v⟩).2
  have hb' : b ∈ e.toPretrivialization.baseSet := hb
  rw [dif_pos hb']
  rfl

end OMA.P_mo_470707

open OMA.P_mo_470707 OMA.S_mo_470707
open Bundle
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_470707.main := by
  intro E H M F _ _ _ _ I _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ γ s hs
  have hγ_md : ContMDiff squareModel I ∞ γ := γ.2
  have hγ_cont : Continuous γ := hγ_md.continuous
  have h_cov : ∀ t : unitInterval, ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ (u v : unitInterval), |(u : ℝ) - (t : ℝ)| < 2 * δ → (v : ℝ) < η →
        γ (u, v) ∈ (trivializationAt F V (γ (t, 0))).baseSet := by
    intro t
    let e := trivializationAt F V (γ (t, 0))
    have h_open : IsOpen (γ ⁻¹' e.baseSet) := e.open_baseSet.preimage hγ_cont
    have h_mem : (t, (0 : unitInterval)) ∈ γ ⁻¹' e.baseSet :=
      mem_baseSet_trivializationAt F V (γ (t, 0))
    obtain ⟨U, V0, hU_open, hV0_open, hU_mem, hV0_mem, h_sub⟩ :=
      isOpen_prod_iff.mp h_open t 0 h_mem
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hU_open t hU_mem
    obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp hV0_open 0 hV0_mem
    refine ⟨r1 / 2, r2, by linarith, hr2_pos, fun u v hu hv => h_sub ⟨hr1_sub ?_, hr2_sub ?_⟩⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      linarith
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0, sub_zero, abs_of_nonneg v.2.1]
      exact hv
  choose δ η hδ_pos hη_pos h_strip using h_cov
  have h_open_cov : (Set.univ : Set unitInterval) ⊆
      ⋃ t : unitInterval, {u : unitInterval | |(u : ℝ) - (t : ℝ)| < δ t} := by
    intro u _
    exact Set.mem_iUnion.mpr ⟨u, by simpa using hδ_pos u⟩
  have h_isOpen_ball : ∀ t : unitInterval, IsOpen {u : unitInterval | |(u : ℝ) - (t : ℝ)| < δ t} := by
    intro t
    have : {u : unitInterval | |(u : ℝ) - (t : ℝ)| < δ t} = Metric.ball t (δ t) := by
      ext u
      simp [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [this]
    exact Metric.isOpen_ball
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun t : unitInterval => {u : unitInterval | |(u : ℝ) - (t : ℝ)| < δ t}) h_isOpen_ball h_open_cov
  have hT_ne : T.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 := hT_cov (Set.mem_univ (0 : unitInterval))
    simp [h_empty] at h0
  let η0 : ℝ := T.inf' hT_ne η
  have hη0_pos : 0 < η0 := (Finset.lt_inf'_iff hT_ne).mpr fun t _ => hη_pos t
  let bumpT : ∀ t : unitInterval, ContDiffBump (t : ℝ) :=
    fun t => ⟨δ t, (3 / 2) * δ t, hδ_pos t, by linarith [hδ_pos t]⟩
  let bump0 : ContDiffBump (0 : ℝ) :=
    ⟨η0 / 2, (3 / 4) * η0, by linarith, by linarith⟩
  let D : Square → ℝ := fun y =>
    (∑ t ∈ T, bumpT t y.1.1) * bump0 y.2.1 + (1 - bump0 y.2.1)
  have h_fst_val : ContMDiff squareModel 𝓘(ℝ, ℝ) ∞ (fun y : Square => y.1.1) :=
    unitInterval_val_contMDiff.comp contMDiff_fst
  have h_snd_val : ContMDiff squareModel 𝓘(ℝ, ℝ) ∞ (fun y : Square => y.2.1) :=
    unitInterval_val_contMDiff.comp contMDiff_snd
  have hD_smooth : ContMDiff squareModel 𝓘(ℝ, ℝ) ∞ D := by
    refine ContMDiff.add ?_ (contMDiff_const.sub (bump0.contDiff.contMDiff.comp h_snd_val))
    refine ContMDiff.mul ?_ (bump0.contDiff.contMDiff.comp h_snd_val)
    refine ContMDiff.sum fun t _ => (bumpT t).contDiff.contMDiff.comp h_fst_val
  have hD_ge_one : ∀ y : Square, 1 ≤ D y := by
    intro y
    have hy_mem := hT_cov (Set.mem_univ y.1)
    rw [Set.mem_iUnion₂] at hy_mem
    rcases hy_mem with ⟨t0, ht0_T, hy1⟩
    have hy1' : |(y.1 : ℝ) - (t0 : ℝ)| < δ t0 := hy1
    have hb_one : bumpT t0 y.1.1 = 1 := by
      refine (bumpT t0).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hy1'.le
    have hsum_ge : 1 ≤ ∑ t ∈ T, bumpT t y.1.1 := by
      have hle : bumpT t0 y.1.1 ≤ ∑ t ∈ T, bumpT t y.1.1 :=
        Finset.single_le_sum (fun t _ => (bumpT t).nonneg) ht0_T
      linarith
    have hb0_nn : 0 ≤ bump0 y.2.1 := bump0.nonneg
    have hb0_le : bump0 y.2.1 ≤ 1 := bump0.le_one
    dsimp [D]
    nlinarith
  let w : unitInterval → Square → ℝ :=
    fun t y => (bumpT t y.1.1 * bump0 y.2.1) / D y
  have hw_smooth : ∀ t : unitInterval, ContMDiff squareModel 𝓘(ℝ, ℝ) ∞ (w t) := by
    intro t y0
    have hD_ne : D y0 ≠ 0 := by linarith [hD_ge_one y0]
    have h_num : ContMDiff squareModel 𝓘(ℝ, ℝ) ∞ (fun y : Square => bumpT t y.1.1 * bump0 y.2.1) :=
      ((bumpT t).contDiff.contMDiff.comp h_fst_val).mul (bump0.contDiff.contMDiff.comp h_snd_val)
    have h_inv : ContMDiffAt squareModel 𝓘(ℝ, ℝ) ∞ (fun y : Square => (D y)⁻¹) y0 :=
      (contDiffAt_id.inv hD_ne).contMDiffAt.comp y0 (hD_smooth y0)
    have h_eq : w t = fun y : Square => (bumpT t y.1.1 * bump0 y.2.1) * (D y)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [h_eq]
    exact (h_num y0).mul h_inv
  have hw_zero_sum : ∀ u : unitInterval, ∑ t ∈ T, w t (u, 0) = 1 := by
    intro u
    have hb0_0 : bump0 (0 : ℝ) = 1 :=
      bump0.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [bump0]; linarith))
    have hD_0 : D (u, 0) = ∑ t ∈ T, bumpT t u.1 := by
      dsimp [D]
      rw [hb0_0]
      ring
    have h_pos : 0 < ∑ t ∈ T, bumpT t u.1 := by
      have := hD_ge_one (u, 0)
      linarith [hD_0]
    calc
      ∑ t ∈ T, w t (u, 0)
          = ∑ t ∈ T, bumpT t u.1 / (∑ t' ∈ T, bumpT t' u.1) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [w]
            rw [hb0_0, mul_one, hD_0]
      _ = (∑ t ∈ T, bumpT t u.1) / (∑ t' ∈ T, bumpT t' u.1) := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self h_pos.ne'
  let locSec : unitInterval → (y : Square) → V (γ y) := fun t y =>
    let e := trivializationAt F V (γ (t, 0))
    let s0 : V (γ (y.1, 0)) := s y.1
    e.symmL ℝ (γ y) (e.continuousLinearMapAt ℝ (γ (y.1, 0)) s0)
  let S : (y : Square) → (γ *ᵖ V) y := fun y => ∑ t ∈ T, w t y • locSec t y
  refine ⟨S, ?_, ?_⟩
  · intro y0
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    let e0 := trivializationAt F V (γ y0)
    have h_y0_mem : γ y0 ∈ e0.baseSet := mem_baseSet_trivializationAt F V (γ y0)
    have h_open0 : IsOpen (γ ⁻¹' e0.baseSet) := e0.open_baseSet.preimage hγ_cont
    have h_ev0 : ∀ᶠ y in 𝓝 y0, γ y ∈ e0.baseSet := h_open0.mem_nhds h_y0_mem
    have h_eq_sum : (fun y : Square => ((trivializationAt F (γ *ᵖ V) y0) ⟨y, S y⟩).2) =ᶠ[𝓝 y0]
        fun y : Square => ∑ t ∈ T, w t y • (e0 ⟨γ y, locSec t y⟩).2 := by
      filter_upwards [h_ev0] with y hy
      change (e0 ⟨γ y, ∑ t ∈ T, w t y • locSec t y⟩).2 =
        ∑ t ∈ T, w t y • (e0 ⟨γ y, locSec t y⟩).2
      rw [← clmAt_eq_triv_snd e0 hy, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, clmAt_eq_triv_snd e0 hy]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h_eq_sum
    refine ContMDiffAt.sum fun t ht_T => ?_
    by_cases hy0_strip : |(y0.1 : ℝ) - (t : ℝ)| < 2 * δ t ∧ (y0.2 : ℝ) < η t
    · let et := trivializationAt F V (γ (t, 0))
      let ey0 := trivializationAt F V (γ (y0.1, 0))
      have h_open_strip : IsOpen {y : Square | |(y.1 : ℝ) - (t : ℝ)| < 2 * δ t ∧ (y.2 : ℝ) < η t} := by
        refine IsOpen.inter ?_ ?_
        · exact isOpen_lt (continuous_abs.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
            continuous_const
        · exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
      have h_open_ey0 : IsOpen {y : Square | γ (y.1, 0) ∈ ey0.baseSet} :=
        ey0.open_baseSet.preimage (hγ_cont.comp (continuous_fst.prodMk continuous_const))
      have h_ev_y : ∀ᶠ y in 𝓝 y0, γ y ∈ e0.baseSet ∧ γ y ∈ et.baseSet ∧
          γ (y.1, 0) ∈ et.baseSet ∧ γ (y.1, 0) ∈ ey0.baseSet := by
        have h_y0_ey0 : γ (y0.1, 0) ∈ ey0.baseSet := mem_baseSet_trivializationAt F V (γ (y0.1, 0))
        filter_upwards [h_ev0, h_open_strip.mem_nhds hy0_strip, h_open_ey0.mem_nhds h_y0_ey0]
          with y hy0_b ⟨hy1, hy2⟩ hy_ey0
        exact ⟨hy0_b, h_strip t y.1 y.2 hy1 hy2, h_strip t y.1 0 hy1 (by simpa using hη_pos t), hy_ey0⟩
      have h_eq_loc : (fun y : Square => w t y • (e0 ⟨γ y, locSec t y⟩).2) =ᶠ[𝓝 y0]
          fun y : Square => w t y • (et.coordChangeL ℝ e0 (γ y) : F →L[ℝ] F)
            ((ey0.coordChangeL ℝ et (γ (y.1, 0)) : F →L[ℝ] F) ((ey0 ⟨γ (y.1, 0), s y.1⟩).2)) := by
        filter_upwards [h_ev_y] with y ⟨hy_e0, hy_et, hy0_et, hy0_ey0⟩
        refine congrArg (fun v => w t y • v) ?_
        dsimp only [locSec]
        let s0 : V (γ (y.1, 0)) := s y.1
        change (e0 ⟨γ y, et.symmL ℝ (γ y) (et.continuousLinearMapAt ℝ (γ (y.1, 0)) s0)⟩).2 =
          (et.coordChangeL ℝ e0 (γ y)) ((ey0.coordChangeL ℝ et (γ (y.1, 0))) ((ey0 ⟨γ (y.1, 0), s0⟩).2))
        rw [Trivialization.symmL_apply et hy_et]
        rw [← et.coordChangeL_apply (R := ℝ) e0 ⟨hy_et, hy_e0⟩]
        refine congrArg (fun v => et.coordChangeL ℝ e0 (γ y) v) ?_
        rw [clmAt_eq_triv_snd et hy0_et]
        have h_ey0_symm : s0 =
            ey0.symm (γ (y.1, 0)) ((ey0 ⟨γ (y.1, 0), s0⟩).2) := by
          rw [← Trivialization.symmL_apply (R := ℝ) ey0 hy0_ey0, ← clmAt_eq_triv_snd ey0 hy0_ey0]
          exact (ey0.symmL_continuousLinearMapAt hy0_ey0 s0).symm
        conv_lhs => rw [h_ey0_symm]
        exact (ey0.coordChangeL_apply (R := ℝ) et ⟨hy0_ey0, hy0_et⟩ _).symm
      refine ContMDiffAt.congr_of_eventuallyEq ?_ h_eq_loc
      refine (hw_smooth t y0).smul ?_
      have h_cc1 : ContMDiffAt squareModel 𝓘(ℝ, F →L[ℝ] F) ∞
          (fun y : Square => (et.coordChangeL ℝ e0 (γ y) : F →L[ℝ] F)) y0 := by
        have h_on : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞
            (fun m : M => (et.coordChangeL ℝ e0 m : F →L[ℝ] F)) (et.baseSet ∩ e0.baseSet) :=
          ContMDiffVectorBundle.contMDiffOn_coordChangeL et e0
        have h_mem_y0 : γ y0 ∈ et.baseSet ∩ e0.baseSet :=
          ⟨h_strip t y0.1 y0.2 hy0_strip.1 hy0_strip.2, h_y0_mem⟩
        exact ((h_on (γ y0) h_mem_y0).contMDiffAt
          ((et.open_baseSet.inter e0.open_baseSet).mem_nhds h_mem_y0)).comp y0 (hγ_md y0)
      have h_cc2 : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, F →L[ℝ] F) ∞
          (fun u : unitInterval => (ey0.coordChangeL ℝ et (γ (u, 0)) : F →L[ℝ] F)) y0.1 := by
        have h_on : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞
            (fun m : M => (ey0.coordChangeL ℝ et m : F →L[ℝ] F)) (ey0.baseSet ∩ et.baseSet) :=
          ContMDiffVectorBundle.contMDiffOn_coordChangeL ey0 et
        have h_mem_u : γ (y0.1, 0) ∈ ey0.baseSet ∩ et.baseSet :=
          ⟨mem_baseSet_trivializationAt F V (γ (y0.1, 0)),
           h_strip t y0.1 0 hy0_strip.1 (by simpa using hη_pos t)⟩
        have hγ0 : ContMDiffAt (𝓡∂ 1) I ∞ (fun u : unitInterval => γ (u, 0)) y0.1 :=
          (hγ_md (y0.1, 0)).comp y0.1 (contMDiffAt_id.prodMk contMDiffAt_const)
        exact ((h_on (γ (y0.1, 0)) h_mem_u).contMDiffAt
          ((ey0.open_baseSet.inter et.open_baseSet).mem_nhds h_mem_u)).comp y0.1 hγ0
      have h_s_ey0 : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, F) ∞
          (fun u : unitInterval => (ey0 ⟨γ (u, 0), s u⟩).2) y0.1 :=
        (contMDiffAt_totalSpace.mp (hs y0.1)).2
      exact h_cc1.clm_apply ((h_cc2.clm_apply h_s_ey0).comp y0 contMDiffAt_fst)
    · have hη_le : η0 ≤ η t := Finset.inf'_le η ht_T
      have h_ev_zero : (fun y : Square => w t y • (e0 ⟨γ y, locSec t y⟩).2) =ᶠ[𝓝 y0] 0 := by
        have h_or : (3 / 2) * δ t < |(y0.1 : ℝ) - (t : ℝ)| ∨ (3 / 4) * η0 < (y0.2 : ℝ) := by
          rw [not_and_or, not_lt, not_lt] at hy0_strip
          rcases hy0_strip with h1 | h2
          · exact Or.inl (by linarith [hδ_pos t])
          · exact Or.inr (by linarith)
        rcases h_or with h1 | h2
        · have h_open1 : IsOpen {y : Square | (3 / 2) * δ t < |(y.1 : ℝ) - (t : ℝ)|} :=
            isOpen_lt continuous_const
              (continuous_abs.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
          filter_upwards [h_open1.mem_nhds h1] with y hy
          have hbt0 : bumpT t y.1.1 = 0 := by
            by_contra hne
            have h_ball : y.1.1 ∈ Metric.ball (t : ℝ) ((3 / 2) * δ t) := by
              rw [← (bumpT t).support_eq]; exact hne
            rw [Metric.mem_ball, Real.dist_eq] at h_ball
            linarith
          simp [w, hbt0]
        · have h_open2 : IsOpen {y : Square | (3 / 4) * η0 < (y.2 : ℝ)} :=
            isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
          filter_upwards [h_open2.mem_nhds h2] with y hy
          have hb0_0 : bump0 y.2.1 = 0 := by
            by_contra hne
            have h_ball : y.2.1 ∈ Metric.ball (0 : ℝ) ((3 / 4) * η0) := by
              rw [← bump0.support_eq]; exact hne
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg y.2.2.1] at h_ball
            linarith
          simp [w, hb0_0]
      exact contMDiffAt_const.congr_of_eventuallyEq h_ev_zero
  · intro u
    let su : V (γ (u, 0)) := s u
    change (∑ t ∈ T, w t (u, 0) • locSec t (u, 0) : V (γ (u, 0))) = su
    have h_eq : ∀ t ∈ T, w t (u, 0) • locSec t (u, 0) = w t (u, 0) • su := by
      intro t _
      by_cases hw0 : w t (u, 0) = 0
      · simp [hw0]
      · have hbt : bumpT t u.1 ≠ 0 := by
          intro h0
          apply hw0
          simp [w, h0]
        have h_ball : u.1 ∈ Metric.ball (t : ℝ) ((3 / 2) * δ t) := by
          rw [← (bumpT t).support_eq]
          exact hbt
        rw [Metric.mem_ball, Real.dist_eq] at h_ball
        have hu_base : γ (u, 0) ∈ (trivializationAt F V (γ (t, 0))).baseSet :=
          h_strip t u 0 (by linarith [hδ_pos t]) (by simpa using hη_pos t)
        have h_loc_eq : locSec t (u, 0) = su := by
          dsimp [locSec]
          exact (trivializationAt F V (γ (t, 0))).symmL_continuousLinearMapAt hu_base su
        rw [h_loc_eq]
    rw [Finset.sum_congr rfl h_eq, ← Finset.sum_smul, hw_zero_sum u, one_smul]
