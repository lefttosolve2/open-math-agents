import OMAStatements.S_mo_418004
import Mathlib

namespace OMA.P272c

open OMA.S_mo_418004 MeasureTheory Filter Set

noncomputable def s (x : Fin 1 → ℝ) : ℝ := if 0 < x 0 then 1 else -1

theorem bv : HasBoundedVariation 1 s := by
  refine ⟨?_, 2, ?_⟩
  · refine (locallyIntegrable_const (1:ℝ)).mono ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by unfold s; split_ifs <;> simp
  · intro φ hφ hc hb
    let e : ℝ → (Fin 1 → ℝ) := fun t _ => t
    have he : ∀ t, HasDerivAt e (fun _ => 1) t := fun t => hasDerivAt_pi.2 (fun _ => hasDerivAt_id t)
    have hsingle : (Pi.single 0 1 : Fin 1 → ℝ) = fun _ => 1 := by
      funext i; rw [Fin.fin_one_eq_zero i]; simp
    let ψ : ℝ → ℝ := fun t => φ (e t) 0
    let ψ' : ℝ → ℝ := fun t => fderiv ℝ φ (e t) (Pi.single 0 1) 0
    have hd : ∀ t, HasDerivAt ψ (ψ' t) t := by
      intro t
      have h1 := ((hφ.differentiable one_ne_zero (e t)).hasFDerivAt.comp_hasDerivAt t (he t))
      have h2 := hasDerivAt_pi.1 h1 0
      simp only [ψ', hsingle]
      exact h2
    have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hec : Continuous e := continuous_pi fun _ => continuous_id
    have hψ'c : Continuous ψ' := by
      simp only [ψ']
      exact (continuous_apply 0).comp ((hfd.comp hec).clm_apply continuous_const)
    let E := Homeomorph.funUnique (Fin 1) ℝ
    have hEe : ⇑E.symm = e := by
      funext t i; rw [Fin.fin_one_eq_zero i]; rfl
    have hψ'cs : HasCompactSupport ψ' := by
      have := ((hc.fderiv (𝕜 := ℝ)).comp_homeomorph E.symm).comp_left
        (g := fun L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) => L (Pi.single 0 1) 0) (by simp)
      rw [hEe] at this
      exact this
    have hψcs : HasCompactSupport ψ := by
      have := (hc.comp_homeomorph E.symm).comp_left (g := fun v : Fin 1 → ℝ => v 0) (by simp)
      rw [hEe] at this
      exact this
    have hint : Integrable ψ' := hψ'c.integrable_of_hasCompactSupport hψ'cs
    have htop : Tendsto ψ atTop (nhds 0) := hψcs.is_zero_at_infty.mono_left atTop_le_cocompact
    have hbot : Tendsto ψ atBot (nhds 0) := hψcs.is_zero_at_infty.mono_left atBot_le_cocompact
    have hR := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t) hint.integrableOn htop
    have hL := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t) hint.integrableOn hbot
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hfe : ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm = e := by
      funext t i; rw [Fin.fin_one_eq_zero i]; rfl
    have key : ∫ x, s x * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i = -2 * ψ 0 := by
      rw [← hmp.integral_comp', hfe]
      simp only [Fin.sum_univ_one]
      have hL' : ∫ t in Iic 0, s (e t) * fderiv ℝ φ (e t) (Pi.single 0 1) 0 = -(ψ 0 - 0) := by
        rw [← hL, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
        have : ¬ (0 < t) := not_lt.2 ht
        simp [s, e, this, ψ']
      have hR' : ∫ t in Ioi 0, s (e t) * fderiv ℝ φ (e t) (Pi.single 0 1) 0 = 0 - ψ 0 := by
        rw [← hR]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have : (0 < t) := ht
        simp [s, e, this, ψ']
      rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0), hL', hR']
      · ring
      · refine (hint.integrableOn.neg).congr_fun (fun t ht => ?_) measurableSet_Iic
        have : ¬ (0 < t) := not_lt.2 ht
        simp [s, e, this, ψ']
      · refine hint.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have : (0 < t) := ht
        simp [s, e, this, ψ']
    rw [key]
    have h0 := hb (e 0)
    simp only [Fin.sum_univ_one] at h0
    have : |ψ 0| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; exact h0
    rw [abs_mul]; norm_num; linarith

end OMA.P272c

open OMA.P272c MeasureTheory Filter Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418004.main) := by
  intro h
  obtain ⟨c, σn, hL, hE, hT⟩ := h 1 le_rfl (fun x => Matrix.of fun _ _ => s x) (fun i j => bv)
    ⟨1, one_pos, fun x ξ => by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.of_apply, ge_iff_le]
      have : s x * s x = 1 := by unfold s; split_ifs <;> norm_num
      rw [this]; ring_nf; rfl⟩
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds zero_lt_one)).exists
  let F : (Fin 1 → ℝ) → ℝ := fun y => σn n y 0 0
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, K, hK⟩ := hL n 0 0 x
    exact hK.continuousOn.continuousAt hU
  have hc0 := (hE n).1
  have hF0 : ∀ y, F y ≠ 0 := by
    intro y hy
    have := (hE n).2 y (fun _ => 1)
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply] at this
    have hy' : σn n y 0 0 = 0 := hy
    rw [hy'] at this
    norm_num at this
    linarith
  have hvol : ∀ S : Set ℝ, MeasurableSet S → volume S = ⊤ →
      (∀ t ∈ S, F (fun _ => t) ≠ s (fun _ => t)) →
      volume {x : Fin 1 → ℝ | σn n x ≠ Matrix.of fun _ _ => s x} = ⊤ := by
    intro S hS hS1 hS2
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    have hsub : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' S ⊆
        {x : Fin 1 → ℝ | σn n x ≠ Matrix.of fun _ _ => s x} := by
      intro x hx
      have hx' : (fun _ => x 0) = x := by funext i; rw [Fin.fin_one_eq_zero i]
      have h3 := hS2 (x 0) hx
      rw [hx'] at h3
      intro heq
      apply h3
      simp only [F, heq, Matrix.of_apply]
    refine top_le_iff.1 ?_
    rw [← hS1, ← hmp.measure_preimage hS.nullMeasurableSet]
    exact measure_mono hsub
  have hfin : volume {x : Fin 1 → ℝ | σn n x ≠ Matrix.of fun _ _ => s x} ≠ ⊤ :=
    ne_top_of_lt (hn.trans ENNReal.one_lt_top)
  rcases lt_or_gt_of_ne (hF0 0) with hneg | hpos
  · have hall : ∀ y, F y < 0 := by
      intro y
      by_contra hy
      push Not at hy
      obtain ⟨z, hz⟩ := intermediate_value_univ 0 y hFc ⟨hneg.le, hy⟩
      exact hF0 z hz
    refine hfin (hvol (Ioi 0) measurableSet_Ioi Real.volume_Ioi fun t ht => ?_)
    have ht' : (0:ℝ) < t := ht
    have h1 : s (fun _ => t) = 1 := by simp [s, ht']
    have h2 := hall (fun _ => t)
    rw [h1]; intro h; linarith
  · have hall : ∀ y, 0 < F y := by
      intro y
      by_contra hy
      push Not at hy
      obtain ⟨z, hz⟩ := intermediate_value_univ y 0 hFc ⟨hy, hpos.le⟩
      exact hF0 z hz
    refine hfin (hvol (Iic 0) measurableSet_Iic Real.volume_Iic fun t ht => ?_)
    have ht' : ¬ (0:ℝ) < t := not_lt.2 ht
    have h1 : s (fun _ => t) = -1 := by simp [s, ht']
    have h2 := hall (fun _ => t)
    rw [h1]; intro h; linarith
