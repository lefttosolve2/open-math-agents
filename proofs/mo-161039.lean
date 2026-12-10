import OMAStatements.S_mo_161039
import Mathlib

open MeasureTheory Set Metric
open scoped ENNReal

namespace OMA.P161039
open OMA.S_mo_161039

theorem g_meas {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (v : ℝ) : Measurable (gaussianDensity μ v) := by
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

theorem norm_inv_smul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)) : ‖r.1 • u.1‖⁻¹ • (r.1 • u.1) = u.1 := by
  have hu : ‖u.1‖ = 1 := by simp
  have hr : 0 < r.1 := r.2
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

end OMA.P161039

open OMA.P161039 OMA.S_mo_161039 in
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v hv h hh
  set g := gaussianDensity μ v with hgdef
  have hg : Measurable g := g_meas μ v
  have hN : Measurable fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x := measurable_norm.inv.smul measurable_id
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin (d + 1)) => h (‖x‖⁻¹ • x) := hh.comp hN
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hF]
  set F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ := g * fun x => h (‖x‖⁻¹ • x) with hFdef
  have hFm : Measurable F := hg.mul hF
  have h1 : ∫⁻ x, F x = ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin (d + 1))))ᶜ, F x := by
    rw [restrict_compl_singleton]
  rw [h1, ← lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin (d + 1)))).compl]
  let Φ := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1)))
  have hMP := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).measurePreserving_homeomorphUnitSphereProd
  let G : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => F (p.2.1 • p.1.1)
  have hGm : Measurable G := hFm.comp ((measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst))
  have hFG : ∀ y : ↥(({0} : Set (EuclideanSpace ℝ (Fin (d + 1))))ᶜ), F y = G (Φ y) := by
    intro y
    simp only [G, Φ, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hy : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
    rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  simp_rw [hFG]
  rw [hMP.lintegral_comp_emb Φ.measurableEmbedding G, lintegral_prod _ hGm.aemeasurable]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by simp
  rw [hdim]
  apply lintegral_congr
  intro u
  simp only [G, hFdef, Pi.mul_apply]
  unfold Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
  · calc _ = ∫⁻ a : Ioi (0:ℝ), (fun r : ℝ => h u * (g (r • u.1) * ENNReal.ofReal (r ^ d))) a.1
              ∂(Measure.comap Subtype.val volume) := by
          apply lintegral_congr
          intro a
          simp only [Pi.mul_apply]
          rw [norm_inv_smul_smul u a]
          ring
      _ = _ := by
          refine (lintegral_subtype_comap measurableSet_Ioi
            (fun r : ℝ => h u * (g (r • u.1) * ENNReal.ofReal (r ^ d)))).trans ?_
          exact lintegral_const_mul _ ((hg.comp (measurable_id.smul_const _)).mul (by fun_prop))
  · exact (hg.comp (measurable_subtype_coe.smul_const _)).mul
      (hh.comp (hN.comp (measurable_subtype_coe.smul_const _)))
