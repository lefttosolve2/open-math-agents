import OMAStatements.S_arxiv_2106_08084
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.S_arxiv_2106_08084

lemma cube_measurable (d : ℕ) : MeasurableSet (cube d) := by
  have h : cube d = ⋂ i, (fun x : Space d => x i) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x
    simp [cube]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Icc.preimage (by fun_prop)

lemma key_bound {d : ℕ} {f : Space d → ℝ} (hf : IntegrableOn f (cube d) volume)
    {x : Space d} (hx : x ∈ cube d) {E : Set (Space d)} (hE : MeasurableSet E)
    (hEc : E ⊆ cube d) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hEb : E ⊆ ball x r)
    (hvol : a * volume.real (ball x r) ≤ volume.real E) :
    ‖⨍ y in E, f y ∂volume - f x‖ ≤
      a⁻¹ * ⨍ y in closedBall x r,
        ‖(cube d).indicator f y - (cube d).indicator f x‖ ∂volume := by
  set g := (cube d).indicator f with hg_def
  have hg : Integrable g volume := hf.integrable_indicator (cube_measurable d)
  have hballfin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hcballfin : volume (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hballfin (measure_mono hEb)
  have hcb : volume.real (closedBall x r) = volume.real (ball x r) := by
    simp only [measureReal_def]
    rw [Measure.addHaar_closedBall volume x hr.le, Measure.addHaar_ball_of_pos volume x hr]
  have hBpos : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' hballfin
  have hEpos : 0 < volume.real E := lt_of_lt_of_le (mul_pos ha hBpos) hvol
  have hh : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x r) volume :=
    (hg.integrableOn.sub (integrableOn_const hcballfin)).norm
  have hfE : IntegrableOn f E volume := hf.mono_set hEc
  have h1 : ⨍ y in E, f y ∂volume - f x
      = (volume.real E)⁻¹ * ∫ y in E, (f y - f x) ∂volume := by
    rw [setAverage_eq, integral_sub hfE (integrableOn_const hEfin), setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    field_simp
  have h2 : ∫ y in E, ‖f y - f x‖ ∂volume = ∫ y in E, ‖g y - g x‖ ∂volume := by
    refine setIntegral_congr_fun hE fun y hy => ?_
    simp only [hg_def, indicator_of_mem (hEc hy), indicator_of_mem hx]
  have h3 : ∫ y in E, ‖g y - g x‖ ∂volume ≤ ∫ y in closedBall x r, ‖g y - g x‖ ∂volume :=
    setIntegral_mono_set hh (Eventually.of_forall fun y => norm_nonneg _)
      (Eventually.of_forall (hEb.trans ball_subset_closedBall))
  have h4 : 0 ≤ ∫ y in closedBall x r, ‖g y - g x‖ ∂volume :=
    integral_nonneg fun y => norm_nonneg _
  rw [h1, norm_mul, norm_inv, Real.norm_of_nonneg hEpos.le, setAverage_eq, hcb, smul_eq_mul]
  calc (volume.real E)⁻¹ * ‖∫ y in E, (f y - f x) ∂volume‖
      ≤ (volume.real E)⁻¹ * ∫ y in closedBall x r, ‖g y - g x‖ ∂volume := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans (h2.le.trans h3)
    _ ≤ (a * volume.real (ball x r))⁻¹ * ∫ y in closedBall x r, ‖g y - g x‖ ∂volume := by
        gcongr
    _ = a⁻¹ * ((volume.real (ball x r))⁻¹ * ∫ y in closedBall x r, ‖g y - g x‖ ∂volume) := by
        rw [mul_inv, mul_assoc]

end OMA.S_arxiv_2106_08084

open OMA.S_arxiv_2106_08084
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hg : Integrable ((cube d).indicator f) volume :=
    hf.integrable_indicator (cube_measurable d)
  have hL := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (Space d))) hg.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae hL, ae_restrict_mem (cube_measurable d)] with x hx hxc
  have hLP : LebesguePointOnCube f x := by
    unfold LebesguePointOnCube
    refine hx (fun _ => x) id tendsto_id (eventually_mem_nhdsWithin.mono fun j hj => ?_)
    simp only [mem_closedBall, dist_self, id, one_mul]
    exact le_of_lt hj
  refine ⟨hLP, ?_⟩
  rintro E hE ⟨a, r, ha, hr0, hr⟩
  have hrt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall fun n => (hr n).1⟩
  have hT := (hLP.comp hrt).const_mul a⁻¹
  rw [mul_zero] at hT
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hT
  exact key_bound hf hxc (hE n).1 (hE n).2 ha (hr n).1 (hr n).2.1 (hr n).2.2
