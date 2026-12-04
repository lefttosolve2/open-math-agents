import OMAStatements.S_arxiv_2106_08084
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology
open OMA.S_arxiv_2106_08084

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hcl : IsClosed (cube d) := by
    have h := isClosed_iInter (fun i : Fin (d + 1) =>
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
    convert h using 1
    ext x
    simp [cube]
  have hcm : MeasurableSet (cube d) := hcl.measurableSet
  set g := (cube d).indicator f with hgdef
  have hg : Integrable g := (integrable_indicator_iff hcm).mpr hf
  have H := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (Space d))) hg.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae H, ae_restrict_mem hcm] with x hx hxc
  have hgx : g x = f x := Set.indicator_of_mem hxc f
  constructor
  · unfold LebesguePointOnCube
    refine hx (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simp only [id, one_mul]; exact le_of_lt hr)
  · rintro E hE ⟨a, r, ha, hr0, hr⟩
    have hrl : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall (fun n => (hr n).1)⟩
    have hA := hx (fun _ => x) r hrl (Eventually.of_forall (fun n =>
      mem_closedBall_self (by rw [one_mul]; exact (hr n).1.le)))
    have key : ∀ n, ‖(⨍ y in E n, f y ∂volume) - f x‖ ≤
        a⁻¹ * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
      intro n
      obtain ⟨hrn, hEball, hvol⟩ := hr n
      obtain ⟨hEm, hEc⟩ := hE n
      have hEB : E n ⊆ closedBall x (r n) := hEball.trans ball_subset_closedBall
      have hVB : volume.real (closedBall x (r n)) = volume.real (ball x (r n)) := by
        simp only [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]
      have hVBpos : 0 < volume.real (closedBall x (r n)) := by
        rw [hVB, measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos volume x hrn).ne' measure_ball_lt_top.ne
      have hVE : a * volume.real (closedBall x (r n)) ≤ volume.real (E n) := hVB ▸ hvol
      have hVEpos : 0 < volume.real (E n) := lt_of_lt_of_le (mul_pos ha hVBpos) hVE
      have hEfin : volume (E n) ≠ ⊤ :=
        ((measure_mono hEball).trans_lt measure_ball_lt_top).ne
      haveI : IsFiniteMeasure (volume.restrict (E n)) := isFiniteMeasure_restrict.mpr hEfin
      haveI : IsFiniteMeasure (volume.restrict (closedBall x (r n))) :=
        isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
      have hfE : IntegrableOn f (E n) := hf.mono_set hEc
      have hconst : IntegrableOn (fun _ => f x) (E n) := integrable_const _
      have h1 : (⨍ y in E n, f y ∂volume) - f x =
          (volume.real (E n))⁻¹ * ∫ y in E n, (f y - f x) ∂volume := by
        rw [setAverage_eq, integral_sub hfE hconst, setIntegral_const, smul_eq_mul, smul_eq_mul]
        field_simp
      have h2 : ∫ y in E n, ‖f y - f x‖ ∂volume = ∫ y in E n, ‖g y - g x‖ ∂volume := by
        apply setIntegral_congr_fun hEm
        intro y hy
        simp only [hgdef, Set.indicator_of_mem (hEc hy), Set.indicator_of_mem hxc]
      have hgi : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x (r n)) :=
        (hg.integrableOn.sub (integrable_const (g x))).norm
      have h3 : ∫ y in E n, ‖g y - g x‖ ∂volume ≤ ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
        setIntegral_mono_set hgi (Eventually.of_forall (fun y => norm_nonneg _))
          hEB.eventuallyLE
      have h4 : ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume =
          volume.real (closedBall x (r n)) * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
        rw [setAverage_eq, smul_eq_mul]
        field_simp
      have hAn : 0 ≤ ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
          (integral_nonneg (fun y => norm_nonneg _))
      rw [h1, norm_mul, norm_inv, Real.norm_of_nonneg hVEpos.le]
      have h5 : ‖∫ y in E n, (f y - f x) ∂volume‖ ≤
          volume.real (closedBall x (r n)) * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
        calc ‖∫ y in E n, (f y - f x) ∂volume‖ ≤ ∫ y in E n, ‖f y - f x‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ = ∫ y in E n, ‖g y - g x‖ ∂volume := h2
          _ ≤ _ := h3
          _ = _ := h4
      calc (volume.real (E n))⁻¹ * ‖∫ y in E n, (f y - f x) ∂volume‖
          ≤ (volume.real (E n))⁻¹ *
            (volume.real (closedBall x (r n)) * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume) :=
            mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hVEpos.le)
        _ ≤ a⁻¹ * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hAn
          rw [inv_mul_le_iff₀ hVEpos]
          calc volume.real (closedBall x (r n)) = a * volume.real (closedBall x (r n)) * a⁻¹ := by
                field_simp
            _ ≤ volume.real (E n) * a⁻¹ := mul_le_mul_of_nonneg_right hVE (inv_nonneg.mpr ha.le)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) key ?_
    simpa using hA.const_mul a⁻¹
