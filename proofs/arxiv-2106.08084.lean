import OMAStatements.S_arxiv_2106_08084

namespace OMA.X_arxiv_2106_08084

open OMA.S_arxiv_2106_08084 Filter MeasureTheory Metric Set
open scoped Topology

lemma cube_meas (d : ℕ) : MeasurableSet (cube d) := by
  have he : cube d = ⋂ i : Fin (d + 1), (fun x : Space d => x i) ⁻¹' Icc 0 1 := by
    ext x
    simp [cube]
  rw [he]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable (fun x : Space d => x i)) measurableSet_Icc

lemma abs_avg_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {g : α → ℝ} (hg : IntegrableOn g s μ) (h₀ : μ s ≠ 0) (hfin : μ s ≠ ⊤) (c : ℝ) :
    |(⨍ y in s, g y ∂μ) - c| ≤ (μ.real s)⁻¹ * ∫ y in s, ‖g y - c‖ ∂μ := by
  have hconst : IntegrableOn (fun _ : α => c) s μ := integrableOn_const hfin
  have he : (⨍ y in s, g y ∂μ) - c = (μ.real s)⁻¹ * ∫ y in s, g y - c ∂μ := by
    conv_lhs =>
      rw [← setAverage_const h₀ hfin c, setAverage_eq, setAverage_eq,
        smul_eq_mul, smul_eq_mul, ← mul_sub, ← integral_sub hg hconst]
  have hi : 0 ≤ (μ.real s)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  rw [he, abs_mul, abs_of_nonneg hi]
  apply mul_le_mul_of_nonneg_left _ hi
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ.restrict s) (fun y => g y - c))

lemma estimate {d : ℕ} {g : Space d → ℝ} (hg : Integrable g volume)
    (x : Space d) {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) {E : Set (Space d)}
    (hsub : E ⊆ ball x ρ) (hvol : a * volume.real (ball x ρ) ≤ volume.real E) :
    |(⨍ y in E, g y ∂volume) - g x| ≤ a⁻¹ * (⨍ y in closedBall x ρ, ‖g y - g x‖ ∂volume) := by
  have hsub' := hsub.trans ball_subset_closedBall
  have hfin : volume E ≠ ⊤ := ((measure_mono hsub').trans_lt measure_closedBall_lt_top).ne
  have hb : 0 < volume.real (ball x ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  have he : 0 < volume.real E := (mul_pos ha hb).trans_le hvol
  have hE : volume E ≠ 0 := fun h => he.ne' (by simp [measureReal_def, h])
  have hf : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x ρ) volume :=
    (hg.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hmono : (∫ y in E, ‖g y - g x‖ ∂volume) ≤ ∫ y in closedBall x ρ, ‖g y - g x‖ ∂volume :=
    setIntegral_mono_set hf (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall hsub')
  have hball : volume.real (closedBall x ρ) = volume.real (ball x ρ) :=
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x ρ
  calc
    _ ≤ (volume.real E)⁻¹ * ∫ y in E, ‖g y - g x‖ ∂volume :=
      abs_avg_le hg.integrableOn hE hfin _
    _ ≤ (a * volume.real (ball x ρ))⁻¹ * ∫ y in closedBall x ρ, ‖g y - g x‖ ∂volume := by
      apply mul_le_mul (inv_anti₀ (mul_pos ha hb) hvol) hmono
      · exact integral_nonneg (fun _ => norm_nonneg _)
      · exact inv_nonneg.mpr (mul_nonneg ha.le hb.le)
    _ = _ := by
      rw [setAverage_eq, smul_eq_mul, hball, mul_inv, mul_assoc]

end OMA.X_arxiv_2106_08084

open OMA.S_arxiv_2106_08084 OMA.X_arxiv_2106_08084 Filter MeasureTheory Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  let g := (cube d).indicator f
  have hg : Integrable g volume := hf.integrable_indicator (cube_meas d)
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (cube_meas d)] with x hx hxmem
  have hL : LebesguePointOnCube f x :=
    hx (fun _ : ℝ => x) id tendsto_id (eventually_nhdsWithin_of_forall fun r hr => by
      have hr' : 0 < r := hr
      change x ∈ closedBall x (1 * r)
      rw [one_mul]
      exact mem_closedBall_self hr'.le)
  refine ⟨hL, ?_⟩
  intro E hE h
  obtain ⟨a, r, ha, hlim, hr⟩ := h
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => (hr n).1)⟩
  have hLn := hL.comp hr'
  change Tendsto (fun n => ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume) atTop (𝓝 0) at hLn
  have hB : Tendsto (fun n => a⁻¹ * (⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hLn
  have hfx : g x = f x := indicator_of_mem hxmem _
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hB
  have he : (⨍ y in E n, f y ∂volume) = (⨍ y in E n, g y ∂volume) := by
    apply setAverage_congr_fun (hE n).1
    exact Eventually.of_forall (fun y hy => (indicator_of_mem ((hE n).2 hy) f).symm)
  rw [Real.dist_eq, he, ← hfx]
  exact estimate hg x (hr n).1 ha (hr n).2.1 (hr n).2.2
