import OMAStatements.S_mo_441448
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.MO441448P

universe u

lemma union_closedBalls (x ε : ℝ) (hε : 0 < ε) :
    (⋃ n : ℕ, Metric.closedBall x (ε * (1 - 1 / ((n : ℝ) + 2)))) = Metric.ball x ε := by
  ext y
  simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  · intro hy
    have hpos : 0 < ε - dist y x := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist y x))
    refine ⟨n, ?_⟩
    have hn2 : ε / (ε - dist y x) < (n : ℝ) + 2 := by linarith
    have h3 : 1 / ((n : ℝ) + 2) < (ε - dist y x) / ε := by
      rw [div_lt_div_iff₀ (by positivity) hε]
      rw [div_lt_iff₀ hpos] at hn2
      linarith
    have h4 : ε * (1 / ((n : ℝ) + 2)) < ε * ((ε - dist y x) / ε) := mul_lt_mul_of_pos_left h3 hε
    have h5 : ε * ((ε - dist y x) / ε) = ε - dist y x := by field_simp
    nlinarith

lemma open_of_closed (ρ ν : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (x : ℝ)
    (L : ENNReal) (hL : L ≠ ⊤) (hpos : ∀ ε > 0, 0 < ν (Metric.ball x ε))
    (hc : Tendsto (fun r => ρ (Metric.closedBall x r) / ν (Metric.closedBall x r)) (𝓝[>] 0)
      (𝓝 L)) :
    Tendsto (fun ε => (ρ (Metric.ball x ε)).toReal / (ν (Metric.ball x ε)).toReal) (𝓝[>] 0)
      (𝓝 L.toReal) := by
  have hcR : Tendsto (fun r => (ρ (Metric.closedBall x r)).toReal /
      (ν (Metric.closedBall x r)).toReal) (𝓝[>] 0) (𝓝 L.toReal) := by
    have h1 := (ENNReal.tendsto_toReal hL).comp hc
    refine h1.congr' (Eventually.of_forall (fun r => ?_))
    simp only [Function.comp, ENNReal.toReal_div]
  rw [Metric.tendsto_nhdsWithin_nhds] at hcR ⊢
  intro η hη
  obtain ⟨δ, hδ, hδc⟩ := hcR (η / 2) (by positivity)
  refine ⟨δ, hδ, fun {ε} hε hdist => ?_⟩
  have hε0 : 0 < ε := hε
  have hεδ : ε < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
    exact hdist
  set r : ℕ → ℝ := fun n => ε * (1 - 1 / ((n : ℝ) + 2)) with hr
  have hr_pos : ∀ n, 0 < r n := by
    intro n
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hr]
    nlinarith
  have hr_lt : ∀ n, r n < ε := by
    intro n
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hr]
    nlinarith
  have hr_mono : Monotone r := by
    intro m n hmn
    simp only [hr]
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    nlinarith
  have hsets : Monotone (fun n => Metric.closedBall x (r n)) :=
    fun m n hmn => Metric.closedBall_subset_closedBall (hr_mono hmn)
  have hU := union_closedBalls x ε hε0
  have tρ : Tendsto (fun n => ρ (Metric.closedBall x (r n))) atTop (𝓝 (ρ (Metric.ball x ε))) := by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hsets
  have tν : Tendsto (fun n => ν (Metric.closedBall x (r n))) atTop (𝓝 (ν (Metric.ball x ε))) := by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hsets
  have tρR := (ENNReal.tendsto_toReal (measure_ne_top ρ (Metric.ball x ε))).comp tρ
  have tνR := (ENNReal.tendsto_toReal (measure_ne_top ν (Metric.ball x ε))).comp tν
  have hνpos : 0 < (ν (Metric.ball x ε)).toReal :=
    ENNReal.toReal_pos (hpos ε hε0).ne' (measure_ne_top ν _)
  have tF := tρR.div tνR hνpos.ne'
  have hbound : ∀ n, dist ((ρ (Metric.closedBall x (r n))).toReal /
      (ν (Metric.closedBall x (r n))).toReal) L.toReal < η / 2 := by
    intro n
    apply hδc (hr_pos n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)]
    linarith [hr_lt n]
  have hle : dist ((ρ (Metric.ball x ε)).toReal / (ν (Metric.ball x ε)).toReal) L.toReal ≤ η / 2 :=
    le_of_tendsto (tF.dist tendsto_const_nhds)
      (Eventually.of_forall (fun n => (hbound n).le))
  linarith

theorem solved :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
      Measurable X → Measurable Y → ∀ C : Set ℝ, MeasurableSet C →
        ∀ᵐ x ∂(P.map X),
          Tendsto
            (fun ε : ℝ => P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ Metric.ball x ε}) /
              P.real {ω | X ω ∈ Metric.ball x ε})
            (𝓝[>] 0) (𝓝 (condDistrib Y X P x C).toReal) := by
  intro Ω _ P _ X Y hX hY C hC
  set ν := P.map X with hν
  set ρ := (P.restrict (Y ⁻¹' C)).map X with hρdef
  have hρ : ρ = ν.withDensity (fun x => condDistrib Y X P x C) := by
    ext B hB
    rw [withDensity_apply _ hB, hρdef, Measure.map_apply hX hB, Measure.restrict_apply (hX hB)]
    have h := compProd_map_condDistrib (mβ := inferInstance) (μ := P) (X := X) hY.aemeasurable
    have e1 : (ν ⊗ₘ condDistrib Y X P) (B ×ˢ C) = ∫⁻ x in B, condDistrib Y X P x C ∂ν :=
      Measure.compProd_apply_prod hB hC
    rw [hν, h, Measure.map_apply (hX.prodMk hY) (hB.prod hC)] at e1
    rw [← e1]
    congr 1
  have hrn : ρ.rnDeriv ν =ᵐ[ν] fun x => condDistrib Y X P x C := by
    rw [hρ]
    exact Measure.rnDeriv_withDensity ν (Kernel.measurable_coe _ hC)
  have hbes := Besicovitch.ae_tendsto_rnDeriv ρ ν
  have hsupp := ν.support_mem_ae
  filter_upwards [hbes, hrn, hsupp] with x hx1 hx2 hx3
  rw [hx2] at hx1
  have hpos : ∀ ε > 0, 0 < ν (Metric.ball x ε) := fun ε hε =>
    (Measure.mem_support_iff_forall x).mp hx3 _ (Metric.ball_mem_nhds x hε)
  have hfin : condDistrib Y X P x C ≠ ⊤ := measure_ne_top _ _
  have hconv := open_of_closed ρ ν x _ hfin hpos hx1
  refine hconv.congr' (Eventually.of_forall (fun ε => ?_))
  simp only [hρdef, hν, Measure.map_apply hX Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply (hX Metric.isOpen_ball.measurableSet), measureReal_def]
  rw [Set.inter_comm]
  rfl

end OMA.MO441448P

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := OMA.MO441448P.solved
