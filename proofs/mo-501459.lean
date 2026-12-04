import OMAStatements.S_mo_501459
import Mathlib

namespace OMA.MO501459

open MeasureTheory

/-- S1 for an arbitrary finite measure: the superposition `g ↦ g ∘ u` is a Lipschitz map from
bounded continuous functions to `L²`, so it preserves strong measurability. -/
lemma s1 {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ)
    (hf : AEStronglyMeasurable f μ) (u : Lp ℝ 2 ν) :
    ∃ y : Ω → Lp ℝ 2 ν, (∀ ω, (y ω : α → ℝ) =ᵐ[ν] fun x => f ω (u x)) ∧
      AEStronglyMeasurable y μ := by
  have hmem : ∀ g : BoundedContinuousFunction ℝ ℝ, MemLp (fun x => g (u x)) 2 ν := fun g =>
    MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
      (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (u x))
  have hne : ν Set.univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ν _)
  have hΦ : LipschitzWith (ν Set.univ ^ (2 : ENNReal).toReal⁻¹).toNNReal
      (fun g : BoundedContinuousFunction ℝ ℝ => (hmem g).toLp (fun x => g (u x))) := by
    intro g h
    rw [Lp.edist_toLp_toLp, ENNReal.coe_toNNReal hne, edist_dist, dist_eq_norm]
    exact eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
      simpa using (g - h).norm_coe_le_norm (u x))
  exact ⟨fun ω => (hmem (f ω)).toLp (fun x => f ω (u x)), fun ω => MemLp.coeFn_toLp _,
    hΦ.continuous.comp_aestronglyMeasurable hf⟩

end OMA.MO501459

open MeasureTheory OMA.MO501459 in
theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  refine ⟨?_, ?_⟩
  · intro n D _ hD Ω _ μ f hf u
    have : IsFiniteMeasure (volume.restrict D) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
    exact s1 (volume.restrict D) Ω μ f hf u
  · intro H
    have hsb : ∀ x : ℝ, ‖Real.sin x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x
    have h := H 1 (Metric.ball 0 1) Metric.isOpen_ball Metric.isBounded_ball Unit
      (Measure.dirac ())
      (fun _ => BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1 hsb)
      aestronglyMeasurable_const ?_
    · obtain ⟨ω, a, b, hab⟩ := h.exists
      have : IsFiniteMeasure
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
      have hpos : 0 < (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
          Set.univ := by
        rw [Measure.restrict_apply_univ]
        exact Metric.measure_ball_pos volume 0 one_pos
      have h0 := hab 0
      rw [map_zero] at h0
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      let u1 : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
        (memLp_const (Real.pi / 2)).toLp (fun _ => Real.pi / 2)
      have hu1 : (u1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
          fun _ => Real.pi / 2 := MemLp.coeFn_toLp _
      have h1 := hab u1
      have h2 := hab ((2 : ℝ) • u1)
      rw [map_smul] at h2
      have hs1 := Lp.coeFn_smul (2 : ℝ) u1
      have hs2 := Lp.coeFn_smul (2 : ℝ) (b u1)
      have hfalse : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
          False := by
        filter_upwards [h0, hz, hu1, h1, h2, hs1, hs2] with x e0 ez eu1 e1 e2 es1 es2
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.smul_apply,
          smul_eq_mul] at e0 e1 e2 es1 es2
        rw [Pi.zero_apply] at ez
        rw [ez, Real.sin_zero, add_zero] at e0
        rw [eu1, Real.sin_pi_div_two, ← e0, zero_add] at e1
        rw [es1, eu1, es2, ← e1, ← e0] at e2
        have h3 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
        rw [h3, Real.sin_pi] at e2
        norm_num at e2
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
      rw [hfalse] at hpos
      simp at hpos
    · refine Filter.Eventually.of_forall fun ω => ⟨1, fun u v => ?_⟩
      rw [ENNReal.ofReal_one, one_mul]
      apply eLpNorm_mono
      intro x
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le _ _
