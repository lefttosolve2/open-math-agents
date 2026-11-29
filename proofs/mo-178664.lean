import OMAStatements.S_mo_178664
import Mathlib

/-!
# Proof of mo-178664 (MathOverflow question 178664)

AI-assisted (Claude). Credit: @timlantin.
Source: MO 178664, https://mathoverflow.net/questions/178664

Proof sketch. Write `F ω = ∫ X t ω dt` and `F_n ω = ∫_{-(n+1)}^{n+1} X t ω dt`. By pathwise
integrability `F_n → F` pointwise, so for every bounded continuous `φ`, dominated convergence
gives `∫ φ (F_n) → ∫ φ (F)`. The same holds for `Y`, and the hypothesis says the laws of the
truncated integrals agree for each `n`, so `∫ φ (F) = ∫ φ (G)`. Bounded continuous functions
separate finite Borel measures on `ℝ`, hence the laws agree.
(Non-negativity and path continuity are not needed.)
-/

namespace OMA.P178664

open MeasureTheory Filter Topology

lemma meas_full {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X)) :
    Measurable fun ω => ∫ t, X t ω := by
  have h := (hX.stronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ))).measurable
  exact h

lemma meas_set {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X)) (s : Set ℝ) :
    Measurable fun ω => ∫ t in s, X t ω := by
  have h := (hX.stronglyMeasurable.integral_prod_left
    (μ := (volume : Measure ℝ).restrict s)).measurable
  exact h

lemma meas_interval {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X)) (a b : ℝ) :
    Measurable fun ω => ∫ t in a..b, X t ω := by
  simp only [intervalIntegral]
  exact (meas_set X hX _).sub (meas_set X hX _)

lemma key {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    (hi : ∀ ω, Integrable fun t => X t ω) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, φ (∫ t in -((n : ℝ) + 1)..((n : ℝ) + 1), X t ω)) atTop
      (𝓝 (∫ ω, φ (∫ t, X t ω))) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp htop
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (φ.continuous.measurable.comp (meas_interval X hX _ _)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun ω => φ.norm_coe_le_norm _
  · refine Eventually.of_forall fun ω => ?_
    exact (φ.continuous.tendsto _).comp
      (intervalIntegral_tendsto_integral (hi ω) hbot htop)

lemma main_aux (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X Y : ℝ → Ω → ℝ)
    (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y))
    (hiX : ∀ ω, Integrable fun t => X t ω) (hiY : ∀ ω, Integrable fun t => Y t ω)
    (h : ∀ x : ℝ, 0 < x →
        Measure.map (fun ω => ∫ t in -x..x, X t ω) volume =
          Measure.map (fun ω => ∫ t in -x..x, Y t ω) volume) :
    Measure.map (fun ω => ∫ t, X t ω) volume = Measure.map (fun ω => ∫ t, Y t ω) volume := by
  have : IsFiniteMeasure (Measure.map (fun ω => ∫ t, X t ω) (volume : Measure Ω)) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (Measure.map (fun ω => ∫ t, Y t ω) (volume : Measure Ω)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map (meas_full X hX).aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map (meas_full Y hY).aemeasurable φ.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (key X hX hiX φ) ?_
  have heq : (fun n : ℕ => ∫ ω, φ (∫ t in -((n : ℝ) + 1)..((n : ℝ) + 1), X t ω)) =
      fun n : ℕ => ∫ ω, φ (∫ t in -((n : ℝ) + 1)..((n : ℝ) + 1), Y t ω) := by
    funext n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← integral_map (meas_interval X hX _ _).aemeasurable φ.continuous.aestronglyMeasurable,
      ← integral_map (meas_interval Y hY _ _).aemeasurable φ.continuous.aestronglyMeasurable,
      h _ hn]
  rw [heq]
  exact key Y hY hiY φ

end OMA.P178664

theorem OMA.solution : type_of% @OMA.S_mo_178664.main :=
  fun Ω _ _ X Y hX hY _ _ _ _ hiX hiY h => OMA.P178664.main_aux Ω X Y hX hY hiX hiY h
