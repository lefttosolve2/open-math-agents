import OMAStatements.S_mo_248389
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory OMA.S_mo_248389
open scoped ENNReal
namespace LogTail

lemma standard_real : @StandardBorelSpace ℝ (borel ℝ) :=
  (inferInstance : StandardBorelSpace ℝ)

lemma borel_eq (G : MeasurableSpace ℝ) (h : G ≤ borel ℝ)
    (hc : @MeasurableSpace.CountablyGenerated ℝ G)
    (hs : @MeasurableSingletonClass ℝ G) : G = borel ℝ := by
  have hm : @Measurable ℝ ℝ (borel ℝ) G id := fun _ ht => h _ ht
  have he := @Measurable.map_measurableSpace_eq ℝ ℝ (borel ℝ)
    standard_real G inferInstance id hm Function.surjective_id
  simpa using he.symm

lemma count_layers (y : ℝ) :
    (∑' n : ℕ, if (n:ℝ)+1 ≤ |y| then (1:ℝ≥0∞) else 0) = ⌊|y|⌋₊ := by
  rw [tsum_eq_sum (s := Finset.range ⌊|y|⌋₊)]
  · rw [Finset.sum_congr (s₂ := Finset.range ⌊|y|⌋₊) (g := fun _ => (1:ℝ≥0∞)) rfl]
    · simp
    intro n hn
    apply if_pos
    have h := Nat.le_floor_iff (abs_nonneg y) |>.mp (Finset.mem_range.mp hn)
    simpa using h
  intro n hn
  apply if_neg
  intro h
  apply hn
  rw [Finset.mem_range]
  exact (Nat.le_floor_iff (abs_nonneg y)).mpr (by simpa)

lemma tails_eq (μ : Measure ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∑' n : ℕ, μ {x | (n:ℝ) + 1 ≤ |g x|}) =
      ∫⁻ x, (⌊|g x|⌋₊ : ℝ≥0∞) ∂μ := by
  let A := fun n : ℕ => {x | (n:ℝ) + 1 ≤ |g x|}
  have hm (n) : MeasurableSet (A n) := measurableSet_le measurable_const (continuous_abs.measurable.comp hg)
  let F := fun n => (A n).indicator (1 : ℝ → ℝ≥0∞)
  have hF (n) : Measurable (F n) := measurable_const.indicator (hm n)
  have ht (n) : μ (A n) = ∫⁻ x, F n x ∂μ := (lintegral_indicator_one (hm n)).symm
  change (∑' n, μ (A n)) = _
  simp_rw [ht]
  rw [← lintegral_tsum (fun n => (hF n).aemeasurable)]
  apply lintegral_congr
  intro x
  simpa [F,A,Set.indicator] using count_layers (g x)

lemma finite_criterion (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable g μ ↔ (∑' n : ℕ, μ {x | (n:ℝ) + 1 ≤ |g x|}) < ∞ := by
  rw [tails_eq μ g hg]
  constructor
  · intro hi
    apply lt_of_le_of_lt _ hi.2
    apply lintegral_mono
    intro x
    change (⌊|g x|⌋₊ : ℝ≥0∞) ≤ ‖g x‖ₑ
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (abs_nonneg _))
  intro ht
  refine ⟨hg.aestronglyMeasurable,?_⟩
  have hle : ∀ x, ‖g x‖ₑ ≤ 1 + (⌊|g x|⌋₊ : ℝ≥0∞) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_natCast,add_comm,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
  apply lt_of_le_of_lt (lintegral_mono (μ := μ) hle)
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,ht⟩

end LogTail

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  refine ⟨LogTail.borel_eq,?_,?_⟩
  · intro α F G h μ g hg
    have hs : StronglyMeasurable[G] g := hg.stronglyMeasurable
    exact ⟨⟨integrable_of_integrable_trim h,fun hi => hi.trim h hs⟩,
      (integral_trim (μ := μ) h hs).symm⟩
  intro f hf h
  haveI : IsProbabilityMeasure (volume.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,h]
  have hm : Measurable (info f) := hf.ennreal_toReal.log.neg
  refine ⟨LogTail.finite_criterion _ _ hm,?_⟩
  rw [integrable_withDensity_iff hf (ae_lt_top hf (by rw [h]; simp))]
  simpa [info,neg_mul,mul_comm] using
    (integrable_neg_iff (f := fun x => (f x).toReal * Real.log (f x).toReal) (μ := volume))


