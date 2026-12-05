import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weak continuity in time of regular conditional probabilities

Source: https://mathoverflow.net/questions/69811

The process reveals which of two disjoint intervals contains its terminal value at
time one, and reveals the value itself at time two. Every preterminal conditional
law is absolutely continuous. The natural filtration is right continuous and
already equals the sigma field of the current observation at every time.
Conditioning identities are stated for all events in the completion by ambient
null sets, hence also for the natural augmentation in the question.
The obstruction is at the interior time one, where any choice of versions on
individual null sets still fails the bounded continuous test below.
-/

namespace OMA.S_mo_69811

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def lower : Measure ℝ := volume.restrict (Icc 0 1)
noncomputable def upper : Measure ℝ := volume.restrict (Icc 2 3)
noncomputable def P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (lower + upper)
def mark (w : ℝ) : ℝ := if w < 3 / 2 then 0 else 1

def X (t w : ℝ) : ℝ := if t < 1 then 0 else if t < 2 then mark w else w

abbrev observed (t : ℝ) : MeasurableSpace ℝ := MeasurableSpace.comap (X t) (borel ℝ)

abbrev history (t : ℝ) : MeasurableSpace ℝ := ⨆ s : Iic t, observed s

abbrev rightHistory (t : ℝ) : MeasurableSpace ℝ := ⨅ s : Ioi t, history s

/-- An event in the filtration augmented by all ambient null sets. -/
def AugmentedEvent (t : ℝ) (A : Set ℝ) : Prop :=
  ∃ B, MeasurableSet[rightHistory t] B ∧ A =ᵐ[P] B

/-- The regular conditional distribution identity for a real-valued terminal state. -/
def ConditioningLaw (K : ℝ → ℝ → Measure ℝ) : Prop :=
  (∀ t w, IsProbabilityMeasure (K t w)) ∧
  (∀ t, ∃ k : ℝ → Measure ℝ, Measurable k ∧
    (∀ x, IsProbabilityMeasure (k x)) ∧ K t =ᵐ[P] k ∘ X t) ∧
  ∀ t A B, AugmentedEvent t A → MeasurableSet B →
    (∫⁻ w in A, K t w B ∂P) = P (A ∩ X 2 ⁻¹' B)

def test (x : ℝ) : ℝ := max 0 (min 1 (x - 1))

theorem main :
    IsProbabilityMeasure P ∧
    P.map (X 2) ≪ volume ∧
    (∀ t, Measurable (X t)) ∧
    (∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t ∧
      ∃ l, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l)) ∧
    (∀ t, rightHistory t = observed t) ∧
    Continuous test ∧ (∀ x, test x ∈ Icc 0 1) ∧
    ∃ K, ConditioningLaw K ∧
      (∀ t < (2 : ℝ), ∃ k : ℝ → Measure ℝ, Measurable k ∧
        K t = k ∘ X t ∧ ∀ x, k x ≪ volume) ∧
      (∀ L : ℝ → ℝ → Measure ℝ,
        ConditioningLaw L →
        ∀ᵐ w ∂P, ¬ ContinuousWithinAt (fun t => ∫ x, test x ∂L t w) (Icc 0 2) 1) := by
  sorry

end

end OMA.S_mo_69811
