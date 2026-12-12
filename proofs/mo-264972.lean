import OMAStatements.S_mo_264972
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_264972
open MeasureTheory ProbabilityTheory

lemma not_cont_bump (a : ℝ) : ¬ Continuous (fun t : ℝ => if a = t then (1 : ℝ) else 0) := by
  intro h
  have hI := intermediate_value_univ (a + 1) a h
  have : (1/2 : ℝ) ∈ Set.Icc ((fun t : ℝ => if a = t then (1 : ℝ) else 0) (a + 1))
      ((fun t : ℝ => if a = t then (1 : ℝ) else 0) a) := by
    simp only [if_true]
    rw [if_neg (by linarith)]
    norm_num
  obtain ⟨t, ht⟩ := hI this
  simp only at ht
  split_ifs at ht <;> norm_num at ht

theorem solution_aux : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT : Measurable T) (hd : ∀ t, ∀ᵐ w ∂μ, T w ≠ t)
    (Y : ℝ → Ω → ℝ) (hm : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => Y t w)),
    ∃ X : ℝ → Ω → ℝ, (∀ t, Measurable (X t)) ∧ (∀ t, X t =ᵐ[μ] Y t) ∧
      (∀ (n : ℕ) (s : Fin n → ℝ), μ.map (fun w i => X (s i) w) = μ.map (fun w i => Y (s i) w)) ∧
      (∀ᵐ w ∂μ, ¬ Continuous (fun t => X t w)) := by
  intro Ω _ μ _ T hT hd Y hm hc
  have hae : ∀ t, (fun w => Y t w + if T w = t then (1 : ℝ) else 0) =ᵐ[μ] Y t := by
    intro t
    filter_upwards [hd t] with w hw
    simp [hw]
  refine ⟨fun t w => Y t w + if T w = t then (1 : ℝ) else 0, fun t => ?_, hae, ?_, ?_⟩
  · refine (hm t).add (Measurable.ite ?_ measurable_const measurable_const)
    exact hT (measurableSet_singleton t)
  · intro n s
    apply Measure.map_congr
    have : ∀ᵐ w ∂μ, ∀ i, (Y (s i) w + if T w = s i then (1 : ℝ) else 0) = Y (s i) w :=
      ae_all_iff.2 (fun i => hae (s i))
    filter_upwards [this] with w hw
    funext i
    exact hw i
  · filter_upwards [hc] with w hw hX
    apply not_cont_bump (T w)
    have := hX.sub hw
    convert this using 1
    funext t
    simp

end OMA.S_mo_264972

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := OMA.S_mo_264972.solution_aux
