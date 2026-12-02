import OMAStatements.S_mo_145398
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ ν _ _
    refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A
              has_empty := ⟨MeasurableSet.empty, by simp⟩
              has_compl := ?_
              has_iUnion_nat := ?_ }, fun A => Iff.rfl⟩
    · rintro a ⟨ha, h⟩
      exact ⟨ha.compl, by rw [prob_compl_eq_one_sub ha, prob_compl_eq_one_sub ha, h]⟩
    · intro f hd hf
      refine ⟨MeasurableSet.iUnion fun i => (hf i).1, ?_⟩
      rw [measure_iUnion hd (fun i => (hf i).1), measure_iUnion hd (fun i => (hf i).1)]
      exact tsum_congr fun i => (hf i).2
  · intro μ ν _ _ h
    have pair : ∀ i j : Fin 4, i ≠ j →
        (μ {i}).toReal + (μ {j}).toReal = (ν {i}).toReal + (ν {j}).toReal := by
      intro i j hij
      have e := h {i, j} (Or.inr (Or.inr (Set.ncard_pair hij)))
      rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 hij) (measurableSet_singleton j),
        measure_union (Set.disjoint_singleton.2 hij) (measurableSet_singleton j)] at e
      have := congrArg ENNReal.toReal e
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → μ {a} = ν {a} := by
      intro a b c hab hac hbc
      have h1 := pair a b hab
      have h2 := pair a c hac
      have h3 := pair b c hbc
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    apply Measure.ext_of_singleton
    intro a
    fin_cases a
    · exact key 0 1 2 (by decide) (by decide) (by decide)
    · exact key 1 0 2 (by decide) (by decide) (by decide)
    · exact key 2 0 1 (by decide) (by decide) (by decide)
    · exact key 3 0 1 (by decide) (by decide) (by decide)
