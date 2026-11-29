import OMAStatements.S_mo_145398
import Mathlib

open MeasureTheory

theorem OMA.P145398.part1 (Ω : Type) [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ D : MeasurableSpace.DynkinSystem Ω, ∀ A, D.Has A ↔ (MeasurableSet A ∧ μ A = ν A) := by
  refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A,
            has_empty := ⟨MeasurableSet.empty, by simp⟩,
            has_compl := ?_,
            has_iUnion_nat := ?_ }, fun A => Iff.rfl⟩
  · intro A hA
    obtain ⟨hA, h⟩ := hA
    refine ⟨hA.compl, ?_⟩
    rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA, h]
  · intro f hd hf
    refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), ?_⟩
    rw [measure_iUnion hd (fun i => (hf i).1), measure_iUnion hd (fun i => (hf i).1)]
    exact tsum_congr (fun i => (hf i).2)

theorem OMA.P145398.part2 (μ ν : Measure (Fin 4)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (Fin 4), (A = ∅ ∨ A = Set.univ ∨ A.ncard = 2) → μ A = ν A) : μ = ν := by
  have hpair : ∀ a b : Fin 4, a ≠ b → μ {a} + μ {b} = ν {a} + ν {b} := by
    intro a b hab
    have e : ({a, b} : Set (Fin 4)) = {a} ∪ {b} := Set.insert_eq a {b}
    have hd : Disjoint ({a} : Set (Fin 4)) {b} := Set.disjoint_singleton.mpr hab
    have := h {a, b} (Or.inr (Or.inr (Set.ncard_pair hab)))
    rwa [e, measure_union hd (measurableSet_singleton b),
      measure_union hd (measurableSet_singleton b)] at this
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → μ {a} = ν {a} := by
    intro a b c hab hac hbc
    have r1 := congrArg ENNReal.toReal (hpair a b hab)
    have r2 := congrArg ENNReal.toReal (hpair a c hac)
    have r3 := congrArg ENNReal.toReal (hpair b c hbc)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at r1 r2 r3
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    linarith
  rw [Measure.ext_iff_singleton]
  intro a
  fin_cases a
  · exact key 0 1 2 (by decide) (by decide) (by decide)
  · exact key 1 0 2 (by decide) (by decide) (by decide)
  · exact key 2 0 1 (by decide) (by decide) (by decide)
  · exact key 3 0 1 (by decide) (by decide) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_145398.main :=
  ⟨fun Ω _ μ ν _ _ => OMA.P145398.part1 Ω μ ν, fun μ ν _ _ h => OMA.P145398.part2 μ ν h⟩
