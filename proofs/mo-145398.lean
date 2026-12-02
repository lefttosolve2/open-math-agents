import OMAStatements.S_mo_145398
import Mathlib

/-!
Proof of mo-145398. The measurable sets where two probability measures agree contain `∅`,
are closed under complements (`μ Aᶜ = 1 - μ A`) and under countable disjoint unions
(countable additivity), so they form a Dynkin system. On `Fin 4`, agreement on the two-point
sets `{i, j}` gives `μ{i} + μ{j} = ν{i} + ν{j}` for `i ≠ j`; for distinct `i, j, l` this yields
`μ{i} = ν{i}` (in real numbers, all values being finite), and measures on a finite type agree
when they agree on singletons.
-/

open OMA.S_mo_145398 MeasureTheory

namespace OMA.P_mo_145398

theorem pair_eq (μ ν : Measure (Fin 4)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (Fin 4), (A = ∅ ∨ A = Set.univ ∨ A.ncard = 2) → μ A = ν A)
    (i j : Fin 4) (hij : i ≠ j) :
    (μ {i}).toReal + (μ {j}).toReal = (ν {i}).toReal + (ν {j}).toReal := by
  have hA := h {i, j} (Or.inr (Or.inr (Set.ncard_pair hij)))
  have hd : Disjoint ({i} : Set (Fin 4)) {j} := Set.disjoint_singleton.2 hij
  rw [Set.insert_eq, measure_union hd (measurableSet_singleton j),
    measure_union hd (measurableSet_singleton j)] at hA
  have := congrArg ENNReal.toReal hA
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this

end OMA.P_mo_145398

open OMA.P_mo_145398 in
theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ ν _ _
    refine ⟨⟨fun A => MeasurableSet A ∧ μ A = ν A, ⟨MeasurableSet.empty, by simp⟩, ?_, ?_⟩,
      fun A => Iff.rfl⟩
    · rintro A ⟨hA, hμν⟩
      refine ⟨hA.compl, ?_⟩
      rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA, hμν]
    · intro f hf hfA
      refine ⟨MeasurableSet.iUnion fun i => (hfA i).1, ?_⟩
      rw [measure_iUnion hf fun i => (hfA i).1, measure_iUnion hf fun i => (hfA i).1]
      exact tsum_congr fun i => (hfA i).2
  · intro μ ν _ _ h
    refine Measure.ext_of_singleton fun a => ?_
    have key : (μ {a}).toReal = (ν {a}).toReal := by
      have p := pair_eq μ ν h
      fin_cases a
      · have := p 0 1 (by decide); have := p 0 2 (by decide); have := p 1 2 (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at *
        linarith
      · have := p 1 0 (by decide); have := p 1 2 (by decide); have := p 0 2 (by decide)
        simp only [Fin.mk_one, Fin.isValue] at *
        linarith
      · have := p 2 0 (by decide); have := p 2 1 (by decide); have := p 0 1 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at *
        linarith
      · have := p 3 0 (by decide); have := p 3 1 (by decide); have := p 0 1 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at *
        linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key
