import OMAStatements.S_mo_145398
import Mathlib

namespace OMA.D145398

open MeasureTheory

theorem key_main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
        ∃ D : MeasurableSpace.DynkinSystem Ω, ∀ A, D.Has A ↔ (MeasurableSet A ∧ μ A = ν A)) ∧
    (∀ (μ ν : MeasureTheory.Measure (Fin 4))
        [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
        (∀ A : Set (Fin 4), (A = ∅ ∨ A = Set.univ ∨ A.ncard = 2) → μ A = ν A) → μ = ν) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ ν _ _
    refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A
              has_empty := ⟨MeasurableSet.empty, by simp⟩
              has_compl := fun {a} h => ⟨h.1.compl, by
                rw [prob_compl_eq_one_sub h.1, prob_compl_eq_one_sub h.1, h.2]⟩
              has_iUnion_nat := fun {f} hd hf => ⟨MeasurableSet.iUnion (fun i => (hf i).1), by
                rw [measure_iUnion hd (fun i => (hf i).1), measure_iUnion hd (fun i => (hf i).1)]
                congr 1
                funext i
                exact (hf i).2⟩ }, fun A => Iff.rfl⟩
  · intro μ ν _ _ hA
    have key : ∀ a b : Fin 4, a ≠ b →
        (μ {a}).toReal + (μ {b}).toReal = (ν {a}).toReal + (ν {b}).toReal := by
      intro a b hab
      have h := hA {a, b} (Or.inr (Or.inr (Set.ncard_pair hab)))
      have hd : Disjoint ({a} : Set (Fin 4)) {b} := Set.disjoint_singleton.mpr hab
      rw [Set.insert_eq, measure_union hd (measurableSet_singleton b),
        measure_union hd (measurableSet_singleton b)] at h
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h]
    rw [Measure.ext_iff_singleton]
    intro i
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    have k01 := key 0 1 (by decide)
    have k02 := key 0 2 (by decide)
    have k12 := key 1 2 (by decide)
    have k03 := key 0 3 (by decide)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

end OMA.D145398

theorem OMA.solution : type_of% @OMA.S_mo_145398.main := OMA.D145398.key_main
