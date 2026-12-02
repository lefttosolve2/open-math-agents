import OMAStatements.S_mo_145398

open MeasureTheory

namespace OMA.X_mo_145398

theorem pair (μ : Measure (Fin 4)) (i j : Fin 4) (h : i ≠ j) :
    μ ({i, j} : Set (Fin 4)) = μ {i} + μ {j} := by
  rw [Set.insert_eq, measure_union (by simpa using h) (measurableSet_singleton j)]

end OMA.X_mo_145398

theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨fun Ω _ μ ν _ _ => ?_, fun μ ν _ _ h => ?_⟩
  · refine ⟨{ Has := (fun A => MeasurableSet A ∧ μ A = ν A),
               has_empty := ⟨MeasurableSet.empty, by simp⟩,
               has_compl := by
                 intro a ha
                 exact ⟨ha.1.compl, by rw [prob_compl_eq_one_sub ha.1,
                   prob_compl_eq_one_sub ha.1, ha.2]⟩,
               has_iUnion_nat := by
                 intro f hd hf
                 refine ⟨MeasurableSet.iUnion fun i => (hf i).1, ?_⟩
                 rw [measure_iUnion hd (fun i => (hf i).1), measure_iUnion hd (fun i => (hf i).1)]
                 exact tsum_congr fun i => (hf i).2 }, fun A => Iff.rfl⟩
  · have hp : ∀ i j : Fin 4, i ≠ j → μ {i} + μ {j} = ν {i} + ν {j} := by
      intro i j hij
      rw [← OMA.X_mo_145398.pair μ i j hij, ← OMA.X_mo_145398.pair ν i j hij]
      apply h
      right; right
      rw [Set.ncard_pair hij]
    have hfin : ∀ (ρ : Measure (Fin 4)) [IsProbabilityMeasure ρ] (i : Fin 4), ρ {i} ≠ ⊤ :=
      fun ρ _ i => measure_ne_top ρ _
    have hr : ∀ i j : Fin 4, i ≠ j →
        (μ {i}).toReal + (μ {j}).toReal = (ν {i}).toReal + (ν {j}).toReal := by
      intro i j hij
      rw [← ENNReal.toReal_add (hfin μ i) (hfin μ j), ← ENNReal.toReal_add (hfin ν i) (hfin ν j),
        hp i j hij]
    have h01 := hr 0 1 (by decide)
    have h02 := hr 0 2 (by decide)
    have h12 := hr 1 2 (by decide)
    have h23 := hr 2 3 (by decide)
    have e0 : (μ {0}).toReal = (ν {0}).toReal := by linarith
    have e1 : (μ {1}).toReal = (ν {1}).toReal := by linarith
    have e2 : (μ {2}).toReal = (ν {2}).toReal := by linarith
    have e3 : (μ {3}).toReal = (ν {3}).toReal := by linarith
    apply Measure.ext_of_singleton
    intro a
    fin_cases a
    · exact (ENNReal.toReal_eq_toReal_iff' (hfin μ 0) (hfin ν 0)).mp e0
    · exact (ENNReal.toReal_eq_toReal_iff' (hfin μ 1) (hfin ν 1)).mp e1
    · exact (ENNReal.toReal_eq_toReal_iff' (hfin μ 2) (hfin ν 2)).mp e2
    · exact (ENNReal.toReal_eq_toReal_iff' (hfin μ 3) (hfin ν 3)).mp e3
