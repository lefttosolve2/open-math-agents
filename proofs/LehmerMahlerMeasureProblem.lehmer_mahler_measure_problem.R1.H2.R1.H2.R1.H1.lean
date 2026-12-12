import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1

-- Step LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H2.R1
-- Credit: @para1lel

open Polynomial LehmerMahlerMeasureProblem
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.lean#L44-L47 (via LTS Wiki)
open OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1 (bridge)

/-- Northcott makes the set of measures in `(1, 2]` finite at bounded degree.
Adjoining `2` gives a minimum even when that set is empty. -/
private lemma bounded_degree_gap (d : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.natDegree ≤ d → 1 < mahlerMeasureZ f → c ≤ mahlerMeasureZ f := by
  have hf : Set.Finite {f : ℤ[X] | f.natDegree ≤ d ∧ mahlerMeasureZ f ≤ 2} := by
    simpa only [bridge, NNReal.coe_ofNat] using finite_mahlerMeasure_le d 2
  have hs := ((hf.image mahlerMeasureZ).inter_of_left (Set.Ioi 1)).insert 2
  obtain ⟨c, hc⟩ := hs.isCompact.exists_isLeast ⟨2, Set.mem_insert _ _⟩
  refine ⟨c, ?_, ?_⟩
  · rcases Set.mem_insert_iff.mp hc.1 with rfl | h
    · norm_num
    · exact h.2
  · intro f hdeg hgt
    rcases le_total (mahlerMeasureZ f) 2 with h | h
    · exact hc.2 (Set.mem_insert_of_mem _ ⟨⟨f, ⟨hdeg, h⟩, rfl⟩, hgt⟩)
    · exact (hc.2 (Set.mem_insert _ _)).trans h

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1.H1 := by
  obtain ⟨c, hc, h⟩ := bounded_degree_gap 4
  exact ⟨c, hc, fun f _ _ _ _ hdeg => h f hdeg.le⟩

