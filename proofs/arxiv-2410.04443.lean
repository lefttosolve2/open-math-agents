import OMAStatements.S_arxiv_2410_04443
import Mathlib

namespace OMA.S_arxiv_2410_04443

open MeasureTheory ProbabilityTheory

def pA : Parameters := ⟨0, 1, 0, 0, 1, 1⟩
def pB : Parameters := ⟨0, 2, 0, 0, 1, 1⟩

theorem pA_adm : pA.Admissible := by
  simp [Parameters.Admissible, pA]

theorem pB_adm : pB.Admissible := by
  simp [Parameters.Admissible, pB]

theorem obsA : observations 1 pA = fun z => z.2.2 := by
  funext z n
  simp [observations, pA]

theorem obsB : observations 1 pB = fun z => z.2.2 := by
  funext z n
  simp [observations, pB]

theorem pathAB : pathMeasure 1 1 pB = pathMeasure 1 1 pA := by
  simp [pathMeasure, drift, pA, pB]

theorem lawAB : observationLaw 1 1 pB = observationLaw 1 1 pA := by
  unfold observationLaw
  rw [pathAB, obsA, obsB]

instance pathProb : IsProbabilityMeasure (pathMeasure 1 1 pA) := by
  unfold pathMeasure
  infer_instance

instance lawProb : IsProbabilityMeasure (observationLaw 1 1 pA) := by
  unfold observationLaw
  rw [obsA]
  exact Measure.isProbabilityMeasure_map (measurable_snd.comp measurable_snd).aemeasurable

end OMA.S_arxiv_2410_04443

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro hmain
  obtain ⟨est, hest⟩ := hmain 1 1 one_pos one_pos OMA.S_arxiv_2410_04443.pA
    OMA.S_arxiv_2410_04443.pA_adm
  have e1 := hest OMA.S_arxiv_2410_04443.pA OMA.S_arxiv_2410_04443.pA_adm
  have e2 := hest OMA.S_arxiv_2410_04443.pB OMA.S_arxiv_2410_04443.pB_adm
  rw [OMA.S_arxiv_2410_04443.lawAB] at e2
  obtain ⟨y, hy1, hy2⟩ := (e1.and e2).exists
  have h := tendsto_nhds_unique hy1.2 hy2.2
  simp [OMA.S_arxiv_2410_04443.Parameters.coordinates, OMA.S_arxiv_2410_04443.pA,
    OMA.S_arxiv_2410_04443.pB] at h
