import OMAStatements.S_arxiv_2410_04443
import Mathlib
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2410_04443
open scoped NNReal Topology
private def par (c : ℝ) : Parameters := ⟨0, c, 0, 0, 1, 1⟩
private lemma law (c : ℝ) : observationLaw 1 1 (par c) =
    (pathMeasure 1 1 (par 1)).map (fun z : Paths => z.2.2) := by
  have eo : observations 1 (par c) = fun z : Paths => z.2.2 := by
    funext z n; simp [observations, par]
  have ep : pathMeasure 1 1 (par c) = pathMeasure 1 1 (par 1) := by simp [pathMeasure, par, drift]
  simp [observationLaw, eo, ep]
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro H
  have h₁ : (par 1).Admissible := by simp [par, Parameters.Admissible]
  have h₂ : (par 2).Admissible := by simp [par, Parameters.Admissible]
  obtain ⟨est, hc⟩ := H 1 1 (by norm_num) (by norm_num) _ h₁
  have ha := hc _ h₁
  have hb := hc _ h₂
  rw [law] at ha hb
  let μ : Measure (ℕ → ℝ) := (pathMeasure 1 1 (par 1)).map (fun z : Paths => z.2.2)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    letI : IsProbabilityMeasure (pathMeasure 1 1 (par 1)) := by unfold pathMeasure; infer_instance
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨y, hy⟩ := (ha.and hb).exists
  have e : (par 1).coordinates = (par 2).coordinates :=
    tendsto_nhds_unique hy.1.2 hy.2.2
  norm_num [par, Parameters.coordinates] at e
