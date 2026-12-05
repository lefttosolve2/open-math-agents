import OMAStatements.S_arxiv_2409_02801

open OMA.S_arxiv_2409_02801

private def u : List Nat := [1, 0, 2, 1, 0, 1, 2, 1, 0]
private def v : List Nat := [1, 0, 2, 1, 0, 1, 0, 2, 1]

private def observation (w : List Nat) : Option ℚ :=
  (crystalWord 2 [1] w).map fun p => p (1 / 10) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) := by
  intro h
  have partitionU : spinWord 2 [1] u = some [[3, 3, 2, 1]] := by decide_cbv
  have partitionV : spinWord 2 [1] v = some [[3, 3, 2, 1]] := by decide_cbv
  have colorsU : validWord 2 u := by simp [validWord, u]
  have colorsV : validWord 2 v := by simp [validWord, v]
  have equalPaths := ((h 2 (by decide) [1] (by decide) (by simp) (by simp)).2
    u v colorsU colorsV).mp (partitionU.trans partitionV.symm)
  have equalObservations : observation u = observation v := by
    unfold observation
    rw [equalPaths]
  have differentObservations : observation u ≠ observation v := by decide_cbv
  exact differentObservations equalObservations
