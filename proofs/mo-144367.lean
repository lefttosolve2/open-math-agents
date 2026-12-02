import OMAStatements.S_mo_144367
import Mathlib

open Matrix OMA.S_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let B := Matrix.GeneralLinearGroup.mkOfDetNeZero P (by norm_num [P, Matrix.det_fin_two])
  let W : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (1 : Fin 2))
  have hI : Invariant (1 : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv
    simpa using hv
  have hB : Invariant P W := (h 2 1 B (by simp) W).mp hI
  have mem : (![1, 0] : Fin 2 → ℝ) ∈ W := by simp [W]
  have contra := hB _ mem
  norm_num [W, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at contra
