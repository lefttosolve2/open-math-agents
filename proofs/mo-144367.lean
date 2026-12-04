import OMAStatements.S_mo_144367
import Mathlib.LinearAlgebra.Matrix.Swap

open Matrix OMA.S_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  let W : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {v | v 1 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro u v hu hv
        change u 1 + v 1 = 0
        rw [hu, hv, add_zero]
      smul_mem' := by
        intro r v hv
        change r * v 1 = 0
        rw [hv, mul_zero] }
  let B : GL (Fin 2) ℝ := GeneralLinearGroup.swap ℝ 1 0
  have hI : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv
    simpa using hv
  have hB := (h 2 1 B (by simp) W).mp hI
  have he := hB (fun i => if i = 0 then 1 else 0) (by
    change (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0
    simp)
  change (Matrix.swap ℝ (1 : Fin 2) 0 *ᵥ (fun i => if i = 0 then 1 else 0)) 1 = 0 at he
  simpa using he
