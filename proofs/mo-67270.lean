import OMAStatements.S_mo_67270
import Mathlib

open OMA.S_mo_67270

/-- Shift row (i, 0) to block i + 1 and row (i, 1) to block i + 2. -/
def S7sigma (p : Fin 4 × Fin 2) : Fin 4 × Fin 2 :=
  if p.2 = 0 then (p.1 + 1, 0) else (p.1 + 2, 1)

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨fun p q => if q = S7sigma p then 1 else 0,
    fun p q => if p = S7sigma q then 1 else 0, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i j
    show Matrix.det (Matrix.of fun r s => if (j, s) = S7sigma (i, r) then (1 : ℚ) else 0) = 0
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    revert i j
    decide +kernel
  · decide +kernel
