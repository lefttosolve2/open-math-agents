import OMAStatements.S_mo_144367
import Mathlib

/-- The shear matrix as a unit of the matrix ring. -/
def OMA.mo144367B : GL (Fin 2) ℝ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The line of vectors with vanishing first coordinate. -/
def OMA.mo144367W : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {v | v 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [hx, mul_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  have hA : OMA.S_mo_144367.Invariant
      ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) OMA.mo144367W := by
    intro v hv
    simpa using hv
  have h1 := (h 2 1 OMA.mo144367B (by simp) OMA.mo144367W).mp hA
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ OMA.mo144367W := by
    change (![0, 1] : Fin 2 → ℝ) 0 = 0
    simp
  have h2 := h1 ![0, 1] hmem
  have h3 : ((OMA.mo144367B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![0, 1]) 0 = 0 := h2
  have h4 : ((OMA.mo144367B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![0, 1]) 0 = 1 := by
    change (Matrix.mulVec !![(1 : ℝ), 1; 0, 1] ![0, 1]) 0 = 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h4] at h3
  exact one_ne_zero h3
