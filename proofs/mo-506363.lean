import OMAStatements.S_mo_506363

-- Problem: mo-506363
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_506363.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO506363

open OMA.S_mo_506363

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def m : Mat := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
def nInv : Mat := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
def mNext : Mat := !![1, 0, 0; 0, 1, 0; 0, 1, 1]

def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def cycle : Equiv.Perm (Fin 3) := swap01.trans swap12

def upperC : Mat := !![1, -1, 0; 0, -1, 0; 0, 0, -1]
def a01 : Mat := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
def b01 : Mat := !![1, 1, 0; 0, -1, 0; 0, 0, 1]
def a12 : Mat := !![1, 0, 0; 0, 1, 1; 0, 0, 1]
def b12 : Mat := !![1, 0, 0; 0, 1, 1; 0, 0, -1]

private theorem vecThird {α : Type*} (x : α) (xs : Fin 2 → α) :
    Matrix.vecCons x xs (2 : Fin 3) = xs 1 := rfl

theorem cycleMatrix : cycle.permMatrix ℚ = (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem swap01Matrix : swap01.permMatrix ℚ = (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem swap12Matrix : swap12.permMatrix ℚ = (!![1, 0, 0; 0, 0, 1; 0, 1, 0] : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem matrixEntries : ∀ i j, m i j = 0 ∨ m i j = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem lowerM : IsLowerUni m := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem lowerNext : IsLowerUni mNext := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem inverseM : m⁻¹ = nInv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [vecThird, m, nInv, Matrix.one_apply]

theorem inverseCycle : (cycle.permMatrix ℚ)⁻¹ = (cycle.permMatrix ℚ).transpose := by
  rw [cycleMatrix]
  apply Matrix.inv_eq_left_inv
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [vecThird, Matrix.one_apply]

theorem conjugateM : conj cycle m = mNext := by
  rw [conj, inverseCycle, cycleMatrix]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [vecThird, m, mNext]

theorem regularM : AuslanderRegular m := by
  refine ⟨swap01, upperC, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [inverseM, swap01Matrix]
    ext i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [vecThird, m, nInv, upperC]

theorem bruhatM : IsBruhat m (swap01.permMatrix ℚ) := by
  refine ⟨a01, b01, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    norm_num [vecThird, a01]
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    norm_num [vecThird, b01]
  · rw [swap01Matrix]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [vecThird, m, a01, b01]

theorem bruhatNext : IsBruhat mNext (swap12.permMatrix ℚ) := by
  refine ⟨a12, b12, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    norm_num [vecThird, a12]
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    norm_num [vecThird, b12]
  · rw [swap12Matrix]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [vecThird, mNext, a12, b12]

theorem distinctEntry : swap01.permMatrix ℚ ≠ conj cycle (swap12.permMatrix ℚ) := by
  have leftEntry : swap01.permMatrix ℚ 0 1 = 1 := by decide
  have rightEntry : conj cycle (swap12.permMatrix ℚ) 0 1 = 0 := by
    rw [conj, inverseCycle, cycleMatrix, swap12Matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    norm_num [vecThird]
  intro h
  have entryEq := congrArg (fun X : Mat => X 0 1) h
  exact one_ne_zero (leftEntry.symm.trans (entryEq.trans rightEntry))

theorem failsIndependent : ¬ Independent m := by
  intro h
  exact distinctEntry (h cycle (conjugateM.symm ▸ lowerNext) swap01 swap12
    bruhatM (conjugateM.symm ▸ bruhatNext))

end MO506363

open MO506363 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506363.main) := by
  intro h
  exact failsIndependent (h 3 m matrixEntries lowerM regularM)
