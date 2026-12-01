import OMAStatements.S_mo_344894
import Mathlib


open OMA.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M instR instM instM' n P hdet hsurj T
  classical
  have hU : ∀ i : Fin n, ∃ S : M, T i = Matrix.det P • S := fun i => hsurj (Matrix.det P) hdet (T i)
  choose U hU' using hU
  refine ⟨fun i => ∑ j, (Matrix.adjugate P) i j • U j, ?_⟩
  ext i
  simp only [matVecMul]
  have hmul : P * Matrix.adjugate P = Matrix.det P • (1 : Matrix (Fin n) (Fin n) R) := Matrix.mul_adjugate P
  calc
    T i = Matrix.det P • U i := hU' i
    _ = (∑ k, (P * Matrix.adjugate P) i k • U k) := by
        rw [hmul]
        simp only [Matrix.smul_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [hk.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    _ = ∑ k, (∑ j, P i j * Matrix.adjugate P j k) • U k := by
        simp [Matrix.mul_apply]
    _ = ∑ j, P i j • (∑ k, Matrix.adjugate P j k • U k) := by
        simp only [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum]
