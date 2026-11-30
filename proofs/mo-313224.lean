import OMAStatements.S_mo_313224
import Mathlib

open OMA.S_mo_313224 Matrix

private def A0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
private def J0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 1; 0, 0, 0, -1]
private def P0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 1, 0; 1, 0, -1, -1; 0, 2, 0, 2; 0, 2, 0, -2]
private noncomputable def Q0 : Matrix (Fin 4) (Fin 4) ℂ := !![1/2, 1/2, 0, -1/4; 0, 0, 1/4, 1/4; 1/2, -1/2, -1/4, 0; 0, 0, 1/4, -1/4]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313224.main) := by
  classical
  intro h
  have hQP : Q0 * P0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q0, P0, mul_apply, Fin.sum_univ_four]
  have hPQ : P0 * Q0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q0, P0, mul_apply, Fin.sum_univ_four]
  have hsim : IsSimilar A0 J0 := ⟨⟨Q0, P0, hQP, hPQ⟩, by
    show A0 = P0 * J0 * Q0; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A0, J0, P0, Q0, mul_apply, Fin.sum_univ_four]⟩
  have hJ : IsJordanForm J0 := by refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [J0]
  have hnA : nnz A0 = 5 := by
    rw [nnz, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun p : Fin 4 × Fin 4 => A0 p.1 p.2 ≠ 0) = {(0, 1), (0, 2), (1, 0), (2, 3), (3, 2)} by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [A0]]; rfl
  have hnJ : nnz J0 = 6 := by
    rw [nnz, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun p : Fin 4 × Fin 4 => J0 p.1 p.2 ≠ 0) = {(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)} by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [J0]]; rfl
  have hm := h 4 A0 J0 hJ hsim A0 ⟨1, by simp⟩
  omega
