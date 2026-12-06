import OMAStatements.S_mo_22420
import Mathlib

/-!
# Proof of mo-22420

Verifies `det (a (i + j + p)) = det H_n^(p)(0, 0)` for `1 ≤ n ≤ 4` and
`0 ≤ p ≤ 3` by replacing `Matrix.det` with explicit computable polynomial
functions `det1..det4` and evaluating all finite cases via `decide +kernel`.
-/

namespace OMA.P_mo_22420

open OMA.S_mo_22420

private def det1 (M : Matrix (Fin 1) (Fin 1) ℤ) : ℤ := M 0 0

private def det2 (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

private def det3 (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private def det4 (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 0 * det3 (M.submatrix Fin.succ (Fin.succAbove 0)) -
  M 0 1 * det3 (M.submatrix Fin.succ (Fin.succAbove 1)) +
  M 0 2 * det3 (M.submatrix Fin.succ (Fin.succAbove 2)) -
  M 0 3 * det3 (M.submatrix Fin.succ (Fin.succAbove 3))

private lemma det1_eq (M : Matrix (Fin 1) (Fin 1) ℤ) : M.det = det1 M :=
  Matrix.det_fin_one M

private lemma det2_eq (M : Matrix (Fin 2) (Fin 2) ℤ) : M.det = det2 M :=
  Matrix.det_fin_two M

private lemma det3_eq (M : Matrix (Fin 3) (Fin 3) ℤ) : M.det = det3 M := by
  rw [Matrix.det_fin_three]
  dsimp only [det3]
  ring

private lemma det4_eq (M : Matrix (Fin 4) (Fin 4) ℤ) : M.det = det4 M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue]
  have h0 := det3_eq (M.submatrix Fin.succ (Fin.succAbove 0))
  have h1 := det3_eq (M.submatrix Fin.succ (Fin.succAbove 1))
  have h2 := det3_eq (M.submatrix Fin.succ (Fin.succAbove 2))
  have h3 := det3_eq (M.submatrix Fin.succ (Fin.succAbove 3))
  simp only [det4, h0, h1, h2, h3]
  norm_num
  ring

private lemma check_n1 : ∀ p ∈ Finset.range 4,
    det1 (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + p)) = det1 (H 1 0 p 0) := by
  decide +kernel

private lemma check_n2 : ∀ p ∈ Finset.range 4,
    det2 (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + p)) = det2 (H 2 0 p 0) := by
  decide +kernel

private lemma check_n3 : ∀ p ∈ Finset.range 4,
    det3 (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + p)) = det3 (H 3 0 p 0) := by
  decide +kernel

private lemma check_n4 : ∀ p ∈ Finset.range 4,
    det4 (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + p)) = det4 (H 4 0 p 0) := by
  decide +kernel

theorem main_proof : ∀ n ∈ Finset.Icc 1 4, ∀ p ∈ Finset.range 4,
    (Matrix.of fun (i j : Fin n) => a ((i : ℕ) + j + p)).det = (H n 0 p 0).det := by
  intro n hn p hp
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h4 : n ≤ 4 := (Finset.mem_Icc.mp hn).2
  interval_cases n
  · rw [det1_eq, det1_eq]; exact check_n1 p hp
  · rw [det2_eq, det2_eq]; exact check_n2 p hp
  · rw [det3_eq, det3_eq]; exact check_n3 p hp
  · rw [det4_eq, det4_eq]; exact check_n4 p hp

end OMA.P_mo_22420

theorem OMA.solution : type_of% @OMA.S_mo_22420.main := OMA.P_mo_22420.main_proof
