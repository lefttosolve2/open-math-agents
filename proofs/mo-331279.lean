import OMAStatements.S_mo_331279
import Mathlib

/-!
# Proof of mo-331279

Verifies the lattice-path determinant formula for `1 ≤ k ≤ 4` and `0 ≤ a ≤ 3`
by reducing `Matrix.det` for dimensions `1..4` to explicit computable
polynomial expressions `det1..det4` and evaluating all finite cases via
`decide +kernel`.
-/

namespace OMA.P_mo_331279

open OMA.S_mo_331279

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

private abbrev FormulaFast (k a : ℕ) (detFn : Matrix (Fin k) (Fin k) ℤ → ℤ) : Prop :=
  ∀ lam : Fin k → Fin (a + 1), (∀ i j, i ≤ j → lam i ≤ lam j) →
    (((Finset.univ.filter (fun mu : Fin k → Fin (a + 1) =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i)).card : ℕ) : ℤ) =
      detFn (Matrix.of fun i j : Fin k => ((bin ((lam i : ℕ) + 1) i j : ℕ) : ℤ))

private lemma check_k1 : ∀ a ∈ Finset.range 4, FormulaFast 1 a det1 := by decide +kernel
private lemma check_k2 : ∀ a ∈ Finset.range 4, FormulaFast 2 a det2 := by decide +kernel
private lemma check_k3 : ∀ a ∈ Finset.range 4, FormulaFast 3 a det3 := by decide +kernel
private lemma check_k4 : ∀ a ∈ Finset.range 4, FormulaFast 4 a det4 := by decide +kernel

theorem main_proof : ∀ k ∈ Finset.Icc 1 4, ∀ a ∈ Finset.range 4, Formula k a := by
  intro k hk a ha
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk4 : k ≤ 4 := (Finset.mem_Icc.mp hk).2
  interval_cases k
  · intro lam hlam
    rw [det1_eq]
    exact check_k1 a ha lam hlam
  · intro lam hlam
    rw [det2_eq]
    exact check_k2 a ha lam hlam
  · intro lam hlam
    rw [det3_eq]
    exact check_k3 a ha lam hlam
  · intro lam hlam
    rw [det4_eq]
    exact check_k4 a ha lam hlam

end OMA.P_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := OMA.P_mo_331279.main_proof
