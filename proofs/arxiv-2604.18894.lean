import OMAStatements.S_arxiv_2604_18894
import Mathlib

open OMA.S_arxiv_2604_18894

namespace OMA.P_arxiv_2604_18894

open Matrix

lemma A_inv (x : ℝ) : (A x)⁻¹ = !![1, -x; 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

lemma conj1 (x : ℝ) : (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
  rw [A_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, As1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma conj2 (x : ℝ) : (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
  rw [A_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, As2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma f_eq (x : ℝ) : f x = 4 + 2 * x + 2 * x ^ 2 := by
  simp [f, A, G, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  ring

lemma feas (x : ℝ) : Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
  unfold Feasible
  rw [conj1, conj2, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have a := h1 0 1
    have b := h2 1 1
    simp at a b
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> first | linarith | exact abs_le.2 ⟨by linarith, by linarith⟩

lemma Gdiag (x : ℝ) : ((A x)ᵀ * G * A x).IsDiag ↔ x = -1 / 2 := by
  constructor
  · intro h
    have := h (i := 0) (j := 1) (by decide)
    simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  · rintro rfl i j hij
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢ <;>
      norm_num

end OMA.P_arxiv_2604_18894

open OMA.P_arxiv_2604_18894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  refine ⟨fun x => ⟨conj1 x, conj2 x⟩, feas, f_eq, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, Gdiag⟩
  · rw [feas]; norm_num
  · intro x hx
    rw [feas, Set.mem_Icc] at hx
    rw [f_eq, f_eq]
    refine ⟨by nlinarith, fun h => by nlinarith⟩
  · rw [feas]; norm_num
  · intro x hx
    rw [feas, Set.mem_Icc] at hx
    rw [f_eq, f_eq]
    refine ⟨by nlinarith, fun h => by nlinarith⟩
  · rw [conj1]; norm_num
  · rw [conj2]; norm_num
