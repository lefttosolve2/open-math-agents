import OMAStatements.S_mo_370883
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

-- L = span {diag(1, 0, -1), [[0,1,0],[1,0,1],[0,1,0]]}. The matrix s A + t B has
-- characteristic polynomial X³ - (s² + 2t²) X = (X + r) X (X - r), r = √(s² + 2t²) > 0.

namespace OMA.P370883

open Polynomial Matrix

def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

theorem charpoly_comb (s t : ℝ) :
    (s • A + t • B).charpoly = X ^ 3 - C (s ^ 2 + 2 * t ^ 2) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, A, B, Matrix.diagonal_apply]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem li : LinearIndependent ℝ ![A, B] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  simp [A, B] at h1 h2
  exact ⟨h1, h2⟩

end OMA.P370883

open Polynomial Matrix OMA.P370883 in
theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨Submodule.span ℝ (Set.range ![A, B]), ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card li]
    simp
  · intro M hM
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hM
    refine ⟨?_, ?_⟩
    · unfold Matrix.IsSymm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Fin.sum_univ_two]
    · simp [Matrix.trace_fin_three, A, B, Fin.sum_univ_two]
  · intro M hM hne
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hM
    rw [Fin.sum_univ_two] at hne ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hne ⊢
    have hpos : 0 < c 0 ^ 2 + 2 * c 1 ^ 2 := by
      by_contra hn
      apply hne
      have h0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      rw [h0, h1, zero_smul, zero_smul, add_zero]
    set r := Real.sqrt (c 0 ^ 2 + 2 * c 1 ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = c 0 ^ 2 + 2 * c 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨-r, 0, r, by linarith, hr0, ?_⟩
    rw [charpoly_comb, ← hr2, C_0, sub_zero, map_neg, sub_neg_eq_add, map_pow]
    ring
