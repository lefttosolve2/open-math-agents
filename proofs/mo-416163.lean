import OMAStatements.S_mo_416163
import Mathlib

/-!
# SL₂³-invariance and nonconstancy of Cayley's 2×2×2 hyperdeterminant

Proves `OMA.S_mo_416163.main`:
1. For each mode `act1`, `act2`, `act3` and any `2 × 2` matrix `g` over `ℂ`,
   `hyper (act_m g a) = (Matrix.det g) ^ 2 * hyper a` holds as a polynomial identity,
   so `Matrix.det g = 1` implies `hyper (act_m g a) = hyper a`.
2. Evaluating at the zero tensor (`hyper = 0`) and `e₀₀₀ + e₁₁₁` (`hyper = 1`) proves
   that `hyper` is nonconstant.
-/

open OMA.S_mo_416163

namespace OMA.P_mo_416163

private lemma hyper_act1 (g : Mat) (a : Tensor) :
    hyper (act1 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
  simp only [hyper, act1, Fin.sum_univ_two]
  ring

private lemma hyper_act2 (g : Mat) (a : Tensor) :
    hyper (act2 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
  simp only [hyper, act2, Fin.sum_univ_two]
  ring

private lemma hyper_act3 (g : Mat) (a : Tensor) :
    hyper (act3 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
  simp only [hyper, act3, Fin.sum_univ_two]
  ring

end OMA.P_mo_416163

open OMA.S_mo_416163 OMA.P_mo_416163 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    rw [Matrix.det_fin_two] at hg
    refine ⟨?_, ?_, ?_⟩
    · rw [hyper_act1, hg, one_pow, one_mul]
    · rw [hyper_act2, hg, one_pow, one_mul]
    · rw [hyper_act3, hg, one_pow, one_mul]
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp only [hyper]
    norm_num
