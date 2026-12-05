import OMAStatements.S_mo_229904
import Mathlib

/-!
# Rank-two A₂ Chevalley relation identity and counterexample (MathOverflow 229904)

We prove both conjuncts of `OMA.S_mo_229904.main` directly by expanding `3 × 3` matrix
products in `ℂ`: the printed middle factor `x₁(a + b)` fails at `(a, b, c) = (1, 2, 5)`
in entry `(0, 1)` (`6 ≠ 3`), while the corrected middle factor `x₁(a + c)` holds for all
`a, b, c : ℂ` with `a + c ≠ 0`.
-/

open OMA.S_mo_229904

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have heq := h 1 2 5 (by norm_num)
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) heq
    simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  · intro a b c hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp [hac]) <;>
      try ring
