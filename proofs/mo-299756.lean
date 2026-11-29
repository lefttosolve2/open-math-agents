import OMAStatements.S_mo_299756
import Mathlib

/-!
# Square root of a 2x2 diagonal matrix over a commutative ring

For any commutative ring `R` and `m : R`, we show that `m` is a square in `R` if and only if
the diagonal matrix `diagMap m = !![m, 0; 0, 1]` is a square in `Matrix (Fin 2) (Fin 2) R`.

- Forward direction: if `x * x = m`, then `X = !![x, 0; 0, 1]` satisfies `X * X = diagMap m`.
- Reverse direction: if `X * X = diagMap m`, then taking determinants gives
  `X.det * X.det = (X * X).det = (diagMap m).det = m`.
-/

open OMA.S_mo_299756

theorem OMA.solution : type_of% @OMA.S_mo_299756.main := by
  intro R _ m
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨!![x, 0; 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMap, Matrix.mul_apply, hx]
  · rintro ⟨X, hX⟩
    refine ⟨X.det, ?_⟩
    rw [← Matrix.det_mul, hX, diagMap, Matrix.det_fin_two]
    simp
