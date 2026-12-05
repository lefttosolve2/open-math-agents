import OMAStatements.S_mo_386935
import Mathlib
open OMA.S_mo_386935
namespace OMAAux_S_mo_386935

theorem main_aux :
    ∀ (n : Type) [Fintype n] [DecidableEq n] (P Q : Matrix n n ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (P - a • (1 : Matrix n n ℝ)).PosSemidef → (Q - b • (1 : Matrix n n ℝ)).PosSemidef →
        (Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)).PosSemidef  := by
  intro n _ _ P Q a b ha hb hP hQ
  have h1 : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)
      = Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (Q - b • (1 : Matrix n n ℝ))
        + (b • Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) 1
          + a • Matrix.hadamard 1 (Q - b • (1 : Matrix n n ℝ))) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.hadamard_apply]
      ring
    · simp [Matrix.hadamard_apply, Matrix.one_apply_ne h]
  rw [h1]
  exact (hP.hadamard hQ).add (((hP.hadamard Matrix.PosSemidef.one).smul hb).add
    ((Matrix.PosSemidef.one.hadamard hQ).smul ha))
end OMAAux_S_mo_386935

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by exact @OMAAux_S_mo_386935.main_aux
