import OMAStatements.S_mo_348073
import Mathlib

-- Credit: @Oceanswave

/-!
Proof of `mo-348073`: assume an injective `f : (Fin 2 → ℝ) → B` sends every invertible `2 × 2`
matrix action on nonzero vectors to translation by a fixed offset `c : B`. Applying this to
`A = diag(1, 2)` (with `det A = 2 ≠ 0`), evaluating at `x₁ = (1, 0)` fixes `x₁` and forces
`c = 0`, and then evaluating at `x₂ = (0, 1)` yields `f (0, 2) = f (0, 1)`, contradicting
injectivity of `f`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _
  rintro ⟨f, hinj, hf⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  obtain ⟨c, hc⟩ := hf A hA
  let x₁ : Fin 2 → ℝ := ![1, 0]
  have hx₁ : x₁ ≠ 0 := fun h0 => by
    have := congrFun h0 0
    simp [x₁] at this
  have hAx₁ : A *ᵥ x₁ = x₁ := by
    ext i
    fin_cases i <;> simp [A, x₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : f x₁ = f x₁ + c := by
    simpa [hAx₁] using hc x₁ hx₁
  have hc0 : c = 0 := by
    have h' : f x₁ + c = f x₁ + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h'
  let x₂ : Fin 2 → ℝ := ![0, 1]
  have hx₂ : x₂ ≠ 0 := fun h0 => by
    have := congrFun h0 1
    simp [x₂] at this
  have h2 : f (A *ᵥ x₂) = f x₂ := by
    simpa [hc0] using hc x₂ hx₂
  have hAx₂ : A *ᵥ x₂ = x₂ := hinj h2
  have hcoord := congrFun hAx₂ 1
  simp [A, x₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord
