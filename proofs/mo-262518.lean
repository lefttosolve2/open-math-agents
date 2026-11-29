import OMAStatements.S_mo_262518
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith

/-!
# Proof of mo-262518

We disprove the claim using the counterexample `A = I`, `B = I + E₁₁`, `C = I + E₁₂`.
For every `x : Fin 2 → ℝ`, the second row of `M A B C x` is `[x 1, x 1, x 1]`, which is a
scalar multiple of the third row `[1, 1, 1]`, so `(M A B C x).det = 0`.
On the other hand, `A, B, C` are linearly independent over `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262518.main := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  have hdet : ∃ ε > (0 : ℝ), ∀ x : Fin 2 → ℝ, ‖x‖ < ε → (OMA.S_mo_262518.M A B C x).det = 0 := by
    refine ⟨1, one_pos, fun x _ => ?_⟩
    simp [OMA.S_mo_262518.M, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      A, B, C]
  have hli : LinearIndependent ℝ ![A, B, C] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congr_fun (congr_fun hc 0) 0
    have h01 := congr_fun (congr_fun hc 0) 1
    have h11 := congr_fun (congr_fun hc 1) 1
    simp [Fin.sum_univ_three, A, B, C] at h00 h01 h11
    intro i
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
  exact h A B C hdet hli
