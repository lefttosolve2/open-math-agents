import OMAStatements.S_mo_280601
import Mathlib

/-!
# Proof for MathOverflow 280601

Source: https://mathoverflow.net/questions/280601

We verify directly that for any `s > 0` with `s ^ 2 = 3`, the four vectors
`(±1/s, ±1/s, ±1/s)` with an even number of minus signs are unit vectors in `ℝ³` whose
pairwise Euclidean inner products equal `-1 / 3`.
-/

namespace OMA.P_mo_280601

open OMA.S_mo_280601

theorem mo_280601_proof : type_of% @OMA.S_mo_280601.main := by
  intro s hs hs2
  have hs_ne : s ≠ 0 := ne_of_gt hs
  constructor
  · intro i
    rcases i with ⟨_ | _, _ | _⟩ <;>
    · simp only [p, ↓reduceIte, Bool.false_eq_true, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
      field_simp [hs_ne]
      linarith
  · intro i j hij
    rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      first
      | exact absurd rfl hij
      | (simp only [p, ↓reduceIte, Bool.false_eq_true, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
         field_simp [hs_ne]
         linarith)

end OMA.P_mo_280601

open OMA.P_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := mo_280601_proof
