import OMAStatements.S_mo_386935
import Mathlib

-- `P ∘ Q - ab I = (P - aI) ∘ Q + a (I ∘ (Q - bI))`; both terms are PSD by the Schur product
-- theorem (`Matrix.PosSemidef.hadamard`).

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have hb1 : (b • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hb
  have hQ' : Q.PosSemidef := by
    have := hQ.add hb1
    rwa [sub_add_cancel] at this
  have h1 := hP.hadamard hQ'
  have h2 := (Matrix.PosSemidef.one.hadamard hQ).smul ha
  have e : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ) =
      Matrix.hadamard (P - a • 1) Q + a • Matrix.hadamard 1 (Q - b • 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [e]
  exact h1.add h2
