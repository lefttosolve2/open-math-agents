import OMAStatements.S_mo_386935
import Mathlib.Analysis.Matrix.Order

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  let A := P - a • (1 : Matrix n n ℝ)
  let B := Q - b • (1 : Matrix n n ℝ)
  let I : Matrix n n ℝ := 1
  have hA : A.PosSemidef := hP
  have hB : B.PosSemidef := hQ
  have hI : I.PosSemidef := Matrix.PosSemidef.one
  have hIa : (a • I).PosSemidef := hI.smul ha
  have hIb : (b • I).PosSemidef := hI.smul hb
  have hpid : P = A + a • I := by simp [A, I]
  have hqid : Q = B + b • I := by simp [B, I]
  have hi : Matrix.hadamard (a • I) (b • I) = (a * b) • I := by
    ext i j
    by_cases h : i = j <;> simp [I, Matrix.hadamard_apply, Matrix.one_apply, h]
  rw [hpid, hqid, Matrix.add_hadamard, Matrix.hadamard_add, Matrix.hadamard_add, hi,
    ← add_assoc, add_sub_cancel_right]
  exact ((hA.hadamard hB).add (hA.hadamard hIb)).add (hIa.hadamard hB)
