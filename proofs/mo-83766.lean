import OMAStatements.S_mo_83766
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83766.main) := by
  rintro ⟨_, _, h⟩
  let A : Matrix (Fin 2) (Fin 2) (ULift (TrivSqZeroExt (ZMod 2) (ZMod 2))) :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then ULift.up (TrivSqZeroExt.inr 1) else 0
  have eq := congrArg (fun M => (Matrix.trace (ULift.ringEquiv.mapMatrix M)).snd)
    (h 2 2 (by decide) le_rfl _ A)
  have sq (M : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt (ZMod 2) (ZMod 2))) :
      (Matrix.trace (M ^ 2)).snd = 0 := by
    have s (x : TrivSqZeroExt (ZMod 2) (ZMod 2)) : (x * x).snd = 0 := by
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]; exact CharTwo.add_self_eq_zero _
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      TrivSqZeroExt.snd_add, s, zero_add, add_zero]
    rw [mul_comm (M 1 0) (M 0 1)]; exact CharTwo.add_self_eq_zero _
  simp only [A, map_sum, map_pow, Matrix.trace_sum, TrivSqZeroExt.snd_sum, sq,
    Finset.sum_const_zero] at eq
  simp [Matrix.trace, ULift.ringEquiv] at eq
