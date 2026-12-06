import OMAStatements.S_mo_77549
import Mathlib

/-!
A positive semidefinite real matrix `A` is symmetric, and the Penrose equations then give
`B A A = A = A A B` and `A B = B A`. Hence `A A A B B = A` and `A B B = B`, so `z = B B e` solves
the system with `A z = B e`. Conversely any solution of `A A A z = A e` satisfies
`A z = B B A A A z = B B A e = B e`. So both sides compare the same sum with `n`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B hA _ hMP
  obtain ⟨hABA, hBAB, hAB, hBA⟩ := hMP
  have hAt : Aᵀ = A :=
    (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq
  have T2 : Bᵀ * A = A * B := by
    rw [← hAB, Matrix.transpose_mul, hAt]
  have T3 : A * Bᵀ = B * A := by
    rw [← hBA, Matrix.transpose_mul, hAt]
  have T1 : A * Bᵀ * A = A := by
    have h := congrArg Matrix.transpose hABA
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAt, ← Matrix.mul_assoc] at h
    exact h
  have I1 : B * A * A = A := by
    rw [← T3, T1]
  have I2 : A * A * B = A := by
    rw [Matrix.mul_assoc, ← T2, ← Matrix.mul_assoc, T1]
  have I3 : A * B = B * A :=
    calc A * B = B * A * A * B := by rw [I1]
      _ = B * (A * (Bᵀ * A)) := by
        rw [T2]
        simp only [Matrix.mul_assoc]
      _ = B * A := by rw [← Matrix.mul_assoc A, T1]
  have J1 : A * A * A * (B * B) = A :=
    calc A * A * A * (B * B) = A * (A * A * B) * B := by simp only [Matrix.mul_assoc]
      _ = A := by rw [I2, I2]
  have J2 : A * (B * B) = B := by
    rw [← Matrix.mul_assoc, I3, hBAB]
  have J3 : B * B * (A * A * A) = A :=
    calc B * B * (A * A * A) = B * (B * A * A) * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [I1, I1]
  have J4 : B * B * A = B := by
    rw [Matrix.mul_assoc, ← I3, ← Matrix.mul_assoc, hBAB]
  intro e
  rw [hAt]
  constructor
  · intro h
    refine ⟨(B * B) *ᵥ e, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, J1]
    · rw [Matrix.mulVec_mulVec, J2]
      exact h
  · rintro ⟨z, hz, hsum⟩
    have key : A *ᵥ z = B *ᵥ e := by
      have h1 : (B * B) *ᵥ ((A * A * A) *ᵥ z) = (B * B) *ᵥ (A *ᵥ e) := by rw [hz]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, J3, J4] at h1
      exact h1
    rw [← key]
    exact hsum
