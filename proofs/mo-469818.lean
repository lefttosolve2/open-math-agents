import OMAStatements.S_mo_469818
import Mathlib.Tactic

-- Problem: U₁† P U₁ + U₂† P U₂ = 0 (MathOverflow 469818)
-- Credit: @yhay81
-- det(U† P U) = det P for unitary U, and det(-M) = -det M for odd n; for n = 2,
-- Jᴴ X J = -X for traceless X, where J = [[0, 1], [-1, 0]].

open OMA.S_mo_469818 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  refine ⟨fun n hn P hP U₁ hU₁ U₂ hU₂ h => ?_, fun U₁ hU₁ U₂ hU₂ => ?_⟩
  · have hdet : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, (U.conjTranspose * P * U).det = P.det := by
      intro U hU
      have h1 : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
      have h2 : U.conjTranspose.det * U.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul]
      linear_combination P.det * h2
    have e : U₁.conjTranspose * P * U₁ = -(U₂.conjTranspose * P * U₂) := eq_neg_of_add_eq_zero_left h
    have := congrArg Matrix.det e
    rw [Matrix.det_neg, hdet U₁ hU₁, hdet U₂ hU₂, Fintype.card_fin, hn.neg_one_pow] at this
    apply hP
    linear_combination this / 2
  · intro hall
    have hX := hall !![0, 1; 1, 0] (by simp)
    have hZ := hall !![1, 0; 0, -1] (by simp)
    have hXZ := hall !![0, -1; 1, 0] (by simp)
    have h1 : U₁ * U₁.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.1 hU₁
    have h2 : U₂ * U₂.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.1 hU₂
    have h2' : U₂.conjTranspose * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.1 hU₂
    have eXZ : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, 1; 1, 0] * !![1, 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    set A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    set B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    have eA : U₁.conjTranspose * A * U₁ = -(U₂.conjTranspose * A * U₂) :=
      eq_neg_of_add_eq_zero_left hX
    have eB : U₁.conjTranspose * B * U₁ = -(U₂.conjTranspose * B * U₂) :=
      eq_neg_of_add_eq_zero_left hZ
    have k1 : U₁.conjTranspose * (A * B) * U₁ =
        (U₁.conjTranspose * A * U₁) * (U₁.conjTranspose * B * U₁) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₁ U₁.conjTranspose, h1, Matrix.one_mul]
    have k2 : U₂.conjTranspose * (A * B) * U₂ =
        (U₂.conjTranspose * A * U₂) * (U₂.conjTranspose * B * U₂) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₂ U₂.conjTranspose, h2, Matrix.one_mul]
    rw [eXZ, k1, eA, eB, neg_mul_neg, ← k2] at hXZ
    have h0 : U₂.conjTranspose * (A * B) * U₂ = 0 := by
      have : (2 : ℂ) • (U₂.conjTranspose * (A * B) * U₂) = 0 := by rw [two_smul]; exact hXZ
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have h00 : A * B = 0 := by
      have := congrArg (fun M => U₂ * M * U₂.conjTranspose) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← this]
      simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
      rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    have := congrFun (congrFun h00 0) 1
    simp [A, B] at this
