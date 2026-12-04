import OMAStatements.S_mo_77549
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B hA _ hMP
  obtain ⟨h1, h2, h3, h4⟩ := hMP
  have hT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
  have h3' : Bᵀ * A = A * B := by
    have := h3; rw [Matrix.transpose_mul, hT] at this; exact this
  have h4' : A * Bᵀ = B * A := by
    have := h4; rw [Matrix.transpose_mul, hT] at this; exact this
  have h1' : A * Bᵀ * A = A := by
    have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT] at this
    rw [Matrix.mul_assoc]; exact this
  have ha : B * A * A = A := by rw [← h4', h1']
  have hb : A * A * B = A := by rw [Matrix.mul_assoc, ← h3', ← Matrix.mul_assoc, h1']
  have hkey : ∀ v : Fin n → ℝ, A *ᵥ v = 0 → B *ᵥ v = 0 := by
    intro v hv
    have : B = B * Bᵀ * A := by
      calc B = B * A * B := h2.symm
        _ = B * (A * B) := Matrix.mul_assoc _ _ _
        _ = B * (Bᵀ * A) := by rw [h3']
        _ = B * Bᵀ * A := (Matrix.mul_assoc _ _ _).symm
    rw [this, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hlem : ∀ z w : Fin n → ℝ, (A * A * A) *ᵥ z = A *ᵥ w → B *ᵥ w = A *ᵥ z := by
    intro z w hz
    have hv : A *ᵥ (w - (A * A) *ᵥ z) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hz, sub_self]
    have := hkey _ hv
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha, sub_eq_zero] at this
    exact this
  have hex : A * A * A * (Bᵀ * Bᵀ) = A := by
    calc A * A * A * (Bᵀ * Bᵀ) = A * A * (A * Bᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = A * A * (B * A) * Bᵀ := by rw [h4']
      _ = (A * A * B) * (A * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = A * (B * A) := by rw [hb, h4']
      _ = A := by rw [← Matrix.mul_assoc, h1]
  intro e
  simp only [hT]
  constructor
  · intro hs
    refine ⟨(Bᵀ * Bᵀ) *ᵥ e, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hex]
    · have hz : (A * A * A) *ᵥ ((Bᵀ * Bᵀ) *ᵥ e) = A *ᵥ e := by
        rw [Matrix.mulVec_mulVec, hex]
      rw [← hlem _ _ hz]; exact hs
  · rintro ⟨z, hz, hs⟩
    rw [hlem _ _ hz]; exact hs
