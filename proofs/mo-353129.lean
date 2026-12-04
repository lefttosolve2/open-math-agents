import OMAStatements.S_mo_353129
import Mathlib

open Matrix

theorem OMA.Y_eq {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (fun i j => (U * Matrix.diagonal d * V.transpose) i j ^ 2 : Matrix (Fin n) (Fin n) ℝ) =
      OMA.S_mo_353129.leftFactor U d * OMA.S_mo_353129.rightFactor V := by
  have hX : ∀ i j, (U * Matrix.diagonal d * V.transpose) i j = ∑ k, U i k * d k * V j k := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  ext i j
  rw [hX]
  simp only [Matrix.mul_apply, OMA.S_mo_353129.leftFactor, OMA.S_mo_353129.rightFactor,
    Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_353129.main := by
  intro n X U V d hX
  subst hX
  intro Y A B
  have hY : Y = A * B := OMA.Y_eq U V d
  have h1 : ∀ x, Y *ᵥ x = A *ᵥ (B *ᵥ x) := by
    intro x; rw [hY, Matrix.mulVec_mulVec]
  refine ⟨fun l x => by rw [h1], ?_⟩
  intro l hl x
  rw [h1]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨B *ᵥ x, ?_, ?_, ?_⟩
    · intro hz
      apply hx
      have : l • x = 0 := by rw [← h, hz, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp this).resolve_left hl
    · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
    · rw [h, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rintro ⟨z, hz, hBA, rfl⟩
    have hAz : A *ᵥ z ≠ 0 := by
      intro h0
      apply hz
      have : l • z = 0 := by rw [← hBA, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp this).resolve_left hl
    refine ⟨?_, ?_⟩
    · intro h0
      apply hAz
      have := congrArg (fun v => l • v) h0
      simpa [smul_smul, mul_inv_cancel₀ hl] using this
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec z B A, hBA,
        Matrix.mulVec_smul, smul_smul, smul_smul, inv_mul_cancel₀ hl, mul_inv_cancel₀ hl,
        one_smul]
