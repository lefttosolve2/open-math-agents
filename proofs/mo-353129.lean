import OMAStatements.S_mo_353129
import Mathlib

/-!
The entrywise square factors as Y = A * B: expanding X i j = ∑ a, U i a * d a * V j a, its square is
a double sum over pairs, which is exactly the product of the two factors. The first claim is then a
rewrite, and the second is the standard correspondence between eigenvectors of A * B and B * A for a
nonzero eigenvalue (z = B x in one direction, x = l⁻¹ A z in the other).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_353129.main := by
  intro n X U V d hX Y A B
  have hXe : ∀ i j, X i j = ∑ a, U i a * d a * V j a := by
    intro i j
    rw [hX, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hYAB : Y = A * B := by
    ext i j
    show X i j ^ 2 = (A * B) i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, hXe, sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show _ = (U i a * d a) * (U i b * d b) * (V j a * V j b)
    ring
  have hY : ∀ x, Y *ᵥ x = A *ᵥ (B *ᵥ x) := fun x => by
    rw [hYAB, ← Matrix.mulVec_mulVec]
  refine ⟨fun l x => by rw [hY], fun l hl x => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, hYx⟩
    rw [hY] at hYx
    refine ⟨B *ᵥ x, ?_, ?_, ?_⟩
    · intro hz
      apply hx
      have h1 : l • x = 0 := by rw [← hYx, hz, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp h1).resolve_left hl
    · rw [← Matrix.mulVec_mulVec, hYx, Matrix.mulVec_smul]
    · rw [hYx, inv_smul_smul₀ hl]
  · rintro ⟨z, hz, hBA, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      apply hz
      have h1 : A *ᵥ z = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hl)
      have h2 : l • z = 0 := by rw [← hBA, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp h2).resolve_left hl
    · have h3 : B *ᵥ (A *ᵥ z) = l • z := by rw [Matrix.mulVec_mulVec, hBA]
      rw [hY, Matrix.mulVec_smul, Matrix.mulVec_smul, h3, Matrix.mulVec_smul,
        inv_smul_smul₀ hl, smul_inv_smul₀ hl]
