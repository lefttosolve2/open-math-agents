import OMAStatements.S_arxiv_1912_05710
import Mathlib

open Matrix

namespace P11j0A1912

theorem norm_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
    OMA.S_arxiv_1912_05710.normalized A z = (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + A := by
  unfold OMA.S_arxiv_1912_05710.normalized OMA.S_arxiv_1912_05710.interior
  rw [sub_smul]; abel

theorem expand {n : ℕ} (A B D : Matrix (Fin n) (Fin n) ℚ) (c : ℚ)
    (hB : D * Bᵀ = B * D) :
    (c • (1 : Matrix (Fin n) (Fin n) ℚ) + A) * D * (c • (1 : Matrix (Fin n) (Fin n) ℚ) + B)ᵀ =
      (c * c) • D + c • (A * D) + c • (B * D) + A * B * D := by
  rw [transpose_add, transpose_smul, transpose_one]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [Matrix.mul_assoc A D Bᵀ, hB, ← Matrix.mul_assoc]
  abel

end P11j0A1912

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  set D := Matrix.diagonal d
  have eA : D * Aᵀ = A * D := by
    have := hA.eq; rw [transpose_mul, diagonal_transpose] at this; exact this
  have eB : D * Bᵀ = B * D := by
    have := hB.eq; rw [transpose_mul, diagonal_transpose] at this; exact this
  have hDinv : D * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
  have key : ∀ z, OMA.S_arxiv_1912_05710.normalized A z * D * (OMA.S_arxiv_1912_05710.normalized B z)ᵀ =
      ((z + z⁻¹ - 2) * (z + z⁻¹ - 2)) • D + (z + z⁻¹ - 2) • (A * D) + (z + z⁻¹ - 2) • (B * D) + A * B * D := by
    intro z; rw [P11j0A1912.norm_eq, P11j0A1912.norm_eq]; exact P11j0A1912.expand A B D _ eB
  have key2 : ∀ z, OMA.S_arxiv_1912_05710.normalized B z * D * (OMA.S_arxiv_1912_05710.normalized A z)ᵀ =
      ((z + z⁻¹ - 2) * (z + z⁻¹ - 2)) • D + (z + z⁻¹ - 2) • (A * D) + (z + z⁻¹ - 2) • (B * D) + B * A * D := by
    intro z; rw [P11j0A1912.norm_eq, P11j0A1912.norm_eq, P11j0A1912.expand B A D _ eA]; abel
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨?_, hi⟩
    have h1 := h 1 one_ne_zero
    rw [key, key2] at h1
    have h2 : A * B * D = B * A * D := add_left_cancel h1
    have h3 := congrArg (· * Matrix.diagonal (fun i => (d i)⁻¹)) h2
    simp only [Matrix.mul_assoc, hDinv, mul_one] at h3
    simpa [Matrix.mul_assoc] using h3
  · rintro ⟨hc, hi⟩
    exact ⟨fun z _ => by rw [key, key2, hc], hi⟩
