import OMAStatements.S_mo_299949

namespace OMA.P_mo_299949

open OMA.S_mo_299949 Matrix

theorem solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  have hdiag : ∀ (M : Matrix (Fin n) (Fin r) ℂ) (i : Fin n),
      (M * diagonal (fun j => (lam j : ℂ)) * Mᴴ) i i =
        ((∑ j : Fin r, lam j * Complex.normSq (M i j) : ℝ) : ℂ) := by
    intro M i
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul,
      ← Complex.mul_conj (M i j), Complex.star_def]
    ring
  constructor
  · rintro ⟨W, hWW, hWproj, hWd⟩
    let U : Matrix (Fin r) (Fin r) ℂ := Bᴴ * W
    have hBU : B * U = W := by
      calc B * U = (B * Bᴴ) * W := by simp [U, Matrix.mul_assoc]
        _ = (W * Wᴴ) * W := by rw [← hWproj]
        _ = W * (Wᴴ * W) := Matrix.mul_assoc W Wᴴ W
        _ = W := by rw [hWW, Matrix.mul_one]
    refine ⟨U, ?_, ?_, ?_⟩
    · calc Uᴴ * U = Wᴴ * B * (Bᴴ * W) := by simp [U, Matrix.conjTranspose_mul]
        _ = Wᴴ * (B * Bᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * Wᴴ) * W := by rw [← hWproj]
        _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWW, Matrix.mul_one]
    · calc U * Uᴴ = (Bᴴ * W) * (Wᴴ * B) := by simp [U, Matrix.conjTranspose_mul]
        _ = Bᴴ * (W * Wᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (B * Bᴴ) * B := by rw [hWproj]
        _ = (Bᴴ * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one]
    · intro i
      rw [hBU]
      have hi := hWd i
      rw [hdiag W i] at hi
      exact (Complex.ofReal_inj.mp hi).symm
  · rintro ⟨U, hU1, hU2, hUd⟩
    let W : Matrix (Fin n) (Fin r) ℂ := B * U
    refine ⟨W, ?_, ?_, ?_⟩
    · calc Wᴴ * W = Uᴴ * Bᴴ * (B * U) := by simp [W, Matrix.conjTranspose_mul]
        _ = Uᴴ * (Bᴴ * B) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hB, Matrix.mul_one]
        _ = 1 := hU1
    · calc W * Wᴴ = (B * U) * (Uᴴ * Bᴴ) := by simp [W, Matrix.conjTranspose_mul]
        _ = B * (U * Uᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hU2, Matrix.mul_one]
    · intro i
      rw [hdiag W i, ← hUd i]

end OMA.P_mo_299949

theorem OMA.solution : type_of% @OMA.S_mo_299949.main :=
  OMA.P_mo_299949.solution
