import OMAStatements.S_mo_499072
import Mathlib

/-! Part one: conjugate matrices have the same characteristic polynomial (`charpoly_mul_comm`).
Part two: `A ^ 2 = p`, so `F₀ ^ 2 = p` and `F₁ * V₁ = V₁ * F₁ = p`; the fourth powers of `F₁` and `V₁`
are `p` times an integral matrix; both characteristic polynomials are `(X ^ 2 - p) ^ 2` (block
triangular). If `U * F₀ = F₁ * U` with `U` invertible, then `F₁ ^ 2 = U * F₀ ^ 2 * U⁻¹ = p`, but the
off-diagonal block of `F₁ ^ 2` is `2 * A`, whose lower-left entry is `2 ≠ 0` in `ℤ_[p]`. -/

open Matrix

namespace OMA.P_mo_499072

open OMA.S_mo_499072

lemma A_sq (p : ℕ) [Fact p.Prime] : (!![0, (p : ℤ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[p]) *
    !![0, (p : ℤ_[p]); 1, 0] = (p : ℤ_[p]) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma conj_charpoly {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (F F' : Matrix n n R) (U : (Matrix n n R)ˣ) (h : (U : Matrix n n R) * F = F' * U) :
    F.charpoly = F'.charpoly := by
  have h1 : F = ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * ((U : Matrix n n R) * F) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [h1, Matrix.charpoly_mul_comm, h, mul_assoc, Units.mul_inv, mul_one]

end OMA.P_mo_499072

open OMA.S_mo_499072 OMA.P_mo_499072 in
theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p _
  refine ⟨fun n F F' U h => conj_charpoly F F' U h, ?_⟩
  intro A F₀ F₁ V₁
  have hA : A * A = (p : ℤ_[p]) • 1 := A_sq p
  have h00 : F₀ * F₀ = (p : ℤ_[p]) • 1 := by
    simp only [F₀, fromBlocks_multiply, hA, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← fromBlocks_one, fromBlocks_smul]; simp
  have h1v : F₁ * V₁ = (p : ℤ_[p]) • 1 := by
    simp only [F₁, V₁, fromBlocks_multiply, hA, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg]
    rw [← fromBlocks_one, fromBlocks_smul]; simp
  have hv1 : V₁ * F₁ = (p : ℤ_[p]) • 1 := by
    simp only [F₁, V₁, fromBlocks_multiply, hA, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul]
    rw [← fromBlocks_one, fromBlocks_smul]; simp
  have h11 : F₁ * F₁ = fromBlocks ((p : ℤ_[p]) • 1) (A + A) 0 ((p : ℤ_[p]) • 1) := by
    simp only [F₁, fromBlocks_multiply, hA, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_one, Matrix.one_mul]
  have hvv : V₁ * V₁ = fromBlocks ((p : ℤ_[p]) • 1) (-A + -A) 0 ((p : ℤ_[p]) • 1) := by
    simp only [V₁, fromBlocks_multiply, hA, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_zero]
  have h4 : F₁ ^ 4 = (p : ℤ_[p]) • fromBlocks ((p : ℤ_[p]) • 1) (A + A + (A + A)) 0
      ((p : ℤ_[p]) • 1) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, h11, fromBlocks_multiply, fromBlocks_smul]
    simp [smul_add]
  have hv4 : V₁ ^ 4 = (p : ℤ_[p]) • fromBlocks ((p : ℤ_[p]) • 1) (-A + -A + (-A + -A)) 0
      ((p : ℤ_[p]) • 1) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, hvv, fromBlocks_multiply, fromBlocks_smul]
    simp [smul_add]
  refine ⟨⟨h00, h00, 2, fun i j => ?_⟩, ⟨h1v, hv1, 4, fun i j => ?_⟩, ?_, ?_⟩
  · rw [pow_two, h00]; simp [Matrix.smul_apply]
  · rw [h4, hv4]
    exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩
  · simp [F₀, F₁]
  · rintro ⟨U, hU⟩
    have hsq : F₁ * F₁ = (p : ℤ_[p]) • 1 := by
      have h2 : F₁ * F₁ * (U : Matrix Index Index ℤ_[p]) =
          (p : ℤ_[p]) • (U : Matrix Index Index ℤ_[p]) := by
        rw [mul_assoc, ← hU, ← mul_assoc, ← hU, mul_assoc, h00, Matrix.mul_smul, Matrix.mul_one]
      calc F₁ * F₁ = F₁ * F₁ * (U : Matrix Index Index ℤ_[p]) *
            ((U⁻¹ : (Matrix Index Index ℤ_[p])ˣ) : Matrix Index Index ℤ_[p]) := by
            rw [mul_assoc (F₁ * F₁), Units.mul_inv, Matrix.mul_one]
        _ = _ := by rw [h2, Matrix.smul_mul, Units.mul_inv]
    have h3 := congrFun (congrFun hsq (Sum.inl 1)) (Sum.inr 0)
    rw [h11] at h3
    simp [A] at h3
