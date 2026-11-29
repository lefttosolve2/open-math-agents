import OMAStatements.S_mo_351204
import Mathlib

/-!
# `-I` is not a commutator in `SL(2, ℤ)` or `SL(2, ℝ)`

If `A B A⁻¹ B⁻¹ = -I` then `A B = -B A`. Taking traces of `(A B + B A) adj(B)` and of
`adj(A) (A B + B A)` gives `tr A = 0` and `tr B = 0`. Write `A = [[a, b], [c, -a]]` and
`B = [[p, q], [r, -p]]`; then `a^2 + b c = -1`, `p^2 + q r = -1` and `2 a p + b r + c q = 0`,
and these give `(b p - a q)^2 + q^2 + b^2 = 0`. So `b = 0`, which contradicts `a^2 + b c = -1`.
-/

namespace OMA.B351204

theorem core {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c d p q r s : R) (h1 : a * d - b * c = 1) (h2 : p * s - q * r = 1)
    (e11 : a * p + b * r = -(p * a + q * c)) (e12 : a * q + b * s = -(p * b + q * d))
    (e21 : c * p + d * r = -(r * a + s * c)) (e22 : c * q + d * s = -(r * b + s * d)) :
    False := by
  have ht : 2 * (a + d) = 0 := by
    linear_combination s * e11 - r * e12 - q * e21 + p * e22 - 2 * (a + d) * h2
  have hu : 2 * (p + s) = 0 := by
    linear_combination d * e11 - c * e12 - b * e21 + a * e22 - 2 * (p + s) * h1
  have hd : d = -a := by linarith
  have hs : s = -p := by linarith
  subst hd
  subst hs
  have key : (b * p - a * q) ^ 2 + q ^ 2 + b ^ 2 = 0 := by
    linear_combination (-b * q) * e11 - b ^ 2 * h2 - q ^ 2 * h1
  have hb : b = 0 := by
    nlinarith [sq_nonneg (b * p - a * q), sq_nonneg q, sq_nonneg b]
  rw [hb] at h1
  nlinarith [sq_nonneg a]

theorem no_comm {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ∃ A B : Matrix.SpecialLinearGroup (Fin 2) R,
      ((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = -1 := by
  rintro ⟨A, B, h⟩
  have hg : A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
  have hAB : (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) =
      -((B : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R)) := by
    have h3 : ((A * B : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        ((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          ((B * A : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← hg]
    rw [h] at h3
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h3
    rw [h3, neg_one_mul]
  have h1 : (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  have h2 : (B : Matrix (Fin 2) (Fin 2) R) 0 0 * (B : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) R) 0 1 * (B : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact B.2
  have e11 := congrFun (congrFun hAB 0) 0
  have e12 := congrFun (congrFun hAB 0) 1
  have e21 := congrFun (congrFun hAB 1) 0
  have e22 := congrFun (congrFun hAB 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at e11 e12 e21 e22
  exact core _ _ _ _ _ _ _ _ h1 h2 e11 e12 e21 e22

end OMA.B351204

open OMA.B351204 in
theorem OMA.solution : type_of% @OMA.S_mo_351204.main :=
  ⟨no_comm, no_comm⟩
