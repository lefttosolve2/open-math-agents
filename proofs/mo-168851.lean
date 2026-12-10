import OMAStatements.S_mo_168851

open OMA.S_mo_168851
open Polynomial

namespace OMA.P_mo_168851

theorem coeff_p {R : Type*} [CommRing R] (X t : R) (j k : ℕ) :
    (C X * Polynomial.X ^ j - Polynomial.X ^ (j + 1) + Polynomial.X * (Polynomial.X + C (-t)) ^ j).coeff k =
      (if k = j then X else 0) - (if k = j + 1 then 1 else 0) +
        (if k = 0 then 0 else (-t) ^ (j - (k - 1)) * (j.choose (k - 1) : R)) := by
  rcases k with _ | m
  · simp [coeff_X_pow]
  · rw [coeff_add, coeff_X_mul, coeff_X_add_C_pow]
    simp [coeff_X_pow]

end OMA.P_mo_168851

theorem OMA.solution : type_of% @OMA.S_mo_168851.main := by
  intro R _ n X t x
  classical
  set p : Fin (n+1) → R[X] := fun j => C X * Polynomial.X ^ (j:ℕ) - Polynomial.X ^ ((j:ℕ)+1)
    + Polynomial.X * (Polynomial.X + C (-t)) ^ (j:ℕ) with hp
  have hdeg : ∀ j, (p j).natDegree ≤ j := by
    intro j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [hp]
    rw [OMA.P_mo_168851.coeff_p]
    rcases N with _ | m
    · omega
    · have h1 : m + 1 ≠ (j:ℕ) := by omega
      rcases Nat.lt_or_ge (j:ℕ) m with h | h
      · have h2 : m + 1 ≠ (j:ℕ) + 1 := by omega
        have h4 : m ≠ (j:ℕ) := by omega
        simp [h1, h4, Nat.choose_eq_zero_of_lt h]
      · have h3 : m = j := by omega
        subst h3
        simp
  have hdiag : ∀ j : Fin (n+1), (p j).coeff j = X - (j.val : R) * t := by
    intro j
    simp only [hp]
    rw [OMA.P_mo_168851.coeff_p]
    rcases j with ⟨_ | m, hm⟩
    · simp
    · simp
      ring
  have hV : ∀ y : Fin (n+1) → R, V y = (Matrix.vandermonde y).det :=
    fun y => (Matrix.det_vandermonde y).symm
  have key : (Matrix.of fun i j => (p j).eval (x i)).det = ∑ b : Fin (n+1) → Bool,
      (∏ i, if b i then x i else X - x i) * V (fun i => if b i then x i - t else x i) := by
    have hrow : (Matrix.of fun i j => (p j).eval (x i)) = fun i => ∑ c : Bool,
        (if c then x i else X - x i) • (fun j : Fin (n+1) => (if c then x i - t else x i) ^ (j:ℕ)) := by
      funext i j
      simp [p, Finset.sum_apply]
      ring
    have h1 := (Matrix.detRowAlternating (n := Fin (n+1)) (R := R)).toMultilinearMap.map_sum
      (fun i (c : Bool) => (if c then x i else X - x i) •
        (fun j : Fin (n+1) => (if c then x i - t else x i) ^ (j:ℕ)))
    have h2 := fun r : Fin (n+1) → Bool =>
      (Matrix.detRowAlternating (n := Fin (n+1)) (R := R)).toMultilinearMap.map_smul_univ
      (fun i => if r i then x i else X - x i)
      (fun i (j : Fin (n+1)) => (if r i then x i - t else x i) ^ (j:ℕ))
    rw [Matrix.det, hrow]
    simp only [AlternatingMap.coe_multilinearMap] at h1 h2
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h2, smul_eq_mul, hV]
    rfl
  rw [← key, Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p hdeg,
    Matrix.det_mul, Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_blockTriangular p hdeg),
    hV, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => (hdiag j).symm

