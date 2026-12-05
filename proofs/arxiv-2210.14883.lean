import OMAStatements.S_arxiv_2210_14883
import Mathlib

/-!
`e12` and `e23` are (reindexed) Kronecker products with the identity, hence multiplicative and
unital, so they send units to units. Lemma 4.1 is then a direct expansion of the products, where
`e12 u * e12 u⁻¹ = 1` etc. cancel terms. Corollary 4.2 follows from the two identities of
Lemma 4.1 (moves A and B) and their compositions, since the factors are invertible.
Lemma 4.3 is immediate from `e12 1 = 1`, `e23 1 = 1` and the inverse relations.
-/

open OMA.S_arxiv_2210_14883 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  have k12 : ∀ a : Mat2 K n, e12 a = (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) a (1 : Matrix (Fin n) (Fin n) K)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := fun a => by ext i j; rfl
  have k23 : ∀ a : Mat2 K n, e23 a = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin n) (Fin n) K) a :=
    fun a => by ext i j; rfl
  have m12 : ∀ a b : Mat2 K n, e12 (a * b) = e12 a * e12 b := by
    intro a b
    rw [k12, k12, k12, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
  have m23 : ∀ a b : Mat2 K n, e23 (a * b) = e23 a * e23 b := by
    intro a b
    rw [k23, k23, k23, ← Matrix.mul_kronecker_mul, one_mul]
  have o12 : e12 (1 : Mat2 K n) = 1 := by
    rw [k12, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have o23 : e23 (1 : Mat2 K n) = 1 := by
    rw [k23, Matrix.one_kronecker_one]
  have i12 : ∀ a : (Mat2 K n)ˣ, e12 (a : Mat2 K n) * e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 :=
    fun a => by rw [← m12, Units.mul_inv, o12]
  have j12 : ∀ a : (Mat2 K n)ˣ, e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (a : Mat2 K n) = 1 :=
    fun a => by rw [← m12, Units.inv_mul, o12]
  have i23 : ∀ a : (Mat2 K n)ˣ, e23 (a : Mat2 K n) * e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 :=
    fun a => by rw [← m23, Units.mul_inv, o23]
  have j23 : ∀ a : (Mat2 K n)ˣ, e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (a : Mat2 K n) = 1 :=
    fun a => by rw [← m23, Units.inv_mul, o23]
  have i12X : ∀ (a : (Mat2 K n)ˣ) (X : Mat3 K n),
      e12 (a : Mat2 K n) * (e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X :=
    fun a X => by rw [← mul_assoc, i12, one_mul]
  have j12X : ∀ (a : (Mat2 K n)ˣ) (X : Mat3 K n),
      e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e12 (a : Mat2 K n) * X) = X :=
    fun a X => by rw [← mul_assoc, j12, one_mul]
  have i23X : ∀ (a : (Mat2 K n)ˣ) (X : Mat3 K n),
      e23 (a : Mat2 K n) * (e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X :=
    fun a X => by rw [← mul_assoc, i23, one_mul]
  have j23X : ∀ (a : (Mat2 K n)ˣ) (X : Mat3 K n),
      e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e23 (a : Mat2 K n) * X) = X :=
    fun a X => by rw [← mul_assoc, j23, one_mul]
  have hL1 : ∀ u v w : (Mat2 K n)ˣ,
      ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
    intro u v w
    simp only [ybc, sub_mul, mul_sub, mul_assoc, i23, mul_one, i12X]
    abel
  have hL2 : ∀ u v w : (Mat2 K n)ˣ,
      ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
    intro u v w
    simp only [ybc, sub_mul, mul_sub, mul_assoc, i12, mul_one, i23X]
    abel
  have hA : ∀ u v w : (Mat2 K n)ˣ,
      (ybc (u : Mat2 K n) w v = 0 ↔ ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0) := by
    intro u v w
    have h := hL1 u v w
    constructor
    · intro h0
      rw [h0, zero_mul, zero_add] at h
      rw [← j12X u (ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w), h, mul_zero]
    · intro h0
      rw [h0, mul_zero, add_zero] at h
      rw [← mul_one (ybc (u : Mat2 K n) w v), ← j23 u, ← mul_assoc, h, zero_mul]
  have hB : ∀ u v w : (Mat2 K n)ˣ,
      (ybc (u : Mat2 K n) w v = 0 ↔ ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0) := by
    intro u v w
    have h := hL2 u v w
    constructor
    · intro h0
      rw [h0, zero_mul, zero_add] at h
      rw [← j23X v (ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)), h, mul_zero]
    · intro h0
      rw [h0, mul_zero, add_zero] at h
      rw [← mul_one (ybc (u : Mat2 K n) w v), ← j12 v, ← mul_assoc, h, zero_mul]
  refine ⟨⟨hL1 u v w, hL2 u v w⟩, hB u v w, hA u v w,
    (hA u v w).trans ((hB u⁻¹ w v).trans (hA v w⁻¹ u⁻¹)),
    (hA u v w).trans (hB u⁻¹ w v), (hB u v w).trans (hA w v⁻¹ u), ?_, ?_, ?_, ?_⟩
  · simp only [ybc, o12, o23, one_mul, mul_one, sub_self]
  · simp only [ybc, o12, o23, one_mul, mul_one, sub_self]
  · simp only [ybc, o12, o23, mul_one, i12, j23, sub_self]
  · simp only [ybc, o12, o23, mul_one, j12, i23, sub_self]
