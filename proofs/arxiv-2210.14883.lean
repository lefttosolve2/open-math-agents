import OMAStatements.S_arxiv_2210_14883

open OMA.S_arxiv_2210_14883
open scoped Kronecker

namespace OMA.X_arxiv_2210_14883

private noncomputable def tensor12 {K : Type*} [Field K] {n : ℕ} : Mat2 K n →* Mat3 K n where
  toFun := e12
  map_one' := by
    let a := (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm
    change (((1 : Mat2 K n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)).submatrix a a) = 1
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  map_mul' u v := by
    let a := (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm
    let I : Matrix (Fin n) (Fin n) K := 1
    change (((u * v) ⊗ₖ I).submatrix a a) =
      (u ⊗ₖ I).submatrix a a * (v ⊗ₖ I).submatrix a a
    rw [Matrix.submatrix_mul_equiv _ _ a a a]
    congr 1
    simpa [I] using Matrix.mul_kronecker_mul u v I I

private noncomputable def tensor23 {K : Type*} [Field K] {n : ℕ} : Mat2 K n →* Mat3 K n where
  toFun := e23
  map_one' := Matrix.one_kronecker_one
  map_mul' u v := by
    let I : Matrix (Fin n) (Fin n) K := 1
    change I ⊗ₖ (u * v) = (I ⊗ₖ u) * (I ⊗ₖ v)
    simpa [I] using Matrix.mul_kronecker_mul I I u v

end OMA.X_arxiv_2210_14883

open OMA.X_arxiv_2210_14883

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n
  let A := tensor12 (K := K) (n := n)
  let B := tensor23 (K := K) (n := n)
  have hA (u : (Mat2 K n)ˣ) : e12 (u : Mat2 K n) * e12 (↑u⁻¹ : Mat2 K n) = 1 := by
    change A ↑u * A ↑u⁻¹ = 1
    rw [← map_mul, u.mul_inv, map_one]
  have hB (u : (Mat2 K n)ˣ) : e23 (u : Mat2 K n) * e23 (↑u⁻¹ : Mat2 K n) = 1 := by
    change B ↑u * B ↑u⁻¹ = 1
    rw [← map_mul, u.mul_inv, map_one]
  have hAc (u : (Mat2 K n)ˣ) (x : Mat3 K n) :
      e12 (u : Mat2 K n) * (e12 (↑u⁻¹ : Mat2 K n) * x) = x := by
    rw [← mul_assoc, hA, one_mul]
  have hBc (u : (Mat2 K n)ˣ) (x : Mat3 K n) :
      e23 (u : Mat2 K n) * (e23 (↑u⁻¹ : Mat2 K n) * x) = x := by
    rw [← mul_assoc, hB, one_mul]
  have hAunit (u : (Mat2 K n)ˣ) : IsUnit (e12 (u : Mat2 K n)) := (u.map A).isUnit
  have hBunit (u : (Mat2 K n)ˣ) : IsUnit (e23 (u : Mat2 K n)) := (u.map B).isUnit
  have hAone : e12 (1 : Mat2 K n) = 1 := map_one A
  have hBone : e23 (1 : Mat2 K n) = 1 := map_one B
  have htwist (u v w : (Mat2 K n)ˣ) :
      ybc (u : Mat2 K n) w v * e23 (↑u⁻¹ : Mat2 K n) +
        e12 (u : Mat2 K n) * ybc (↑u⁻¹ : Mat2 K n) v w = 0 := by
    simp only [ybc, mul_sub, sub_mul, mul_assoc, hAc, hB, mul_one]
    abel
  have hrotate (u v w : (Mat2 K n)ˣ) :
      ybc (u : Mat2 K n) w v * e12 (↑v⁻¹ : Mat2 K n) +
        e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u (↑v⁻¹ : Mat2 K n) = 0 := by
    simp only [ybc, mul_sub, sub_mul, mul_assoc, hBc, hA, mul_one]
    abel
  have hT (u v w : (Mat2 K n)ˣ) :
      ybc (u : Mat2 K n) w v = 0 ↔ ybc (↑u⁻¹ : Mat2 K n) v w = 0 := by
    constructor <;> intro h
    · apply (hAunit u).mul_left_cancel
      simpa only [h, zero_mul, zero_add, mul_zero] using htwist u v w
    · apply (hBunit u⁻¹).mul_right_cancel
      simpa only [h, mul_zero, add_zero, zero_mul] using htwist u v w
  have hS (u v w : (Mat2 K n)ˣ) :
      ybc (u : Mat2 K n) w v = 0 ↔ ybc (w : Mat2 K n) u (↑v⁻¹ : Mat2 K n) = 0 := by
    constructor <;> intro h
    · apply (hBunit v).mul_left_cancel
      simpa only [h, zero_mul, zero_add, mul_zero] using hrotate u v w
    · apply (hAunit v⁻¹).mul_right_cancel
      simpa only [h, mul_zero, add_zero, zero_mul] using hrotate u v w
  intro u v w
  refine ⟨⟨htwist u v w, hrotate u v w⟩, hS u v w, hT u v w,
    (hS u v w).trans ((hT w v⁻¹ u).trans (hS w⁻¹ u v⁻¹)),
    (hT u v w).trans (hS u⁻¹ w v), (hS u v w).trans (hT w v⁻¹ u), ?_⟩
  have hA' (u : (Mat2 K n)ˣ) : e12 (↑u⁻¹ : Mat2 K n) * e12 (u : Mat2 K n) = 1 := by
    simpa only [inv_inv] using hA u⁻¹
  have hB' (u : (Mat2 K n)ˣ) : e23 (↑u⁻¹ : Mat2 K n) * e23 (u : Mat2 K n) = 1 := by
    simpa only [inv_inv] using hB u⁻¹
  simp only [ybc, hAone, hBone, one_mul, mul_one, hA, hB, hA', hB', sub_self, and_self]

