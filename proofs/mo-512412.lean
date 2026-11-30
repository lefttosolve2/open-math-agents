import OMAStatements.S_mo_512412

namespace OMA.StabilizerWitness

open OMA.S_mo_512412

/-- Four alternating forms, stored by their nine nonzero upper-triangular coefficients. -/
private def upper : ℕ → ℕ → ℕ → ℤ
  | 0, 4, 5 => -1
  | 1, 1, 2 => -1
  | 1, 3, 4 => -1
  | 2, 0, 3 => -1
  | 2, 2, 4 => 1
  | 3, 0, 5 => -1
  | 3, 1, 4 => 1
  | 3, 1, 5 => -1
  | 3, 2, 5 => -1
  | _, _, _ => 0

private def coefficient (i : Fin 4) (j k : Fin 6) : ℤ :=
  upper i j k - upper i k j

private def forms (i : Fin 4) : Mat 6 := fun j k =>
  if coefficient i j k = -1 then -1 else if coefficient i j k = 1 then 1 else 0

/-- One entry of the infinitesimal stabilizer equation after expanding the sums. -/
private theorem entry {A : Mat 6} {B : Mat 4}
    (h : ∀ i, A.transpose * forms i + forms i * A = mix B forms i)
    (i : Fin 4) (j k : Fin 6) :
    (A 0 j * forms i 0 k + A 1 j * forms i 1 k + A 2 j * forms i 2 k + A 3 j * forms i 3 k + A 4 j * forms i 4 k + A 5 j * forms i 5 k) +
    (forms i j 0 * A 0 k + forms i j 1 * A 1 k + forms i j 2 * A 2 k + forms i j 3 * A 3 k + forms i j 4 * A 4 k + forms i j 5 * A 5 k) =
    B i 0 * forms 0 j k + B i 1 * forms 1 j k + B i 2 * forms 2 j k + B i 3 * forms 3 j k  := by
  have eq := congrFun (congrFun (h i) j) k
  simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, mix,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six,
    Fin.sum_univ_four] using eq

/-- Exact row combinations of the sixty alternating-matrix equations force both
endomorphisms to be scalar. Only 51 independent equations are needed. -/
private theorem infinitesimal {A : Mat 6} {B : Mat 4}
    (h : ∀ i, A.transpose * forms i + forms i * A = mix B forms i) :
    ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4)  := by
  have e2 : B 0 2 = 0 := by
    have e := entry h 0 0 3
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * (-1) + B 0 3 * 0 at e
    linear_combination e
  have e4 : (-A 4 0) + B 0 3 = 0 := by
    have e := entry h 0 0 5
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * (-1) + A 5 0 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * (-1) at e
    linear_combination e
  have e5 : B 0 1 = 0 := by
    have e := entry h 0 1 2
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 + 0 * A 4 2 + 0 * A 5 2) = B 0 0 * 0 + B 0 1 * (-1) + B 0 2 * 0 + B 0 3 * 0 at e
    linear_combination e
  have e7 : A 5 1 + (-B 0 3) = 0 := by
    have e := entry h 0 1 4
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 1) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * 1 at e
    linear_combination e
  have e8 : (-A 4 1) + B 0 3 = 0 := by
    have e := entry h 0 1 5
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * (-1) + A 5 1 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * (-1) at e
    linear_combination e
  have e10 : A 5 2 + (-B 0 2) = 0 := by
    have e := entry h 0 2 4
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 1) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 1 + B 0 3 * 0 at e
    linear_combination e
  have e11 : (-A 4 2) + B 0 3 = 0 := by
    have e := entry h 0 2 5
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * (-1) + A 5 2 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * (-1) at e
    linear_combination e
  have e12 : A 5 3 + B 0 1 = 0 := by
    have e := entry h 0 3 4
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 0 + A 3 3 * 0 + A 4 3 * 0 + A 5 3 * 1) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 0 0 * 0 + B 0 1 * (-1) + B 0 2 * 0 + B 0 3 * 0 at e
    linear_combination e
  have e13 : (-A 4 3) = 0 := by
    have e := entry h 0 3 5
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 0 + A 3 3 * 0 + A 4 3 * (-1) + A 5 3 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 0 0 * 0 + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * 0 at e
    linear_combination e
  have e14 : (-A 4 4) + (-A 5 5) + B 0 0 = 0 := by
    have e := entry h 0 4 5
    change (A 0 4 * 0 + A 1 4 * 0 + A 2 4 * 0 + A 3 4 * 0 + A 4 4 * (-1) + A 5 4 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + (-1) * A 5 5) = B 0 0 * (-1) + B 0 1 * 0 + B 0 2 * 0 + B 0 3 * 0 at e
    linear_combination e
  have e15 : A 2 0 = 0 := by
    have e := entry h 1 0 1
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 1 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + 0 * A 3 1 + 0 * A 4 1 + 0 * A 5 1) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e16 : (-A 1 0) = 0 := by
    have e := entry h 1 0 2
    change (A 0 0 * 0 + A 1 0 * (-1) + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 + 0 * A 4 2 + 0 * A 5 2) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e17 : A 4 0 + B 1 2 = 0 := by
    have e := entry h 1 0 3
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 1 + A 5 0 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * (-1) + B 1 3 * 0 at e
    linear_combination e
  have e18 : (-A 3 0) = 0 := by
    have e := entry h 1 0 4
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * (-1) + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e19 : B 1 3 = 0 := by
    have e := entry h 1 0 5
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * (-1) at e
    linear_combination e
  have e20 : (-A 1 1) + (-A 2 2) + B 1 1 = 0 := by
    have e := entry h 1 1 2
    change (A 0 1 * 0 + A 1 1 * (-1) + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 2 + 0 * A 1 2 + (-1) * A 2 2 + 0 * A 3 2 + 0 * A 4 2 + 0 * A 5 2) = B 1 0 * 0 + B 1 1 * (-1) + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e21 : (-A 2 3) + A 4 1 = 0 := by
    have e := entry h 1 1 3
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 1 + A 5 1 * 0) + (0 * A 0 3 + 0 * A 1 3 + (-1) * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e22 : (-A 2 4) + (-A 3 1) + (-B 1 3) = 0 := by
    have e := entry h 1 1 4
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * (-1) + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 4 + 0 * A 1 4 + (-1) * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 1 at e
    linear_combination e
  have e23 : (-A 2 5) + B 1 3 = 0 := by
    have e := entry h 1 1 5
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 5 + 0 * A 1 5 + (-1) * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * (-1) at e
    linear_combination e
  have e24 : A 1 3 + A 4 2 = 0 := by
    have e := entry h 1 2 3
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 1 + A 5 2 * 0) + (0 * A 0 3 + 1 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e25 : A 1 4 + (-A 3 2) + (-B 1 2) = 0 := by
    have e := entry h 1 2 4
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * (-1) + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 4 + 1 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 1 + B 1 3 * 0 at e
    linear_combination e
  have e26 : A 1 5 + B 1 3 = 0 := by
    have e := entry h 1 2 5
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 5 + 1 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * (-1) at e
    linear_combination e
  have e27 : (-A 3 3) + (-A 4 4) + B 1 1 = 0 := by
    have e := entry h 1 3 4
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 0 + A 3 3 * (-1) + A 4 3 * 0 + A 5 3 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + (-1) * A 4 4 + 0 * A 5 4) = B 1 0 * 0 + B 1 1 * (-1) + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e28 : (-A 4 5) = 0 := by
    have e := entry h 1 3 5
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 0 + A 3 3 * 0 + A 4 3 * 0 + A 5 3 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + (-1) * A 4 5 + 0 * A 5 5) = B 1 0 * 0 + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e29 : A 3 5 + B 1 0 = 0 := by
    have e := entry h 1 4 5
    change (A 0 4 * 0 + A 1 4 * 0 + A 2 4 * 0 + A 3 4 * 0 + A 4 4 * 0 + A 5 4 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 1 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 1 0 * (-1) + B 1 1 * 0 + B 1 2 * 0 + B 1 3 * 0 at e
    linear_combination e
  have e30 : (-A 3 1) = 0 := by
    have e := entry h 2 0 1
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + (-1) * A 3 1 + 0 * A 4 1 + 0 * A 5 1) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e31 : (-A 3 2) + (-A 4 0) = 0 := by
    have e := entry h 2 0 2
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * (-1) + A 5 0 * 0) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + (-1) * A 3 2 + 0 * A 4 2 + 0 * A 5 2) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e32 : (-A 0 0) + (-A 3 3) + B 2 2 = 0 := by
    have e := entry h 2 0 3
    change (A 0 0 * (-1) + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + (-1) * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * (-1) + B 2 3 * 0 at e
    linear_combination e
  have e33 : A 2 0 + (-A 3 4) = 0 := by
    have e := entry h 2 0 4
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 1 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + (-1) * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e34 : (-A 3 5) + B 2 3 = 0 := by
    have e := entry h 2 0 5
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + (-1) * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * (-1) at e
    linear_combination e
  have e35 : (-A 4 1) + B 2 1 = 0 := by
    have e := entry h 2 1 2
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * (-1) + A 5 1 * 0) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 + 0 * A 4 2 + 0 * A 5 2) = B 2 0 * 0 + B 2 1 * (-1) + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e36 : (-A 0 1) = 0 := by
    have e := entry h 2 1 3
    change (A 0 1 * (-1) + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + 0 * A 5 3) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e37 : A 2 1 + (-B 2 3) = 0 := by
    have e := entry h 2 1 4
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 1 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 1 at e
    linear_combination e
  have e39 : (-A 0 2) + A 4 3 = 0 := by
    have e := entry h 2 2 3
    change (A 0 2 * (-1) + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 1 * A 4 3 + 0 * A 5 3) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e40 : A 2 2 + A 4 4 + (-B 2 2) = 0 := by
    have e := entry h 2 2 4
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 1 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 1 * A 4 4 + 0 * A 5 4) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 1 + B 2 3 * 0 at e
    linear_combination e
  have e41 : A 4 5 + B 2 3 = 0 := by
    have e := entry h 2 2 5
    change (A 0 2 * 0 + A 1 2 * 0 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 1 * A 4 5 + 0 * A 5 5) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * (-1) at e
    linear_combination e
  have e42 : A 0 4 + A 2 3 + B 2 1 = 0 := by
    have e := entry h 2 3 4
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 1 + A 3 3 * 0 + A 4 3 * 0 + A 5 3 * 0) + (1 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + 0 * A 5 4) = B 2 0 * 0 + B 2 1 * (-1) + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e43 : A 0 5 = 0 := by
    have e := entry h 2 3 5
    change (A 0 3 * 0 + A 1 3 * 0 + A 2 3 * 0 + A 3 3 * 0 + A 4 3 * 0 + A 5 3 * 0) + (1 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 2 0 * 0 + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e44 : (-A 2 5) + B 2 0 = 0 := by
    have e := entry h 2 4 5
    change (A 0 4 * 0 + A 1 4 * 0 + A 2 4 * 0 + A 3 4 * 0 + A 4 4 * 0 + A 5 4 * 0) + (0 * A 0 5 + 0 * A 1 5 + (-1) * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 2 0 * (-1) + B 2 1 * 0 + B 2 2 * 0 + B 2 3 * 0 at e
    linear_combination e
  have e45 : (-A 4 0) + A 5 0 + (-A 5 1) = 0 := by
    have e := entry h 3 0 1
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * (-1) + A 5 0 * 1) + (0 * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + 0 * A 3 1 + 0 * A 4 1 + (-1) * A 5 1) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have e46 : A 5 0 + (-A 5 2) = 0 := by
    have e := entry h 3 0 2
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 1) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 + 0 * A 4 2 + (-1) * A 5 2) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have e47 : (-A 5 3) + B 3 2 = 0 := by
    have e := entry h 3 0 3
    change (A 0 0 * 0 + A 1 0 * 0 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 + 0 * A 4 3 + (-1) * A 5 3) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * (-1) + B 3 3 * 0 at e
    linear_combination e
  have e48 : A 1 0 + (-A 5 4) = 0 := by
    have e := entry h 3 0 4
    change (A 0 0 * 0 + A 1 0 * 1 + A 2 0 * 0 + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + (-1) * A 5 4) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have e49 : (-A 0 0) + (-A 1 0) + (-A 2 0) + (-A 5 5) + B 3 3 = 0 := by
    have e := entry h 3 0 5
    change (A 0 0 * (-1) + A 1 0 * (-1) + A 2 0 * (-1) + A 3 0 * 0 + A 4 0 * 0 + A 5 0 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + (-1) * A 5 5) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * (-1) at e
    linear_combination e
  have e50 : A 4 2 + A 5 1 + (-A 5 2) + B 3 1 = 0 := by
    have e := entry h 3 1 2
    change (A 0 1 * 0 + A 1 1 * 0 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 1) + (0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 + 1 * A 4 2 + (-1) * A 5 2) = B 3 0 * 0 + B 3 1 * (-1) + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have e52 : A 1 1 + A 4 4 + (-A 5 4) + (-B 3 3) = 0 := by
    have e := entry h 3 1 4
    change (A 0 1 * 0 + A 1 1 * 1 + A 2 1 * 0 + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 1 * A 4 4 + (-1) * A 5 4) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 1 at e
    linear_combination e
  have e53 : (-A 0 1) + (-A 1 1) + (-A 2 1) + A 4 5 + (-A 5 5) + B 3 3 = 0 := by
    have e := entry h 3 1 5
    change (A 0 1 * (-1) + A 1 1 * (-1) + A 2 1 * (-1) + A 3 1 * 0 + A 4 1 * 0 + A 5 1 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 1 * A 4 5 + (-1) * A 5 5) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * (-1) at e
    linear_combination e
  have e55 : A 1 2 + (-A 5 4) + (-B 3 2) = 0 := by
    have e := entry h 3 2 4
    change (A 0 2 * 0 + A 1 2 * 1 + A 2 2 * 0 + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 4 + 0 * A 1 4 + 0 * A 2 4 + 0 * A 3 4 + 0 * A 4 4 + (-1) * A 5 4) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 1 + B 3 3 * 0 at e
    linear_combination e
  have e56 : (-A 0 2) + (-A 1 2) + (-A 2 2) + (-A 5 5) + B 3 3 = 0 := by
    have e := entry h 3 2 5
    change (A 0 2 * (-1) + A 1 2 * (-1) + A 2 2 * (-1) + A 3 2 * 0 + A 4 2 * 0 + A 5 2 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + (-1) * A 5 5) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * (-1) at e
    linear_combination e
  have e58 : (-A 0 3) + (-A 1 3) + (-A 2 3) = 0 := by
    have e := entry h 3 3 5
    change (A 0 3 * (-1) + A 1 3 * (-1) + A 2 3 * (-1) + A 3 3 * 0 + A 4 3 * 0 + A 5 3 * 0) + (0 * A 0 5 + 0 * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 3 0 * 0 + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have e59 : (-A 0 4) + (-A 1 4) + (-A 1 5) + (-A 2 4) + B 3 0 = 0 := by
    have e := entry h 3 4 5
    change (A 0 4 * (-1) + A 1 4 * (-1) + A 2 4 * (-1) + A 3 4 * 0 + A 4 4 * 0 + A 5 4 * 0) + (0 * A 0 5 + (-1) * A 1 5 + 0 * A 2 5 + 0 * A 3 5 + 0 * A 4 5 + 0 * A 5 5) = B 3 0 * (-1) + B 3 1 * 0 + B 3 2 * 0 + B 3 3 * 0 at e
    linear_combination e
  have r0 : A 0 0 = 1/2 * B 3 3 := by linear_combination -(3/4) * e15 + (1/4) * e16 - (1/4) * e20 + (1/4) * e27 + (3/2) * e28 - (1/4) * e32 - (3/4) * e36 + (3/4) * e37 - (1/4) * e40 + (3/4) * e41 - (1/2) * e48 - (3/4) * e49 + (1/2) * e52 + (3/4) * e53
  have r1 : A 0 1 = 0 := by linear_combination -e36
  have r2 : A 0 2 = 0 := by linear_combination -e13 - e39
  have r3 : A 0 3 = 0 := by linear_combination e8 - e11 + e21 - e24 - e58
  have r4 : A 0 4 = 0 := by linear_combination -e2 - e4 + e7 + (2) * e8 - e10 + e21 - e35 + e42 + e45 - e46
  have r5 : A 0 5 = 0 := by linear_combination e43
  have r6 : A 1 0 = 0 := by linear_combination -e16
  have r7 : A 1 1 = 1/2 * B 3 3 := by linear_combination (1/4) * e15 - (3/4) * e16 - (1/4) * e20 + (1/4) * e27 - (1/2) * e28 - (1/4) * e32 + (1/4) * e36 - (1/4) * e37 - (1/4) * e40 - (1/4) * e41 - (1/2) * e48 + (1/4) * e49 + (1/2) * e52 - (1/4) * e53
  have r8 : A 1 2 = 0 := by linear_combination -e5 + e12 - e16 + e47 - e48 + e55
  have r9 : A 1 3 = 0 := by linear_combination -(1/2) * e2 - (1/2) * e4 + (1/2) * e7 - (1/2) * e10 + e11 + e24 + (1/2) * e45 - (1/2) * e46
  have r10 : A 1 4 = 0 := by linear_combination -e2 + e4 + e7 - e10 + e17 + e25 - e31 + e45 - e46
  have r11 : A 1 5 = 0 := by linear_combination -e19 + e26
  have r12 : A 2 0 = 0 := by linear_combination e15
  have r13 : A 2 1 = 0 := by linear_combination e28 + e37 + e41
  have r14 : A 2 2 = 1/2 * B 3 3 := by linear_combination e5 - e12 + e13 + (1/4) * e15 + (1/4) * e16 - (1/4) * e20 + (1/4) * e27 + (3/2) * e28 - (1/4) * e32 - (3/4) * e36 + (3/4) * e37 + e39 - (1/4) * e40 + (3/4) * e41 - e47 + (1/2) * e48 + (1/4) * e49 + (1/2) * e52 + (3/4) * e53 - e55 - e56
  have r15 : A 2 3 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 - (1/2) * e7 - e8 + (1/2) * e10 - e21 - (1/2) * e45 + (1/2) * e46
  have r16 : A 2 4 = 0 := by linear_combination -e19 - e22 + e30
  have r17 : A 2 5 = 0 := by linear_combination e19 - e23
  have r18 : A 3 0 = 0 := by linear_combination -e18
  have r19 : A 3 1 = 0 := by linear_combination -e30
  have r20 : A 3 2 = 0 := by linear_combination -(1/2) * e2 + (1/2) * e4 + (1/2) * e7 - (1/2) * e10 - e31 + (1/2) * e45 - (1/2) * e46
  have r21 : A 3 3 = 1/2 * B 3 3 := by linear_combination e5 - e12 + e13 + (3/4) * e15 - (1/4) * e16 + (1/4) * e20 - (1/4) * e27 + (1/2) * e28 - (3/4) * e32 - (1/4) * e36 + (1/4) * e37 + e39 - (3/4) * e40 + (1/4) * e41 - e47 + (1/2) * e48 + (3/4) * e49 + (1/2) * e52 + (1/4) * e53 - e55 - e56
  have r22 : A 3 4 = 0 := by linear_combination e15 - e33
  have r23 : A 3 5 = 0 := by linear_combination e28 - e34 + e41
  have r24 : A 4 0 = 0 := by linear_combination (1/2) * e2 - (1/2) * e4 - (1/2) * e7 + (1/2) * e10 - (1/2) * e45 + (1/2) * e46
  have r25 : A 4 1 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 - (1/2) * e7 - e8 + (1/2) * e10 - (1/2) * e45 + (1/2) * e46
  have r26 : A 4 2 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 - (1/2) * e7 + (1/2) * e10 - e11 - (1/2) * e45 + (1/2) * e46
  have r27 : A 4 3 = 0 := by linear_combination -e13
  have r28 : A 4 4 = 1/2 * B 3 3 := by linear_combination -(1/4) * e15 - (1/4) * e16 + (1/4) * e20 - (1/4) * e27 + (1/2) * e28 + (1/4) * e32 - (1/4) * e36 + (1/4) * e37 + (1/4) * e40 + (1/4) * e41 - (1/2) * e48 - (1/4) * e49 + (1/2) * e52 + (1/4) * e53
  have r29 : A 4 5 = 0 := by linear_combination -e28
  have r30 : A 5 0 = 0 := by linear_combination e2 + e10 + e46
  have r31 : A 5 1 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 + (1/2) * e7 + (1/2) * e10 - (1/2) * e45 + (1/2) * e46
  have r32 : A 5 2 = 0 := by linear_combination e2 + e10
  have r33 : A 5 3 = 0 := by linear_combination -e5 + e12
  have r34 : A 5 4 = 0 := by linear_combination -e16 - e48
  have r35 : A 5 5 = 1/2 * B 3 3 := by linear_combination -(1/4) * e15 + (3/4) * e16 + (1/4) * e20 - (1/4) * e27 - (3/2) * e28 + (1/4) * e32 + (3/4) * e36 - (3/4) * e37 + (1/4) * e40 - (3/4) * e41 + (1/2) * e48 - (1/4) * e49 - (1/2) * e52 - (3/4) * e53
  have r36 : B 0 0 = B 3 3 := by linear_combination e14 - (1/2) * e15 + (1/2) * e16 + (1/2) * e20 - (1/2) * e27 - e28 + (1/2) * e32 + (1/2) * e36 - (1/2) * e37 + (1/2) * e40 - (1/2) * e41 - (1/2) * e49 - (1/2) * e53
  have r37 : B 0 1 = 0 := by linear_combination e5
  have r38 : B 0 2 = 0 := by linear_combination e2
  have r39 : B 0 3 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 - (1/2) * e7 + (1/2) * e10 - (1/2) * e45 + (1/2) * e46
  have r40 : B 1 0 = 0 := by linear_combination -e28 + e29 + e34 - e41
  have r41 : B 1 1 = B 3 3 := by linear_combination e5 - e12 + e13 + (1/2) * e15 - (1/2) * e16 + (1/2) * e20 + (1/2) * e27 + e28 - (1/2) * e32 - (1/2) * e36 + (1/2) * e37 + e39 - (1/2) * e40 + (1/2) * e41 - e47 + (1/2) * e49 + e52 + (1/2) * e53 - e55 - e56
  have r42 : B 1 2 = 0 := by linear_combination -(1/2) * e2 + (1/2) * e4 + (1/2) * e7 - (1/2) * e10 + e17 + (1/2) * e45 - (1/2) * e46
  have r43 : B 1 3 = 0 := by linear_combination e19
  have r44 : B 2 0 = 0 := by linear_combination e19 - e23 + e44
  have r45 : B 2 1 = 0 := by linear_combination (1/2) * e2 + (1/2) * e4 - (1/2) * e7 - e8 + (1/2) * e10 + e35 - (1/2) * e45 + (1/2) * e46
  have r46 : B 2 2 = B 3 3 := by linear_combination e5 - e12 + e13 + (2) * e28 - e36 + e37 + e39 - e40 + e41 - e47 + e52 + e53 - e55 - e56
  have r47 : B 2 3 = 0 := by linear_combination e28 + e41
  have r48 : B 3 0 = 0 := by linear_combination -(2) * e2 + (2) * e7 + (2) * e8 - (2) * e10 + e17 - (2) * e19 + e21 - e22 + e25 + e26 + e30 - e31 - e35 + e42 + (2) * e45 - (2) * e46 + e59
  have r49 : B 3 1 = 0 := by linear_combination -e4 + e11 + e45 - e46 + e50
  have r50 : B 3 2 = 0 := by linear_combination -e5 + e12 + e47
  refine ⟨(1 / 2 : ℂ) * B 3 3, B 3 3, ?_, ?_⟩
  · ext j k
    fin_cases j <;> fin_cases k
    · change A 0 0 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r0
    · change A 0 1 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r1
    · change A 0 2 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r2
    · change A 0 3 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r3
    · change A 0 4 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r4
    · change A 0 5 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r5
    · change A 1 0 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r6
    · change A 1 1 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r7
    · change A 1 2 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r8
    · change A 1 3 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r9
    · change A 1 4 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r10
    · change A 1 5 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r11
    · change A 2 0 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r12
    · change A 2 1 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r13
    · change A 2 2 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r14
    · change A 2 3 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r15
    · change A 2 4 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r16
    · change A 2 5 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r17
    · change A 3 0 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r18
    · change A 3 1 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r19
    · change A 3 2 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r20
    · change A 3 3 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r21
    · change A 3 4 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r22
    · change A 3 5 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r23
    · change A 4 0 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r24
    · change A 4 1 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r25
    · change A 4 2 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r26
    · change A 4 3 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r27
    · change A 4 4 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r28
    · change A 4 5 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r29
    · change A 5 0 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r30
    · change A 5 1 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r31
    · change A 5 2 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r32
    · change A 5 3 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r33
    · change A 5 4 = (1 / 2 : ℂ) * B 3 3 * 0
      simpa only [mul_one, mul_zero] using r34
    · change A 5 5 = (1 / 2 : ℂ) * B 3 3 * 1
      simpa only [mul_one, mul_zero] using r35
  · ext j k
    fin_cases j <;> fin_cases k
    · change B 0 0 = B 3 3 * 1
      simpa only [mul_one, mul_zero] using r36
    · change B 0 1 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r37
    · change B 0 2 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r38
    · change B 0 3 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r39
    · change B 1 0 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r40
    · change B 1 1 = B 3 3 * 1
      simpa only [mul_one, mul_zero] using r41
    · change B 1 2 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r42
    · change B 1 3 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r43
    · change B 2 0 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r44
    · change B 2 1 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r45
    · change B 2 2 = B 3 3 * 1
      simpa only [mul_one, mul_zero] using r46
    · change B 2 3 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r47
    · change B 3 0 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r48
    · change B 3 1 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r49
    · change B 3 2 = B 3 3 * 0
      simpa only [mul_one, mul_zero] using r50
    · change B 3 3 = B 3 3 * 1
      simpa only [mul_one, mul_zero] using (rfl : B 3 3 = B 3 3)

private def s (i : Fin 6) : ℂ := if i.val < 3 then 1 else -1
private def t (i : Fin 4) : ℂ := if i.val < 2 then 1 else -1

private theorem mix_diagonal (i : Fin 4) :
    mix (Matrix.diagonal t) forms i = t i • forms i := by
  classical
  simp [mix, Matrix.diagonal, Matrix.of_apply]

private theorem invariant (i : Fin 4) :
    (Matrix.diagonal s).transpose * forms i * Matrix.diagonal s =
      mix (Matrix.diagonal t) forms i := by
  rw [mix_diagonal]
  rw [Matrix.diagonal_transpose]
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [s, t, forms, coefficient, upper]

theorem witness : type_of% @OMA.S_mo_512412.main := by
  intro all
  have nz : forms ≠ 0 := by
    intro h
    have e := congrFun (congrFun (congrFun h 0) 4) 5
    change (-1 : ℂ) = 0 at e
    norm_num at e
  have alternating (i : Fin 4) : (forms i).transpose = -forms i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact (neg_zero : -(0 : ℂ) = 0).symm | exact (neg_neg (1 : ℂ)).symm
  have detS : (Matrix.diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    dsimp [s]
    split <;> norm_num
  have detT : (Matrix.diagonal t).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    dsimp [t]
    split <;> norm_num
  obtain ⟨a, _, hA, _⟩ := all forms nz alternating (fun _ _ => infinitesimal)
    (Matrix.diagonal s) (Matrix.diagonal t) detS detT invariant
  have hp := congrFun (congrFun hA 0) 0
  have hm := congrFun (congrFun hA 5) 5
  change (1 : ℂ) = a * 1 at hp
  change (-1 : ℂ) = a * 1 at hm
  rw [← hm] at hp
  norm_num at hp

end OMA.StabilizerWitness

theorem OMA.solution : type_of% @OMA.S_mo_512412.main :=
  OMA.StabilizerWitness.witness
