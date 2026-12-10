import OMAReductions.R_mo_291122_R1
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
The reducible family is empty in ranks one and two. A one-dimensional
rotation with determinant one is the identity. For a nontrivial binary
rotation, the Gram matrix identity forces the characteristic discriminant
strictly below zero. This also proves irreducibility of the minimal polynomial.

The remaining hypotheses give the count in rank three and in higher ranks.
Source: https://mathoverflow.net/questions/291122/subgroups-of-mathbbzn-with-rotational-symmetries
-/

-- Credit: @marksbuild

namespace OMA.R_mo_291122_R1_H2_R1

open Matrix Polynomial OMA.S_mo_291122

/-- A nontrivial orientation-preserving isometry of a positive definite
binary form has an irreducible rational characteristic polynomial. -/
private theorem irreducible_minpoly (G U : Matrix (Fin 2) (Fin 2) ℚ)
    (symmetric : G 1 0 = G 0 1) (positive : 0 < G 0 0) (gramDet : 0 < G.det)
    (unitDet : U.det = 1) (nontrivial : U ≠ 1) (nonreflection : U ≠ -1)
    (preserves : U.transpose * G * U = G) : Irreducible (minpoly ℚ U) := by
  have inverse : U * adjugate U = 1 := by rw [Matrix.mul_adjugate, unitDet, one_smul]
  have skew : U.transpose * G = G * adjugate U := by
    calc
      U.transpose * G = (U.transpose * G) * (U * adjugate U) := by rw [inverse, mul_one]
      _ = ((U.transpose * G) * U) * adjugate U := by simp only [mul_assoc]
      _ = G * adjugate U := by rw [preserves]
  have at00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) skew
  have at01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) skew
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, symmetric] at at00 at01
  have eq00 : G 0 0 * (U 0 0 - U 1 1) = -(2 * G 0 1 * U 1 0) := by linear_combination at00
  have eq01 : G 0 0 * U 0 1 = -(G 1 1 * U 1 0) := by linear_combination at01
  have det := unitDet
  rw [Matrix.det_fin_two] at det
  have offdiag : U 1 0 ≠ 0 := by
    intro zero
    have top : U 0 1 = 0 := by
      have product : G 0 0 * U 0 1 = 0 := by simpa [zero] using eq01
      exact (mul_eq_zero.mp product).resolve_left positive.ne'
    have diagonal : U 0 0 = U 1 1 := by
      have product : G 0 0 * (U 0 0 - U 1 1) = 0 := by simpa [zero] using eq00
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left positive.ne')
    have square : U 0 0 * U 0 0 = 1 := by simpa [top, ← diagonal] using det
    have product : (U 0 0 - 1) * (U 0 0 + 1) = 0 := by linear_combination square
    rcases mul_eq_zero.mp product with h | h
    · have value : U 0 0 = 1 := sub_eq_zero.mp h
      apply nontrivial
      ext i j
      fin_cases i <;> fin_cases j <;> simp [top, zero, ← diagonal, value]
    · have value : U 0 0 = -1 := eq_neg_of_add_eq_zero_left h
      apply nonreflection
      ext i j
      fin_cases i <;> fin_cases j <;> simp [top, zero, ← diagonal, value]
  have scaledDiscriminant : G 0 0 ^ 2 * (U.trace ^ 2 - 4) = -(4 * G.det * (U 1 0) ^ 2) := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, symmetric]
    calc
      _ = (G 0 0 * (U 0 0 - U 1 1)) ^ 2 + 4 * (G 0 0 * U 0 1) * (G 0 0 * U 1 0) := by
        linear_combination 4 * (G 0 0)^2 * det
      _ = _ := by rw [eq00, eq01]; ring
  have discriminant : U.trace ^ 2 - 4 < 0 := by
    have rightPositive : 0 < 4 * G.det * (U 1 0) ^ 2 :=
      mul_pos (mul_pos (by decide) gramDet) (sq_pos_of_ne_zero offdiag)
    by_contra! h
    have leftNonneg := mul_nonneg (sq_nonneg (G 0 0)) h
    linarith
  have degree : U.charpoly.natDegree = 2 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have irreducible : Irreducible U.charpoly := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [degree])
    intro r isRoot
    have value : r ^ 2 - U.trace * r + 1 = 0 := by
      simpa [Polynomial.IsRoot, Matrix.charpoly_fin_two, unitDet] using isRoot
    nlinarith [sq_nonneg (2 * r - U.trace)]
  have equal := minpoly.eq_of_irreducible_of_monic irreducible U.aeval_self_charpoly U.charpoly_monic
  rwa [← equal]


/-- A rank-one integral matrix with determinant one is the identity. -/
private theorem rank_one_identity (U : Matrix (Fin 1) (Fin 1) ℤ) (determinant : U.det = 1) :
    U = 1 := by
  rw [Matrix.det_fin_one] at determinant
  ext i j
  fin_cases i
  fin_cases j
  simpa using determinant

/-- A rank-two integral rotation of a positive definite Gram form has an irreducible minimal polynomial. -/
private theorem rank_two_irreducible {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (positiveDet : 0 < (gram B).det)
    (unitDet : U.det = 1) (one : U ≠ 1) (negativeOne : U ≠ -1)
    (preserves : U.transpose * gram B * U = gram B) :
    Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ))) := by
  let G := gram B
  have symmetry : G 1 0 = G 0 1 := by
    change (B.transpose * B) 1 0 = (B.transpose * B) 0 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have firstNonnegative : 0 ≤ G 0 0 := by
    change 0 ≤ (B.transpose * B) 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (B i 0)
  have firstPositive : 0 < G 0 0 := by
    have bound : 0 < G.det := positiveDet
    rw [Matrix.det_fin_two, symmetry] at bound
    rcases eq_or_lt_of_le firstNonnegative with zero | hp
    · rw [← zero, zero_mul] at bound
      nlinarith [mul_self_nonneg (G 0 1)]
    · exact hp
  let toQ := Int.castRingHom ℚ
  have castInjective : Function.Injective (toQ.mapMatrix :
      Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℚ) := Matrix.map_injective Int.cast_injective
  change Irreducible (minpoly ℚ (toQ.mapMatrix U))
  apply irreducible_minpoly (toQ.mapMatrix G) (toQ.mapMatrix U)
  · change ((G 1 0 : ℤ) : ℚ) = (G 0 1 : ℤ)
    exact_mod_cast symmetry
  · change 0 < ((G 0 0 : ℤ) : ℚ)
    exact_mod_cast firstPositive
  · rw [← RingHom.map_det]
    change 0 < ((G.det : ℤ) : ℚ)
    exact_mod_cast positiveDet
  · rw [← RingHom.map_det, unitDet, map_one]
  · intro equality
    apply one
    exact castInjective (equality.trans (map_one toQ.mapMatrix).symm)
  · intro equality
    apply negativeOne
    exact castInjective (equality.trans (by rw [map_neg, map_one]))
  · have cast := congrArg toQ.mapMatrix preserves
    simpa only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map, G] using cast

/-- The reducible family in rank three. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 3) ℤ) (U : Matrix (Fin 3) (Fin 3) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          ¬ Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)
/-- The reducible family in ranks four and above. -/
def H2 : Prop :=
  ∀ n m : ℕ, 4 ≤ m → m < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          ¬ Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)
theorem main : H1 → H2 → OMA.R_mo_291122_R1.H2 := by
  intro rankThree larger n m mPositive mLess
  by_cases hLarge : 4 ≤ m
  · exact larger n m hLarge mLess
  by_cases hThree : m = 3
  · subst m
    exact rankThree n mLess
  have small : m = 1 ∨ m = 2 := by omega
  refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
  intro X lower A definition
  have empty : A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro L seen
    rw [definition] at seen
    obtain ⟨B, U, _, positive, _, determinant, one, negativeOne, preserves, reducible⟩ := seen
    rcases small with rfl | rfl
    · exact one (rank_one_identity U determinant)
    · exact reducible (rank_two_irreducible B U positive determinant one negativeOne preserves)
  rw [empty]
  have xNonnegative : 0 ≤ X := le_trans (by norm_num) lower
  exact ⟨Set.finite_empty, by simpa using pow_nonneg xNonnegative (n - 1)⟩

end OMA.R_mo_291122_R1_H2_R1
