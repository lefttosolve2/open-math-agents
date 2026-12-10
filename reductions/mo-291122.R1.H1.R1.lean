import OMAReductions.R_mo_291122_R1
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
The rank-one family is empty. In rank two a nontrivial Gram-preserving
matrix of determinant one has negative characteristic discriminant.
Its integral trace is therefore -1, 0, or 1. Negation preserves the
Gram form and determinant in rank two and changes trace -1 to trace 1.
The two trace families cover the rank-two count, with a third hypothesis
for larger ranks.

Source: https://mathoverflow.net/questions/291122/subgroups-of-mathbbzn-with-rotational-symmetries
-/

-- Credit: @marksbuild

namespace OMA.R_mo_291122_R1_H1_R1

open Matrix OMA.S_mo_291122

private theorem rotation_discriminant (G U : Matrix (Fin 2) (Fin 2) ℤ)
    (symmetric : G 1 0 = G 0 1) (positive : 0 < G 0 0) (gramDet : 0 < G.det)
    (unitDet : U.det = 1) (nontrivial : U ≠ 1) (nonreflection : U ≠ -1)
    (preserves : U.transpose * G * U = G) : U.trace ^ 2 - 4 < 0 := by
  have inverse : U * adjugate U = 1 := by rw [Matrix.mul_adjugate, unitDet, one_smul]
  have skew : U.transpose * G = G * adjugate U := by
    calc
      U.transpose * G = (U.transpose * G) * (U * adjugate U) := by rw [inverse, mul_one]
      _ = ((U.transpose * G) * U) * adjugate U := by simp only [mul_assoc]
      _ = G * adjugate U := by rw [preserves]
  have at00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) skew
  have at01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) skew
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
  exact discriminant

/-- A rank-one integral matrix with determinant one is the identity. -/
private theorem rank_one_identity (U : Matrix (Fin 1) (Fin 1) ℤ) (determinant : U.det = 1) :
    U = 1 := by
  rw [Matrix.det_fin_one] at determinant
  ext i j
  fin_cases i
  fin_cases j
  simpa using determinant

/-- The nontrivial determinant-one rotations of an integral rank-two Gram form have only three possible traces. -/
private theorem rank_two_traces {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (positiveDet : 0 < (gram B).det)
    (unitDet : U.det = 1) (one : U ≠ 1) (negativeOne : U ≠ -1)
    (preserves : U.transpose * gram B * U = gram B) :
    U.trace = -1 ∨ U.trace = 0 ∨ U.trace = 1 := by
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
  have discr := rotation_discriminant G U symmetry firstPositive positiveDet unitDet one negativeOne preserves
  have lower : -2 < U.trace := by
    by_contra! h
    have prod := mul_nonneg (by omega : 0 ≤ -2 - U.trace) (by omega : 0 ≤ 2 - U.trace)
    nlinarith
  have upper : U.trace < 2 := by
    by_contra! h
    have prod := mul_nonneg (by omega : 0 ≤ U.trace - 2) (by omega : 0 ≤ U.trace + 2)
    nlinarith
  omega

/-- The rank-two trace-zero family. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U.transpose * gram B * U = gram B ∧ U.trace = 0} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The rank-two trace-one family, which also admits trace minus one by negation. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U.transpose * gram B * U = gram B ∧ U.trace = 1} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The irreducible family in ranks three and above. -/
def H3 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_291122_R1.H1 := by
  intro traceZero traceOne larger n m mPositive mLess
  by_cases hLarge : 3 ≤ m
  · exact larger n m hLarge mLess
  have small : m = 1 ∨ m = 2 := by omega
  rcases small with rfl | rfl
  · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro X lower A definition
    have empty : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro L seen
      rw [definition] at seen
      obtain ⟨_, U, _, _, _, determinant, one, _, _, _⟩ := seen
      exact one (rank_one_identity U determinant)
    rw [empty]
    exact ⟨Set.finite_empty, by simpa using pow_nonneg (by linarith : 0 ≤ X) (n - 1)⟩
  · obtain ⟨C₀, X₀, positive₀, lower₀, bound₀⟩ := traceZero n mLess
    obtain ⟨C₁, X₁, positive₁, _, bound₁⟩ := traceOne n mLess
    refine ⟨C₀ + C₁, max X₀ X₁, add_pos positive₀ positive₁, lower₀.trans (le_max_left _ _), ?_⟩
    intro X hX A definition
    let family (t : ℤ) : Set (AddSubgroup (Fin n → ℤ)) :=
      {L | ∃ (B : Matrix (Fin n) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
        columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
        U.det = 1 ∧ U.transpose * gram B * U = gram B ∧ U.trace = t}
    obtain ⟨finite₀, card₀⟩ := bound₀ X ((le_max_left _ _).trans hX) (family 0) rfl
    obtain ⟨finite₁, card₁⟩ := bound₁ X ((le_max_right _ _).trans hX) (family 1) rfl
    have subset : A ⊆ family 0 ∪ family 1 := by
      intro L seen
      rw [definition] at seen
      obtain ⟨B, U, hL, positive, hSize, determinant, one, negativeOne, preserves, _⟩ := seen
      have traces := rank_two_traces B U positive determinant one negativeOne preserves
      rcases traces with t | t | t
      · have negDet : (-U).det = 1 := by simp [Matrix.det_neg, determinant]
        have negPreserves : (-U).transpose * gram B * (-U) = gram B := by simpa using preserves
        have negTrace : (-U).trace = 1 := by simp [Matrix.trace_neg, t]
        exact Or.inr ⟨B, -U, hL, positive, hSize, negDet, negPreserves, negTrace⟩
      · exact Or.inl ⟨B, U, hL, positive, hSize, determinant, preserves, t⟩
      · exact Or.inr ⟨B, U, hL, positive, hSize, determinant, preserves, t⟩
    have finiteUnion := finite₀.union finite₁
    refine ⟨finiteUnion.subset subset, ?_⟩
    calc
      (A.ncard : ℝ) ≤ ((family 0 ∪ family 1).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard subset finiteUnion
      _ ≤ (family 0).ncard + (family 1).ncard := by exact_mod_cast Set.ncard_union_le (family 0) (family 1)
      _ ≤ C₀ * X ^ (n - 1) + C₁ * X ^ (n - 1) := add_le_add card₀ card₁
      _ = _ := (add_mul C₀ C₁ _).symm

end OMA.R_mo_291122_R1_H1_R1
