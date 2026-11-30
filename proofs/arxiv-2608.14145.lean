import OMAStatements.S_arxiv_2608_14145
import Mathlib

open OMA.S_arxiv_2608_14145 Matrix

namespace OMA.P_arxiv_2608_14145

lemma inv_diag_pos {h : ℕ} (v : Fin h → ℝ) (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (hv i)

lemma S_apply {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i)
    (i j : Fin h) : S M e i j = (Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j) := by
  unfold S Dhalf
  rw [inv_diag_pos _ (fun i => (Real.sqrt_pos.2 (he i)).ne')]
  simp [diagonal_mul, mul_diagonal]

lemma symm_iff {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    (S M e)ᵀ = S M e ↔ Mestre M e := by
  constructor
  · intro hS i j
    have h1 := congrFun (congrFun hS j) i
    rw [transpose_apply, S_apply M e he, S_apply M e he] at h1
    have hi := Real.sqrt_pos.2 (he i)
    have hj := Real.sqrt_pos.2 (he j)
    have hi2 := Real.sq_sqrt (he i).le
    have hj2 := Real.sq_sqrt (he j).le
    field_simp at h1
    rw [hi2, hj2] at h1
    linear_combination h1
  · intro hM
    ext i j
    rw [transpose_apply, S_apply M e he, S_apply M e he]
    have hi := Real.sqrt_pos.2 (he i)
    have hj := Real.sqrt_pos.2 (he j)
    have hi2 := Real.sq_sqrt (he i).le
    have hj2 := Real.sq_sqrt (he j).le
    have := hM i j
    field_simp
    rw [← hi2, ← hj2] at this
    linear_combination (-1) * this

lemma selfadj_iff {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    SelfAdj M e ↔ Mestre M e := by
  constructor
  · intro hA i j
    have h1 := hA (Pi.single j 1) (Pi.single i 1)
    simp [ip, Pi.single_apply, mulVec, dotProduct, ite_div, Finset.sum_ite_eq'] at h1
    have hi := (he i).ne'
    have hj := (he j).ne'
    field_simp at h1
    linear_combination h1
  · intro hM u v
    unfold ip
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hi := (he i).ne'
    have hj := (he j).ne'
    have := hM i j
    field_simp
    linear_combination (-1 * u i * v j) * this

lemma Dhalf_unit {h : ℕ} (e : Fin h → ℝ) (he : ∀ i, 0 < e i) : IsUnit (Dhalf e) := by
  rw [isUnit_iff_isUnit_det]
  unfold Dhalf
  rw [det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 (fun i _ => (Real.sqrt_pos.2 (he i)).ne'))

lemma M_eq {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    M = Dhalf e * S M e * (Dhalf e)⁻¹ := by
  have hu := (isUnit_iff_isUnit_det _).1 (Dhalf_unit e he)
  unfold S
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

end OMA.P_arxiv_2608_14145

open OMA.P_arxiv_2608_14145 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14145.main := by
  intro h M e he
  refine ⟨fun hM => ⟨(symm_iff M e he).2 hM, ?_, ⟨?_, ?_⟩, (selfadj_iff M e he).2 hM, ?_⟩,
    symm_iff M e he, selfadj_iff M e he⟩
  · rw [inv_diag_pos e (fun i => (he i).ne')]
    ext i j
    simp only [transpose_apply, diagonal_mul, mul_diagonal]
    have := hM i j
    have hi := (he i).ne'
    field_simp
    linear_combination -this
  · conv_lhs => rw [M_eq M e he]
    have hu := (isUnit_iff_isUnit_det _).1 (Dhalf_unit e he)
    rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  · have hS : (S M e).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (symm_iff M e he).2 hM
    have hspec := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    set U : Matrix (Fin h) (Fin h) ℝ := (hS.eigenvectorUnitary : Matrix (Fin h) (Fin h) ℝ)
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUinv : U⁻¹ = star U := inv_eq_left_inv hUU
    have hUunit : IsUnit U := by
      rw [isUnit_iff_isUnit_det]
      exact isUnit_det_of_left_inverse hUU
    refine ⟨Dhalf e * U, (Dhalf_unit e he).mul hUunit, fun i => hS.eigenvalues i, ?_⟩
    rw [Matrix.mul_inv_rev, hUinv]
    conv_lhs => rw [M_eq M e he, hspec]
    simp only [Matrix.mul_assoc]
    congr 3
  · intro i j
    have hi := Real.sqrt_pos.2 (he i)
    have hj := Real.sqrt_pos.2 (he j)
    refine ⟨?_, ?_⟩
    · rw [S_apply M e he]
      constructor
      · intro hp
        by_contra hc
        rw [not_lt] at hc
        have : (Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hi).le hc) hj.le
        linarith
      · intro hp
        positivity
    · have := hM i j
      have hei := he i
      have hej := he j
      constructor
      · intro hp
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      · intro hp
        by_contra hc
        rw [not_lt] at hc
        nlinarith
