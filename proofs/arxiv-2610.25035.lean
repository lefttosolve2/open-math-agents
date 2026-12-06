import OMAStatements.S_arxiv_2610_25035
import Mathlib

/-!
# Saddle self-adjoint maps have at most one eigenvalue of each sign (arXiv:2610.25035)

Uses the real spectral theorem `hA.spectral_theorem` for `A : Matrix (Fin n) (Fin n) ℝ`
to diagonalize `u ⬝ᵥ (A *ᵥ v)` in the orthonormal eigenbasis columns of `hA.eigenvectorUnitary`,
extracting `λ_i * λ_j > 0` from two same-sign eigenvalues and proving the converse by the
Lagrange identity `2 * (⟨Au, u⟩⟨Av, v⟩ - ⟨Au, v⟩^2) = ∑ i j, λ_i λ_j (u'_i v'_j - u'_j v'_i)^2`.
-/

open Matrix
open scoped BigOperators

private lemma quadratic_form_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u v : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    u ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, hA.eigenvalues i * (Uᵀ *ᵥ u) i * (Uᵀ *ᵥ v) i := by
  intro U
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [Matrix.mulVec_diagonal, dotProduct, mul_assoc, mul_left_comm]

private lemma lagrange_det_identity (n : ℕ) (w u v : Fin n → ℝ) :
    2 * ((∑ i : Fin n, w i * u i * u i) * (∑ j : Fin n, w j * v j * v j) -
          (∑ i : Fin n, w i * u i * v i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * (u i * v j - u j * v i) ^ 2 := by
  let A1 : ℝ := ∑ i : Fin n, ∑ j : Fin n, (w i * u i * u i) * (w j * v j * v j)
  let A2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, (w j * u j * u j) * (w i * v i * v i)
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, (w i * u i * v i) * (w j * u j * v j)
  have hprod : (∑ i : Fin n, w i * u i * u i) * (∑ j : Fin n, w j * v j * v j) = A1 :=
    Finset.sum_mul_sum _ _ _ _
  have hsq : (∑ i : Fin n, w i * u i * v i) ^ 2 = B := by
    rw [sq]; exact Finset.sum_mul_sum _ _ _ _
  have hA12 : A1 = A2 := Finset.sum_comm
  have hcomb : 2 * (A1 - B) = (A1 + A2) - (B + B) := by linarith
  rw [hprod, hsq, hcomb]
  have hsumA : A1 + A2 = ∑ i : Fin n, ∑ j : Fin n,
      ((w i * u i * u i) * (w j * v j * v j) + (w j * u j * u j) * (w i * v i * v i)) := by
    dsimp [A1, A2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  have hsumB : B + B = ∑ i : Fin n, ∑ j : Fin n,
      (2 * ((w i * u i * v i) * (w j * u j * v j))) := by
    dsimp [B]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsumA, hsumB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  constructor
  · intro hsaddle
    have no_two_pos_prod : ∀ i j : Fin n, i ≠ j →
        0 < hA.eigenvalues i * hA.eigenvalues j → False := by
      intro i j hij hmul_pos
      let u : Fin n → ℝ := U *ᵥ Pi.single i 1
      let v : Fin n → ℝ := U *ᵥ Pi.single j 1
      have hUu : Uᵀ *ᵥ u = Pi.single i 1 := by
        dsimp [u]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      have hUv : Uᵀ *ᵥ v = Pi.single j 1 := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      have hu1 : u ⬝ᵥ u = 1 := by
        dsimp [u]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        simp [dotProduct, Pi.single_apply]
      have hv1 : v ⬝ᵥ v = 1 := by
        dsimp [v]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        simp [dotProduct, Pi.single_apply]
      have huv : u ⬝ᵥ v = 0 := by
        dsimp [u, v]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        simp [dotProduct, Pi.single_apply, hij.symm]
      have hle := hsaddle u v hu1 hv1 huv
      rw [quadratic_form_diag hA u u, quadratic_form_diag hA v v, quadratic_form_diag hA u v] at hle
      change (∑ k, hA.eigenvalues k * (Uᵀ *ᵥ u) k * (Uᵀ *ᵥ u) k) *
          (∑ k, hA.eigenvalues k * (Uᵀ *ᵥ v) k * (Uᵀ *ᵥ v) k) -
          (∑ k, hA.eigenvalues k * (Uᵀ *ᵥ u) k * (Uᵀ *ᵥ v) k) ^ 2 ≤ 0 at hle
      rw [hUu, hUv] at hle
      simp [Pi.single_apply, hij.symm] at hle
      linarith
    constructor
    · refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      by_contra hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact no_two_pos_prod i j hij (mul_pos hi hj)
    · refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      by_contra hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact no_two_pos_prod i j hij (mul_pos_of_neg_of_neg hi hj)
  · rintro ⟨hpos, hneg⟩ u v _ _ _
    let u' : Fin n → ℝ := Uᵀ *ᵥ u
    let v' : Fin n → ℝ := Uᵀ *ᵥ v
    rw [quadratic_form_diag hA u u, quadratic_form_diag hA v v, quadratic_form_diag hA u v]
    change (∑ i, hA.eigenvalues i * u' i * u' i) * (∑ j, hA.eigenvalues j * v' j * v' j) -
        (∑ i, hA.eigenvalues i * u' i * v' i) ^ 2 ≤ 0
    have hid := lagrange_det_identity n hA.eigenvalues u' v'
    have hsum_nonpos : ∑ i : Fin n, ∑ j : Fin n,
        hA.eigenvalues i * hA.eigenvalues j * (u' i * v' j - u' j * v' i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hprod : hA.eigenvalues i * hA.eigenvalues j ≤ 0 := by
          by_contra hgt
          push Not at hgt
          rcases mul_pos_iff.mp hgt with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact hij (Finset.card_le_one.mp hpos i (by simp [hi]) j (by simp [hj]))
          · exact hij (Finset.card_le_one.mp hneg i (by simp [hi]) j (by simp [hj]))
        exact mul_nonpos_of_nonpos_of_nonneg hprod (sq_nonneg _)
    linarith
