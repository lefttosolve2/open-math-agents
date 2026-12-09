import OMAStatements.S_mo_514052

-- Reduction mo-514052.R1 of A Laplacian interpretation of the Descartes quadratic form
-- Credit: @thomaskuijv
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction mo-514052.R1 of A Laplacian interpretation of the Descartes quadratic form

The weighted matrix `W` of the question is `W = Di * Gm * Di`, where `Di = diagonal (r ⁻¹)` and
`Gm i j = (r i ^ 2 + r j ^ 2 - d(i,j) ^ 2) / 2` is half the inversive-distance matrix of the four
circles. `Gm` factors as `Gm = Hm * Ks * Hmᵀ`, where the columns of `Hm` are `x`, `y`, `1` and
`|c|^2 - r^2`, and `Ks = !![1,0,0,0; 0,1,0,0; 0,0,0,-1/2; 0,0,-1/2,0]`. The third column of `Hm`
is the all-ones vector, `1 = Hm *ᵥ e3`, and `(Ks⁻¹) 2 2 = 0`, so `1 ᵀ Gm⁻¹ 1 = e3 ᵀ Ks⁻¹ e3 = 0`.
Since the curvature vector is `k = Di *ᵥ 1`, this gives `k ᵀ W⁻¹ k = 1 ᵀ Gm⁻¹ 1 = 0`: the first
conjunct of the statement, for arbitrary centre data.

What is left is the second conjunct: for four pairwise externally tangent circles the curvatures
satisfy Descartes' quadratic relation `(∑ k)^2 = 2 ∑ k^2`. That is a classical theorem (Descartes,
see also the Cayley–Menger determinant of the four centres) and is isolated as `H1`.
-/

open Matrix

namespace OMA.R_mo_514052_R1

open OMA.S_mo_514052

/-- Descartes' quadratic relation in curvature form: four circles that are pairwise externally
tangent satisfy `(∑ k)^2 = 2 ∑ k^2` for the curvatures `k i = (r i)⁻¹`. -/
def H1 : Prop :=
  ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    (∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) →
    (∑ i, (r i)⁻¹) ^ 2 = 2 * ∑ i, ((r i)⁻¹) ^ 2

private noncomputable abbrev Dm (r : Fin 4 → ℝ) : Mat := diagonal r

private noncomputable abbrev Di (r : Fin 4 → ℝ) : Mat := diagonal fun i => (r i)⁻¹

private noncomputable abbrev Gm (x y r : Fin 4 → ℝ) : Mat :=
  fun i j => (r i ^ 2 + r j ^ 2 - ((x i - x j) ^ 2 + (y i - y j) ^ 2)) / 2

private noncomputable abbrev Hm (x y r : Fin 4 → ℝ) : Mat :=
  of fun i => ![x i, y i, (1 : ℝ), x i ^ 2 + y i ^ 2 - r i ^ 2]

private noncomputable def Ks : Mat :=
  !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -(1 / 2); 0, 0, -(1 / 2), 0]

private noncomputable def Ksi : Mat :=
  !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -2; 0, 0, -2, 0]

private def e3 : Fin 4 → ℝ := Pi.single 2 1

private def ones : Fin 4 → ℝ := fun _ => 1

private lemma gm_eq (x y r : Fin 4 → ℝ) : Gm x y r = Hm x y r * Ks * (Hm x y r)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Hm, Ks, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hm_e3 (x y r : Fin 4 → ℝ) : Hm x y r *ᵥ e3 = ones := by
  funext i
  fin_cases i <;> simp [Hm, e3, ones, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma ks_mul_ksi : Ks * Ksi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ks, Ksi, Matrix.mul_apply, Fin.sum_univ_four]

private lemma det_ks_ne_zero : Ks.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det ks_mul_ksi
  rw [Matrix.det_mul, h0, Matrix.det_one] at h
  simp at h

private lemma di_mul_dm (r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) : Di r * Dm r = 1 := by
  ext i j
  have hi : r i ≠ 0 := ne_of_gt (hr i)
  simp only [Di, Dm, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp
  · simp [hij]

private lemma dm_mul_di (r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) : Dm r * Di r = 1 := by
  ext i j
  have hi : r i ≠ 0 := ne_of_gt (hr i)
  simp only [Di, Dm, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp
  · simp [hij]

private lemma det_di_ne_zero {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) : (Di r).det ≠ 0 := by
  rw [Di, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ne_of_gt (hr i))

private lemma weight_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = Di r * Gm x y r * Di r := by
  change weight x y r = diagonal (fun i => (r i)⁻¹) * Gm x y r * diagonal (fun i => (r i)⁻¹)
  ext i j
  have hi : r i ≠ 0 := ne_of_gt (hr i)
  have hj : r j ≠ 0 := ne_of_gt (hr j)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [weight, Gm, Matrix.of_apply]
  field_simp

private lemma det_weight_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    (weight x y r).det = (Di r).det * (Gm x y r).det * (Di r).det := by
  rw [weight_eq x y r hr, Matrix.det_mul, Matrix.det_mul]

private lemma gm_det_ne_zero (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) : (Gm x y r).det ≠ 0 := by
  intro h0
  apply hW
  rw [det_weight_eq x y r hr, h0]
  ring

private lemma hm_det_ne_zero (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) : (Hm x y r).det ≠ 0 := by
  have hG := gm_det_ne_zero x y r hr hW
  intro h0
  apply hG
  rw [gm_eq x y r, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
  ring

private lemma di_mulVec_ones (r : Fin 4 → ℝ) : Di r *ᵥ ones = fun i => (r i)⁻¹ := by
  funext i
  simp [Di, ones, Matrix.mulVec_diagonal]

private lemma curvature_eq_di (r : Fin 4 → ℝ) : curvature r = Di r *ᵥ ones := by
  rw [di_mulVec_ones]
  rfl

private lemma dot_dm (r : Fin 4 → ℝ) (p q : Fin 4 → ℝ) :
    dotProduct p (Dm r *ᵥ q) = ∑ i, r i * p i * q i := by
  simp only [Dm, dotProduct, Matrix.mulVec_diagonal, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The all-ones vector is isotropic for `Gm⁻¹`. -/
private lemma ones_isotropic (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) :
    dotProduct ones ((Gm x y r)⁻¹ *ᵥ ones) = 0 := by
  have hHdet := hm_det_ne_zero x y r hr hW
  have hHunit : IsUnit (Hm x y r).det := isUnit_iff_ne_zero.mpr hHdet
  have hHunitT : IsUnit ((Hm x y r)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact hHunit
  have hfac : (Gm x y r)⁻¹ = (Hm x y r)ᵀ⁻¹ * Ks⁻¹ * (Hm x y r)⁻¹ := by
    rw [gm_eq x y r, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hinvH : (Hm x y r)⁻¹ *ᵥ ones = e3 := by
    calc (Hm x y r)⁻¹ *ᵥ ones
        = (Hm x y r)⁻¹ *ᵥ (Hm x y r *ᵥ e3) := by rw [hm_e3]
      _ = ((Hm x y r)⁻¹ * Hm x y r) *ᵥ e3 := by rw [Matrix.mulVec_mulVec]
      _ = e3 := by rw [Matrix.nonsing_inv_mul _ hHunit, Matrix.one_mulVec]
  have hstep : (Gm x y r)⁻¹ *ᵥ ones = (Hm x y r)ᵀ⁻¹ *ᵥ (Ks⁻¹ *ᵥ e3) := by
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinvH]
  have hdot :
      dotProduct ones ((Hm x y r)ᵀ⁻¹ *ᵥ (Ks⁻¹ *ᵥ e3)) = dotProduct e3 (Ks⁻¹ *ᵥ e3) := by
    rw [← hm_e3 x y r, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      Matrix.mul_nonsing_inv _ hHunitT, Matrix.vecMul_one]
  rw [hstep, hdot, Matrix.inv_eq_right_inv ks_mul_ksi]
  simp [e3, Ksi, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The curvature vector is isotropic for `W⁻¹`: the first conjunct of the statement. -/
private lemma curvature_isotropic (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  have hGdet := gm_det_ne_zero x y r hr hW
  have hGunit : IsUnit (Gm x y r).det := isUnit_iff_ne_zero.mpr hGdet
  have hWinv : (weight x y r)⁻¹ = Dm r * (Gm x y r)⁻¹ * Dm r := by
    rw [weight_eq x y r hr]
    refine Matrix.inv_eq_left_inv ?_
    calc (Dm r * (Gm x y r)⁻¹ * Dm r) * (Di r * Gm x y r * Di r)
        = Dm r * (Gm x y r)⁻¹ * (Dm r * Di r) * Gm x y r * Di r := by noncomm_ring
      _ = Dm r * (Gm x y r)⁻¹ * 1 * Gm x y r * Di r := by rw [dm_mul_di r hr]
      _ = Dm r * ((Gm x y r)⁻¹ * Gm x y r) * Di r := by noncomm_ring
      _ = Dm r * 1 * Di r := by rw [Matrix.nonsing_inv_mul _ hGunit]
      _ = 1 := by rw [Matrix.mul_one, dm_mul_di r hr]
  have h1 : (Dm r * (Gm x y r)⁻¹ * Dm r) *ᵥ (Di r *ᵥ ones)
      = Dm r *ᵥ ((Gm x y r)⁻¹ *ᵥ ones) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hinner : Dm r *ᵥ (Di r *ᵥ ones) = ones := by
      rw [Matrix.mulVec_mulVec, dm_mul_di r hr, Matrix.one_mulVec]
    rw [hinner]
  have h2 : dotProduct (Di r *ᵥ ones) (Dm r *ᵥ ((Gm x y r)⁻¹ *ᵥ ones))
      = ∑ i, r i * (Di r *ᵥ ones) i * ((Gm x y r)⁻¹ *ᵥ ones) i :=
    dot_dm r _ _
  rw [curvature_eq_di, hWinv, h1, h2, di_mulVec_ones]
  have hterm : ∀ i, r i * (r i)⁻¹ * ((Gm x y r)⁻¹ *ᵥ ones) i
      = ((Gm x y r)⁻¹ *ᵥ ones) i := by
    intro i
    have hi : r i ≠ 0 := ne_of_gt (hr i)
    field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simpa [dotProduct, ones] using ones_isotropic x y r hr hW

private lemma conj2_of_H1 (h1 : H1) (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (htan : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    dotProduct (curvature r) ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r)
      = 0 := by
  have hS : (∑ i, (r i)⁻¹) ^ 2 = 2 * ∑ i, ((r i)⁻¹) ^ 2 := h1 x y r hr htan
  have hM : ∀ i j, (completeLaplacian - (2 : ℝ) • (1 : Mat)) i j = if i = j then 1 else -1 := by
    intro i j
    by_cases h : i = j <;>
      simp [completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, h] <;>
      norm_num
  have hcomp : ∀ i, ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r) i
      = 2 * curvature r i - ∑ j, curvature r j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hM, curvature]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  simp only [dotProduct, hcomp, curvature, Fin.sum_univ_four] at hS ⊢
  nlinarith [hS]

theorem main : H1 → type_of% @OMA.S_mo_514052.main := by
  intro h1 x y r hr
  refine ⟨?_, ?_⟩
  · intro hW
    have hdiff : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
      rw [laplacian]
      exact sub_sub_cancel _ _
    rw [hdiff]
    exact curvature_isotropic x y r hr hW
  · intro htan
    exact conj2_of_H1 h1 x y r hr htan

end OMA.R_mo_514052_R1
