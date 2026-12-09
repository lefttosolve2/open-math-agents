import OMAStatements.S_mo_514052

/-!
# A weighted Descartes relation for four circles

`W i j = (r i ^ 2 + r j ^ 2 - d i j ^ 2) / (2 * r i * r j)` is `Di * Gm * Di` with `Di` the
diagonal of the inverse radii and `Gm` half the inversive-distance matrix. `Gm` factors as
`Hm * Ks * Hm transpose` with the columns of `Hm` equal to `x`, `y`, `1` and `|c| ^ 2 - r ^ 2`,
and the third column is the all-ones vector, whose image under `Ks inverse` is isotropic. That
gives `k dot W inverse k = 0` for arbitrary centres, the first conjunct.

For four pairwise tangent circles `d i j = r i + r j`, so `W` is `1` on the diagonal and `-1`
off it, which is `L K4 - 2`. That matrix squares to `4` times the identity, so it is `4` times
its own inverse, and `k dot W inverse k = 0` turns into `k dot (L K4 - 2) k = 0`, the second
conjunct. Together they are the statement, with the Descartes relation as the corollary
`(∑ k) ^ 2 = 2 * ∑ k ^ 2`.
-/

open Matrix
open OMA.S_mo_514052

namespace Mo514052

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

/-- The weighted entry is the Descartes matrix entry for tangent circles. -/
private lemma weight_tangent_apply (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (htan : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) (i j : Fin 4) :
    weight x y r i j = if i = j then 1 else -1 := by
  by_cases h : i = j
  · subst h
    have hi : r i ≠ 0 := ne_of_gt (hr i)
    simp [weight]
    field_simp
    ring
  · have ht := htan i j h
    have hi : r i ≠ 0 := ne_of_gt (hr i)
    have hj : r j ≠ 0 := ne_of_gt (hr j)
    simp only [weight, h, if_false, ht]
    field_simp
    ring

/-- `L K4 - 2` has the same entries: one on the diagonal, minus one off it. -/
private lemma descartes_apply (i j : Fin 4) :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)) i j = if i = j then 1 else -1 := by
  by_cases h : i = j <;>
    simp [completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, h] <;>
    norm_num

private lemma weight_tangent (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (htan : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
  ext i j
  rw [weight_tangent_apply x y r hr htan i j, descartes_apply i j]

/-- The Descartes matrix written out, so the arithmetic is numeric from here on. -/
private lemma descartes_literal :
    (completeLaplacian - (2 : ℝ) • (1 : Mat))
      = !![(1 : ℝ), -1, -1, -1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> norm_num

/-- The Descartes matrix squares to four times the identity. -/
private lemma descartes_mul_self :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)) * (completeLaplacian - (2 : ℝ) • (1 : Mat))
      = (4 : ℝ) • (1 : Mat) := by
  rw [descartes_literal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply] <;>
    norm_num

private lemma descartes_det_ne_zero : (completeLaplacian - (2 : ℝ) • (1 : Mat)).det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det descartes_mul_self
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin] at h
  norm_num at h

private lemma descartes_inv :
    (completeLaplacian - (2 : ℝ) • (1 : Mat))⁻¹
      = (1 / 4 : ℝ) • (completeLaplacian - (2 : ℝ) • (1 : Mat)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, descartes_mul_self, smul_smul]
  norm_num

end Mo514052

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  refine ⟨?_, ?_⟩
  · intro hW
    have hdiff : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
      rw [laplacian]
      exact sub_sub_cancel _ _
    rw [hdiff]
    exact Mo514052.curvature_isotropic x y r hr hW
  · intro htan
    have hWtan := Mo514052.weight_tangent x y r hr htan
    have hdet : (weight x y r).det ≠ 0 := by
      rw [hWtan]
      exact Mo514052.descartes_det_ne_zero
    have hiso := Mo514052.curvature_isotropic x y r hr hdet
    rw [hWtan, Mo514052.descartes_inv, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hiso
    have hquarter : (1 / 4 : ℝ) * dotProduct (curvature r)
        ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r) = 0 := hiso
    linarith [hquarter]
