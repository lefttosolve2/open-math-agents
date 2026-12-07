import OMAStatements.S_mo_514052

-- Problem: A Laplacian interpretation of the Descartes quadratic form
-- Upstream: formal-conjectures statements/mo-514052.lean:0 (declaration OMA.S_mo_514052.main)
-- Credit: @saques
-- The inversive Gram matrix of four plane circles factors as Vᵀ B V;
-- kᵀ W⁻¹ k equals the (3,3) entry of B⁻¹, which is 0. External tangency
-- identifies W with the shifted K₄ Laplacian, and Descartes follows.

open Matrix hiding gram
open OMA.S_mo_514052

lemma degree_sub_laplacian (W : Mat) : degree W - laplacian W = W := by
  simp [laplacian]

/-- Intermediate Gram matrix: `weight i j = invGram i j / (r i * r j)`. -/
noncomputable def invGram (x y r : Fin 4 → ℝ) : Mat :=
  fun i j => (r i ^ 2 + r j ^ 2 - ((x i - x j) ^ 2 + (y i - y j) ^ 2)) / 2

lemma weight_eq_invGram (x y r : Fin 4 → ℝ) :
    weight x y r =
      diagonal (fun i => (r i)⁻¹) * invGram x y r * diagonal (fun i => (r i)⁻¹) := by
  ext i j
  have h :
      (diagonal (fun i => (r i)⁻¹) * invGram x y r * diagonal (fun i => (r i)⁻¹)) i j =
        (r i)⁻¹ * invGram x y r i j * (r j)⁻¹ := by
    rw [Matrix.mul_assoc]
    simp [diagonal_mul, mul_diagonal]
    ring
  rw [h, weight, invGram]
  ring

/-- Columns are `(x_j, y_j, τ_j, 1)` with `τ_j = (x_j² + y_j² - r_j²)/2`. -/
noncomputable def embed (x y r : Fin 4 → ℝ) : Mat := fun i j =>
  if i = 0 then x j
  else if i = 1 then y j
  else if i = 2 then ((x j) ^ 2 + (y j) ^ 2 - (r j) ^ 2) / 2
  else 1

/-- Lorentz block `diag(I₂, [[0,-1],[-1,0]])`. -/
def formB : Mat := fun i j =>
  if i = 0 ∧ j = 0 then 1
  else if i = 1 ∧ j = 1 then 1
  else if i = 2 ∧ j = 3 then -1
  else if i = 3 ∧ j = 2 then -1
  else 0

lemma formB_sq : formB * formB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formB, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

lemma formB_isUnit : IsUnit formB.det := by
  have h : formB.det * formB.det = 1 := by
    rw [← det_mul, formB_sq, det_one]
  exact ⟨⟨formB.det, formB.det, h, h⟩, rfl⟩

lemma formB_inv : formB⁻¹ = formB :=
  inv_eq_left_inv formB_sq

lemma gram_eq_embed (x y r : Fin 4 → ℝ) :
    invGram x y r = (embed x y r)ᵀ * formB * embed x y r := by
  ext i j
  simp [invGram, embed, formB, transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]
  ring

lemma ones_eq_embed_transpose (x y r : Fin 4 → ℝ) :
    (1 : Fin 4 → ℝ) = (embed x y r)ᵀ *ᵥ Pi.single (3 : Fin 4) (1 : ℝ) := by
  ext i
  simp [embed, mulVec, dotProduct, transpose_apply, Pi.single_apply, Fin.sum_univ_four]

lemma diagonal_r_rinv {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) :
    diagonal (fun i => (r i)⁻¹) * diagonal r = 1 := by
  ext i j
  simp [diagonal_apply, Matrix.one_apply, Matrix.mul_apply]
  by_cases h : i = j
  · subst h; simp; exact inv_mul_cancel₀ (hr i).ne'
  · simp [h]

lemma diagonal_rinv_r {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) :
    diagonal r * diagonal (fun i => (r i)⁻¹) = 1 := by
  ext i j
  simp [diagonal_apply, Matrix.one_apply, Matrix.mul_apply]
  by_cases h : i = j
  · subst h; simp; exact mul_inv_cancel₀ (hr i).ne'
  · simp [h]

lemma weight_det_eq (x y r : Fin 4 → ℝ) :
    (weight x y r).det =
      (∏ i, (r i)⁻¹) * (invGram x y r).det * (∏ i, (r i)⁻¹) := by
  simp [weight_eq_invGram, det_mul, det_diagonal]

lemma isUnit_invGram_of_weight {x y r : Fin 4 → ℝ} (_hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) : IsUnit (invGram x y r).det := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro hg
  exact hW (by simp [weight_det_eq x y r, hg])

lemma isUnit_embed_of_invGram {x y r : Fin 4 → ℝ}
    (hG : IsUnit (invGram x y r).det) : IsUnit (embed x y r).det := by
  have hdet : (invGram x y r).det =
      (embed x y r).det * formB.det * (embed x y r).det := by
    rw [gram_eq_embed, det_mul, det_mul, det_transpose]
  refine isUnit_iff_ne_zero.mpr ?_
  intro hv
  exact isUnit_iff_ne_zero.mp hG (by simp [hdet, hv])

lemma inv_of_VTBV {V : Mat} (hV : IsUnit V.det) :
    (Vᵀ * formB * V)⁻¹ = V⁻¹ * formB⁻¹ * (Vᵀ)⁻¹ := by
  apply inv_eq_left_inv
  calc
    V⁻¹ * formB⁻¹ * (Vᵀ)⁻¹ * (Vᵀ * formB * V)
        = V⁻¹ * formB⁻¹ * ((Vᵀ)⁻¹ * Vᵀ) * formB * V := by simp [mul_assoc]
    _ = V⁻¹ * formB⁻¹ * 1 * formB * V := by
        rw [nonsing_inv_mul (A := Vᵀ) (by simpa [det_transpose] using hV)]
    _ = V⁻¹ * (formB⁻¹ * formB) * V := by simp [mul_assoc]
    _ = V⁻¹ * 1 * V := by rw [nonsing_inv_mul (A := formB) formB_isUnit]
    _ = V⁻¹ * V := by simp
    _ = 1 := nonsing_inv_mul (A := V) hV

lemma embed_invGram_inv_embed {x y r : Fin 4 → ℝ}
    (hG : IsUnit (invGram x y r).det) :
    embed x y r * (invGram x y r)⁻¹ * (embed x y r)ᵀ = formB⁻¹ := by
  have hV := isUnit_embed_of_invGram hG
  have hinv := inv_of_VTBV (V := embed x y r) hV
  rw [gram_eq_embed, hinv]
  calc
    embed x y r * ((embed x y r)⁻¹ * formB⁻¹ * ((embed x y r)ᵀ)⁻¹) * (embed x y r)ᵀ
        = (embed x y r * (embed x y r)⁻¹) * formB⁻¹ *
            (((embed x y r)ᵀ)⁻¹ * (embed x y r)ᵀ) := by simp [mul_assoc]
    _ = 1 * formB⁻¹ * 1 := by
        rw [mul_nonsing_inv (A := embed x y r) hV,
          nonsing_inv_mul (A := (embed x y r)ᵀ)
            (by simpa [det_transpose] using hV)]
    _ = formB⁻¹ := by simp

lemma ones_dot_invGram_inv_ones {x y r : Fin 4 → ℝ}
    (hG : IsUnit (invGram x y r).det) :
    dotProduct (1 : Fin 4 → ℝ) ((invGram x y r)⁻¹ *ᵥ (1 : Fin 4 → ℝ)) = 0 := by
  set e : Fin 4 → ℝ := Pi.single (3 : Fin 4) (1 : ℝ)
  set V := embed x y r
  have h1 := ones_eq_embed_transpose x y r
  have hcancel := embed_invGram_inv_embed hG
  have hL :
      dotProduct (Vᵀ *ᵥ e) ((invGram x y r)⁻¹ *ᵥ (Vᵀ *ᵥ e)) =
        dotProduct e ((V * (invGram x y r)⁻¹ * Vᵀ) *ᵥ e) := by
    have hvt : Vᵀ *ᵥ e = e ᵥ* V := by
      rw [← vecMul_transpose (A := Vᵀ), transpose_transpose]
    calc
      dotProduct (Vᵀ *ᵥ e) ((invGram x y r)⁻¹ *ᵥ (Vᵀ *ᵥ e))
          = dotProduct (e ᵥ* V) ((invGram x y r)⁻¹ *ᵥ (Vᵀ *ᵥ e)) := by rw [hvt]
      _ = dotProduct e (V *ᵥ ((invGram x y r)⁻¹ *ᵥ (Vᵀ *ᵥ e))) := by
            rw [← dotProduct_mulVec]
      _ = dotProduct e ((V * (invGram x y r)⁻¹) *ᵥ (Vᵀ *ᵥ e)) := by
            rw [mulVec_mulVec]
      _ = dotProduct e ((V * (invGram x y r)⁻¹ * Vᵀ) *ᵥ e) := by
            rw [mulVec_mulVec]
  rw [h1, hL, hcancel, formB_inv]
  simp [e, formB, mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_four]

lemma weight_inv_eq {x y r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    (hG : IsUnit (invGram x y r).det) :
    (weight x y r)⁻¹ = diagonal r * (invGram x y r)⁻¹ * diagonal r := by
  apply inv_eq_left_inv
  have hD := diagonal_rinv_r hr
  rw [weight_eq_invGram]
  rw [show
        (diagonal r * (invGram x y r)⁻¹ * diagonal r) *
            (diagonal (fun i => (r i)⁻¹) * invGram x y r * diagonal (fun i => (r i)⁻¹)) =
          diagonal r * (invGram x y r)⁻¹ *
            (diagonal r * diagonal (fun i => (r i)⁻¹)) *
            invGram x y r * diagonal (fun i => (r i)⁻¹) by ac_rfl]
  rw [hD]
  simp
  rw [show
        diagonal r * (invGram x y r)⁻¹ * invGram x y r * diagonal (fun i => (r i)⁻¹) =
          diagonal r * ((invGram x y r)⁻¹ * invGram x y r) *
            diagonal (fun i => (r i)⁻¹) by ac_rfl]
  rw [nonsing_inv_mul (A := invGram x y r) hG]
  simp [hD]

lemma curvature_dot_inv {x y r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  have hG := isUnit_invGram_of_weight hr hW
  have hinv := weight_inv_eq hr hG
  have hDk : diagonal r *ᵥ curvature r = (1 : Fin 4 → ℝ) := by
    ext i
    simp [mulVec_diagonal, curvature]
    exact mul_inv_cancel₀ (hr i).ne'
  have : (weight x y r)⁻¹ *ᵥ curvature r =
      diagonal r *ᵥ ((invGram x y r)⁻¹ *ᵥ (1 : Fin 4 → ℝ)) := by
    rw [hinv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hDk]
  rw [this]
  have hsym :
      dotProduct (curvature r)
          (diagonal r *ᵥ ((invGram x y r)⁻¹ *ᵥ (1 : Fin 4 → ℝ))) =
        dotProduct (diagonal r *ᵥ curvature r)
          ((invGram x y r)⁻¹ *ᵥ (1 : Fin 4 → ℝ)) := by
    simp [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsym, hDk]
  exact ones_dot_invGram_inv_ones hG

lemma complete_sub_two (i j : Fin 4) :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)) i j = if i = j then 1 else -1 := by
  simp [completeLaplacian, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply]
  split_ifs <;> ring

lemma weight_of_external {x y r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    (ht : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
  ext i j
  rw [complete_sub_two]
  by_cases h : i = j
  · subst h
    have : r i ≠ 0 := (hr i).ne'
    simp [weight]
    field_simp
    ring
  · have hd := ht i j h
    have hi : r i ≠ 0 := (hr i).ne'
    have hj : r j ≠ 0 := (hr j).ne'
    simp [weight, h]
    rw [hd]
    field_simp
    ring

def formJ : Mat := fun _ _ => 1

lemma shifted_eq_twoI_sub_J :
    completeLaplacian - (2 : ℝ) • (1 : Mat) = (2 : ℝ) • (1 : Mat) - formJ := by
  ext i j
  simp [formJ, completeLaplacian, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply]
  split_ifs <;> ring

lemma twoI_sub_J_mul_formula :
    let M : Mat := (2 : ℝ) • (1 : Mat) - formJ
    let F : Mat := (1 / 2 : ℝ) • (1 : Mat) - (1 / 4 : ℝ) • formJ
    M * F = 1 ∧ F * M = 1 := by
  intro M F
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, F, formJ, Matrix.mul_apply, Matrix.one_apply,
        Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_four] <;> ring)

lemma desc_from_inv (k : Fin 4 → ℝ)
    {M : Mat} (hM : M = completeLaplacian - (2 : ℝ) • (1 : Mat))
    (h : dotProduct k (M⁻¹ *ᵥ k) = 0) :
    dotProduct k (M *ᵥ k) = 0 := by
  have hMF := twoI_sub_J_mul_formula
  have hform : ((1 / 2 : ℝ) • (1 : Mat) - (1 / 4 : ℝ) • formJ) * M = 1 := by
    rw [hM, shifted_eq_twoI_sub_J]
    exact hMF.2
  have hMinv : M⁻¹ = (1 / 2 : ℝ) • (1 : Mat) - (1 / 4 : ℝ) • formJ :=
    inv_eq_left_inv hform
  have hMquad :
      dotProduct k (M *ᵥ k) = 2 * dotProduct k k - (∑ i, k i) ^ 2 := by
    rw [hM, shifted_eq_twoI_sub_J]
    simp [dotProduct, mulVec, formJ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_four]
    ring
  have hIquad :
      dotProduct k (M⁻¹ *ᵥ k) =
        (1 / 2) * dotProduct k k - (1 / 4) * (∑ i, k i) ^ 2 := by
    rw [hMinv]
    simp [dotProduct, mulVec, formJ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_four]
    ring
  have : dotProduct k (M *ᵥ k) = 4 * dotProduct k (M⁻¹ *ᵥ k) := by
    rw [hMquad, hIquad]; ring
  linarith

lemma shifted_det_ne_zero :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)).det ≠ 0 := by
  have hMF := twoI_sub_J_mul_formula
  have h : ((2 : ℝ) • (1 : Mat) - formJ) *
      ((1 / 2 : ℝ) • (1 : Mat) - (1 / 4 : ℝ) • formJ) = 1 := hMF.1
  have hdet : ((2 : ℝ) • (1 : Mat) - formJ).det *
      ((1 / 2 : ℝ) • (1 : Mat) - (1 / 4 : ℝ) • formJ).det = 1 := by
    rw [← det_mul, h, det_one]
  rw [shifted_eq_twoI_sub_J]
  intro hz
  simp [hz] at hdet

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  constructor
  · intro hW
    have : degree (weight x y r) - laplacian (weight x y r) = weight x y r :=
      degree_sub_laplacian _
    simpa [this] using curvature_dot_inv hr hW
  · intro ht
    have hWeq : weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) :=
      weight_of_external hr ht
    have hdet : (weight x y r).det ≠ 0 := by
      rw [hWeq]; exact shifted_det_ne_zero
    have h1 : dotProduct (curvature r)
        ((completeLaplacian - (2 : ℝ) • (1 : Mat))⁻¹ *ᵥ curvature r) = 0 := by
      simpa [hWeq] using curvature_dot_inv hr hdet
    exact desc_from_inv (curvature r) rfl h1
