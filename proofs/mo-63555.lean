import OMAStatements.S_mo_63555
import Mathlib

namespace OMA.X_mo_63555

open OMA.S_mo_63555 Matrix Finset

variable {n : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma upper_zero {A : Sq n} (hA : lower A) {i j : Fin n} (hij : i < j) : A i j = 0 := hA hij

lemma lower_diag_mul {A B : Sq n} (hA : lower A) (hB : lower B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [upper_zero hB hk, mul_zero]
    · rw [upper_zero hA hk, zero_mul]
  · simp

lemma lower_unit_det {A : Sq n} (hA : lower A) (hd : ∀ i, 0 < A i i) : IsUnit A.det := by
  rw [Matrix.det_of_isLowerTriangular A hA]
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne')).isUnit

lemma lower_inv {A : Sq n} (hA : lower A) (hunit : IsUnit A.det) : lower A⁻¹ := by
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hunit
  exact Matrix.blockTriangular_inv_of_blockTriangular hA

lemma lower_inv_diag {A : Sq n} (hA : lower A) (hunit : IsUnit A.det)
    (hd : ∀ i, 0 < A i i) (i : Fin n) : A⁻¹ i i = (A i i)⁻¹ := by
  have he := lower_diag_mul (lower_inv hA hunit) hA i
  rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_apply_eq] at he
  calc
    A⁻¹ i i = 1 / A i i := (eq_div_iff (hd i).ne').mpr he.symm
    _ = _ := one_div _

noncomputable def correction (d z : Fin n → ℝ) : Fin n → ℝ :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop))
    (fun i rec => z i * (1 - ∑ k : {k : Fin n // k < i}, (rec k.1 k.2) ^ 2) / d i)

lemma correction_eq (d z : Fin n → ℝ) (i : Fin n) :
    correction d z i = z i * (1 - ∑ k ∈ Iio i, correction d z k ^ 2) / d i := by
  have hs : (∑ k : {k : Fin n // k < i}, correction d z k.1 ^ 2) =
      ∑ k ∈ Iio i, correction d z k ^ 2 :=
    (Finset.sum_subtype (Iio i) (fun x => mem_Iio) (fun k : Fin n => correction d z k ^ 2)).symm
  conv_lhs => rw [correction, WellFounded.fix_eq]
  change z i * (1 - ∑ k : {k : Fin n // k < i}, correction d z k.1 ^ 2) / d i = _
  rw [hs]

lemma lower_row_sum {A : Sq n} (hA : lower A) (i : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n, A i k * f k) = A i i * f i + ∑ k ∈ Iio i, A i k * f k := by
  rw [← sum_insert (f := fun k => A i k * f k) (show i ∉ Iio i from by simp)]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  have hlt : i < k := by
    by_contra! hle
    have hne : k ≠ i := fun he => hk (mem_insert.mpr (Or.inl he))
    exact hk (mem_insert.mpr (Or.inr (mem_Iio.mpr (lt_of_le_of_ne hle hne))))
  rw [upper_zero hA hlt, zero_mul]

lemma gram_entry {A : Sq n} {z : Fin n → ℝ} (hA : lower A)
    (hGram : A * Aᵀ = 1 + vecMulVec z z) {i j : Fin n} (hij : j < i) :
    A i j * A j j + ∑ k ∈ Iio j, A i k * A j k = z i * z j := by
  have h := congr_fun₂ hGram i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hij.ne',
    zero_add, vecMulVec_apply] at h
  have hs : (∑ k : Fin n, A i k * A j k) = A i j * A j j + ∑ k ∈ Iio j, A i k * A j k := by
    rw [← sum_insert (f := fun k => A i k * A j k) (show j ∉ Iio j from by simp)]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hlt : j < k := by
      by_contra! hle
      have hne : k ≠ j := fun he => hk (mem_insert.mpr (Or.inl he))
      exact hk (mem_insert.mpr (Or.inr (mem_Iio.mpr (lt_of_le_of_ne hle hne))))
    rw [upper_zero hA hlt, mul_zero]
  rwa [hs] at h

lemma correction_entries {A : Sq n} {z d : Fin n → ℝ} (hA : lower A)
    (hd : ∀ i, A i i = d i) (hdn : ∀ i, d i ≠ 0)
    (hGram : A * Aᵀ = 1 + vecMulVec z z) :
    ∀ j i : Fin n, j < i → A i j = z i * correction d z j := by
  intro j
  have hw : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  refine hw.induction (C := fun j => ∀ i : Fin n, j < i → A i j = z i * correction d z j) j ?_
  intro j ih i hij
  have h := gram_entry hA hGram hij
  rw [hd] at h
  have hs : (∑ k ∈ Iio j, A i k * A j k) =
      z i * z j * ∑ k ∈ Iio j, correction d z k ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkj := mem_Iio.mp hk
    rw [ih k hkj i (hkj.trans hij), ih k hkj j hkj]
    ring
  rw [correction_eq d z j, ← mul_div_assoc]
  apply (eq_div_iff (hdn j)).mpr
  rw [hs] at h
  linear_combination h

lemma update_mul {A : Sq n} {z d c : Fin n → ℝ}
    (hA : lower A) (hd : ∀ i, A i i = d i)
    (hc : ∀ j i : Fin n, j < i → A i j = z i * c j) (M : Sq n) :
    A * M = applyUpdate d z c M := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, A i k * M k j) = d i * M i j + z i * ∑ k ∈ Iio i, c k * M k j
  rw [lower_row_sum hA i (fun k => M k j), hd, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [hc k i (mem_Iio.mp hk), mul_assoc]

lemma gram_transform {L J : Sq n} (v : Fin n → ℝ) (hJ : IsUnit J.det)
    (h : L * Lᵀ = J * Jᵀ + vecMulVec v v) :
    (J⁻¹ * L) * (J⁻¹ * L)ᵀ = 1 + vecMulVec (J⁻¹ *ᵥ v) (J⁻¹ *ᵥ v) := by
  have hdiag : J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ = 1 := by
    calc
      _ = (J⁻¹ * J) * (J⁻¹ * J)ᵀ := by simp only [transpose_mul, mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hJ, transpose_one, mul_one]
  calc
    (J⁻¹ * L) * (J⁻¹ * L)ᵀ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by
      simp only [transpose_mul, mul_assoc]
    _ = J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ + J⁻¹ * vecMulVec v v * (J⁻¹)ᵀ := by
      rw [h, mul_add, add_mul]
    _ = _ := by
      rw [hdiag, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, transpose_transpose]

end OMA.X_mo_63555

open OMA.S_mo_63555 OMA.X_mo_63555 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLd hJd h
  let z := J⁻¹ *ᵥ v
  let d : Fin n → ℝ := fun i => L i i / J i i
  let S := L⁻¹ * D * (L⁻¹)ᵀ
  let A := J⁻¹ * L
  change ∃ c : Fin n → ℝ, (∀ i, c i = z i * (1 - ∑ k ∈ Finset.Iio i, c k ^ 2) / d i) ∧
    J⁻¹ * D * (J⁻¹)ᵀ = (applyUpdate d z c (applyUpdate d z c S)ᵀ)ᵀ
  have hJu := lower_unit_det hJ hJd
  have hLu := lower_unit_det hL hLd
  have hJinv := lower_inv hJ hJu
  have hA : lower A := Matrix.BlockTriangular.mul hJinv hL
  have hd (i : Fin n) : A i i = d i := by
    unfold A d
    rw [lower_diag_mul hJinv hL, lower_inv_diag hJ hJu hJd, div_eq_mul_inv, mul_comm]
  have hdne (i : Fin n) : d i ≠ 0 := (div_pos (hLd i) (hJd i)).ne'
  have hgram : A * Aᵀ = 1 + vecMulVec z z := gram_transform v hJu h
  refine ⟨correction d z, correction_eq d z, ?_⟩
  have hu (M : Sq n) := update_mul hA hd (correction_entries hA hd hdne hgram) M
  rw [← hu, ← hu, transpose_mul, transpose_transpose]
  have hm : A * L⁻¹ = J⁻¹ := by
    unfold A
    rw [mul_assoc, Matrix.mul_nonsing_inv _ hLu, mul_one]
  unfold S
  rw [← mul_assoc A, ← mul_assoc A, hm, mul_assoc (J⁻¹ * D), ← transpose_mul, hm]
