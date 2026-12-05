import OMAStatements.S_mo_63555
import Mathlib

open Matrix Finset

namespace OMA.Sol63555

/-- The recurrence for `c` has a solution (well-founded recursion on `Fin n`). -/
theorem exists_c {n : ℕ} (z d : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := by
  refine ⟨WellFounded.fix (r := (· < ·)) wellFounded_lt
    (fun i rec => z i * (1 - ∑ k ∈ (Iio i).attach, rec k.1 (mem_Iio.mp k.2) ^ 2) / d i),
    fun i => ?_⟩
  conv_lhs => rw [WellFounded.fix_eq]
  rw [Finset.sum_attach (Iio i) (fun k => (WellFounded.fix (r := (· < ·)) wellFounded_lt
    (fun i rec => z i * (1 - ∑ k ∈ (Iio i).attach, rec k.1 (mem_Iio.mp k.2) ^ 2) / d i) k) ^ 2)]

/-- Column-by-column Cholesky: the strictly lower part of `M` is `z i * c k`. -/
theorem key {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z d c : Fin n → ℝ)
    (hlow : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i = d i) (hd0 : ∀ i, d i ≠ 0)
    (hMM : ∀ i k, k < i → ∑ j, M i j * M k j = z i * z k)
    (hc : ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i) :
    ∀ k i, k < i → M i k = z i * c k := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro i hki
    have h1 := hMM i k hki
    have h2 : ∑ j, M i j * M k j = ∑ j ∈ Iic k, M i j * M k j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hkj : k < j := by
        rw [Finset.mem_Iic] at hj
        exact not_le.mp hj
      rw [hlow k j hkj, mul_zero]
    have h3 : ∑ j ∈ Iio k, M i j * M k j = z i * z k * ∑ j ∈ Iio k, c j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_Iio.mp hj
      rw [ih j hjk i (hjk.trans hki), ih j hjk k hjk]
      ring
    rw [h2, ← Finset.Iio_insert, Finset.sum_insert (by simp), h3, hd k] at h1
    rw [hc k]
    have hdk := hd0 k
    field_simp
    linarith

end OMA.Sol63555

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLpos hJpos hEq z d S
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hLpos i).ne'))
  have hJdet : IsUnit J.det := by
    rw [Matrix.det_of_isLowerTriangular J hJ]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hJpos i).ne'))
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = J⁻¹ * L := ⟨_, rfl⟩
  have hJM : J * M = L := by
    rw [hM, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJdet, Matrix.one_mul]
  have hJinv_low : J⁻¹.BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) := by
    haveI := Matrix.invertibleOfIsUnitDet J hJdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hJ
  have hMlow : M.BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) := by
    rw [hM]
    exact Matrix.BlockTriangular.mul hJinv_low hL
  have hlow : ∀ i j, i < j → M i j = 0 :=
    fun i j hij => hMlow (OrderDual.toDual_lt_toDual.mpr hij)
  have hJlow : ∀ i j, i < j → J i j = 0 :=
    fun i j hij => hJ (OrderDual.toDual_lt_toDual.mpr hij)
  have hdiag : ∀ i, M i i = d i := by
    intro i
    have h := congrFun (congrFun hJM i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
    · show M i i = L i i / J i i
      rw [← h]
      have := (hJpos i).ne'
      field_simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hlow k i hlt, mul_zero]
      · rw [hJlow i k hgt, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hd0 : ∀ i, d i ≠ 0 := fun i => (div_pos (hLpos i) (hJpos i)).ne'
  have hMM : M * Mᵀ = 1 + vecMulVec z z := by
    have h1 : M * Mᵀ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by
      rw [hM, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hEq, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJdet, Matrix.one_mul,
        ← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hJdet, Matrix.transpose_one]
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  have hMM' : ∀ i k, k < i → ∑ j, M i j * M k j = z i * z k := by
    intro i k hki
    have h := congrFun (congrFun hMM i) k
    simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, hki.ne'] using h
  obtain ⟨c, hc⟩ := OMA.Sol63555.exists_c z d
  have hkey := OMA.Sol63555.key M z d c hlow hdiag hd0 hMM' hc
  have hupd : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      OMA.S_mo_63555.applyUpdate d z c X = M * X := by
    intro X
    ext i j
    simp only [OMA.S_mo_63555.applyUpdate, Matrix.mul_apply]
    have h2 : ∑ k, M i k * X k j = ∑ k ∈ Iic i, M i k * X k j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hik : i < k := by
        rw [Finset.mem_Iic] at hk
        exact not_le.mp hk
      rw [hlow i k hik, zero_mul]
    rw [h2, ← Finset.Iio_insert, Finset.sum_insert (by simp), hdiag i, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hkey k i (Finset.mem_Iio.mp hk)]
    ring
  refine ⟨c, hc, ?_⟩
  rw [hupd, hupd, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hLL : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLL' : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLL, Matrix.transpose_one]
  show J⁻¹ * D * (J⁻¹)ᵀ = M * (L⁻¹ * D * (L⁻¹)ᵀ) * Mᵀ
  rw [hM, Matrix.transpose_mul]
  calc J⁻¹ * D * (J⁻¹)ᵀ
      = J⁻¹ * (L * L⁻¹) * D * ((L⁻¹)ᵀ * Lᵀ) * (J⁻¹)ᵀ := by
        rw [hLL, hLL', Matrix.mul_one, Matrix.mul_one]
    _ = J⁻¹ * L * (L⁻¹ * D * (L⁻¹)ᵀ) * (Lᵀ * (J⁻¹)ᵀ) := by
        simp only [Matrix.mul_assoc]
