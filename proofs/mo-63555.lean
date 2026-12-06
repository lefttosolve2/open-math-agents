import OMAStatements.S_mo_63555
import Mathlib

open Matrix Finset

namespace OMA.P63555

theorem rowsplit {n : ℕ} (a β : Fin n → ℝ) (δ : ℝ) (j : Fin n) :
    ∑ k, a k * ((if k < j then β k else 0) + (if k = j then δ else 0)) =
      ∑ k ∈ Iio j, a k * β k + a j * δ := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), ← Finset.sum_filter]
  congr 2
  ext k; simp

theorem lower_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.BlockTriangular
    (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)) {i k : Fin n} (h : i < k) : M i k = 0 :=
  hM (by simpa using h)

theorem exists_rec {n : ℕ} (z d : Fin n → ℝ) : ∀ m : ℕ, ∃ c : Fin n → ℝ, ∀ i : Fin n, i.val < m →
    c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := by
  intro m
  induction m with
  | zero => exact ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hm : m < n
    · let i0 : Fin n := ⟨m, hm⟩
      refine ⟨Function.update c i0 (z i0 * (1 - ∑ k ∈ Iio i0, c k ^ 2) / d i0), ?_⟩
      have hsum : ∀ i : Fin n, i.val ≤ m → ∑ k ∈ Iio i, Function.update c i0
          (z i0 * (1 - ∑ k ∈ Iio i0, c k ^ 2) / d i0) k ^ 2 = ∑ k ∈ Iio i, c k ^ 2 := by
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        have hk1 : k < i := Finset.mem_Iio.mp hk
        have hk' : k.val < m := lt_of_lt_of_le hk1 hi
        rw [Function.update_of_ne]
        intro h; rw [h] at hk'; exact lt_irrefl _ hk'
      intro i hi
      by_cases him : i.val = m
      · have : i = i0 := Fin.ext him
        subst this
        rw [Function.update_self, hsum _ le_rfl]
      · have hi' : i.val < m := by omega
        rw [Function.update_of_ne (fun h => him (by rw [h])), hsum _ hi'.le]
        exact hc i hi'
    · exact ⟨c, fun i hi => hc i (by omega)⟩

end OMA.P63555

open OMA.P63555 in
theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLd hJd hLL z d S
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (hLd i).ne').isUnit
  have hJdet : IsUnit J.det := by
    rw [Matrix.det_of_isLowerTriangular J hJ]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (hJd i).ne').isUnit
  let _ := J.invertibleOfIsUnitDet hJdet
  have hLL1 : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hJJ1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJdet
  have hJ1J : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJdet
  set M := J⁻¹ * L with hMdef
  have hMl : M.BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) :=
    (Matrix.blockTriangular_inv_of_blockTriangular hJ).mul hL
  have hJM : J * M = L := by rw [hMdef, ← Matrix.mul_assoc, hJJ1, Matrix.one_mul]
  have hdiag : ∀ i, M i i = d i := by
    intro i
    have h := congrFun (congrFun hJM i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
    · show M i i = L i i / J i i
      rw [← h]; field_simp [(hJd i).ne']
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [lower_entry M hMl hk, mul_zero]
      · rw [lower_entry J hJ hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdpos : ∀ i, d i ≠ 0 := fun i => (div_pos (hLd i) (hJd i)).ne'
  have hMM : M * Mᵀ = 1 + vecMulVec z z := by
    have e1 : M * Mᵀ = J⁻¹ * (L * Lᵀ) * J⁻¹ᵀ := by
      rw [hMdef, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e1, hLL, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [← Matrix.mul_assoc, hJ1J, Matrix.one_mul, ← Matrix.transpose_mul, hJ1J,
        Matrix.transpose_one]
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
  have hoff : ∀ i j, i ≠ j → ∑ k, M i k * M j k = z i * z j := by
    intro i j hij
    have h := congrFun (congrFun hMM i) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply] at h
    rw [h, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, vecMulVec_apply]
  obtain ⟨c, hc⟩ := exists_rec z d n
  have hc' : ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := fun i => hc i i.isLt
  -- main claim
  have hA : ∀ j : Fin n, ∀ i, j < i → M i j = z i * c j := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      intro i hji
      have hrow : ∀ k, M j k = (if k < j then z j * c k else 0) + (if k = j then d j else 0) := by
        intro k
        rcases lt_trichotomy k j with hk | hk | hk
        · rw [if_pos hk, if_neg hk.ne, add_zero]; exact ih k hk j hk
        · subst hk; simp [hdiag]
        · rw [if_neg (not_lt.mpr hk.le), if_neg hk.ne', add_zero]
          exact lower_entry M hMl hk
      have h := hoff i j hji.ne'
      simp_rw [hrow] at h
      rw [rowsplit] at h
      have hs : ∑ k ∈ Iio j, M i k * (z j * c k) = z i * z j * ∑ k ∈ Iio j, c k ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih k (Finset.mem_Iio.mp hk) i ((Finset.mem_Iio.mp hk).trans hji)]
        ring
      rw [hs] at h
      have hcj := hc' j
      have hdj := hdpos j
      have key : M i j * d j = z i * c j * d j := by
        rw [hcj]; field_simp; linear_combination h
      exact mul_right_cancel₀ hdj key
  -- the update is left multiplication by M
  have hU : ∀ X : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_63555.applyUpdate d z c X = M * X := by
    intro X
    ext i j
    have hrowi : ∀ k, M i k = (if k < i then z i * c k else 0) + (if k = i then d i else 0) := by
      intro k
      rcases lt_trichotomy k i with hk | hk | hk
      · rw [if_pos hk, if_neg hk.ne, add_zero]; exact hA k i hk
      · subst hk; simp [hdiag]
      · rw [if_neg (not_lt.mpr hk.le), if_neg hk.ne', add_zero]
        exact lower_entry M hMl hk
    rw [Matrix.mul_apply]
    simp_rw [hrowi, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), ← Finset.sum_filter]
    simp only [OMA.S_mo_63555.applyUpdate]
    have hf : Finset.univ.filter (fun k => k < i) = Iio i := by ext k; simp
    rw [hf, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨c, hc', ?_⟩
  rw [hU, hU]
  show J⁻¹ * D * J⁻¹ᵀ = (M * (M * (L⁻¹ * D * L⁻¹ᵀ))ᵀ)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMdef, Matrix.transpose_mul]
  calc J⁻¹ * D * J⁻¹ᵀ = J⁻¹ * (L * L⁻¹) * D * (L * L⁻¹)ᵀ * J⁻¹ᵀ := by
        rw [hLL1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
    _ = J⁻¹ * L * (L⁻¹ * D * L⁻¹ᵀ) * (Lᵀ * J⁻¹ᵀ) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
