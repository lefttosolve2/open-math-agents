import OMAStatements.S_mo_63555
import Mathlib

/-!
# Cholesky rank-1 downdate extension

Proof of `OMA.S_mo_63555.main`.

Let `B := J⁻¹ * L`. From `L * Lᵀ = J * Jᵀ + v vᵀ` and `z := J⁻¹ *ᵥ v`, we obtain
`B * Bᵀ = 1 + vecMulVec z z`. Since `L` and `J` are lower triangular with positive diagonal
entries, `B` is lower triangular with diagonal `d i = L i i / J i i`. Strong induction on the
column index `j < i` proves `B i j = z i * c j`, where `c` satisfies the recurrence
`c j = z j * (1 - ∑ k < j, c k ^ 2) / d j`. Consequently `applyUpdate d z c M = B * M` for
every matrix `M`, and `(B * (B * S)ᵀ)ᵀ = B * S * Bᵀ = J⁻¹ * D * (J⁻¹)ᵀ`.
-/

namespace OMA.P_mo_63555

open Matrix Finset

private noncomputable def cNat {n : ℕ} (d z : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then
    z ⟨j, hj⟩ * (1 - ∑ k ∈ Finset.range j,
      if hk : k < j then cNat d z k ^ 2 else 0) / d ⟨j, hj⟩
  else 0
termination_by j
decreasing_by exact hk

private lemma cNat_eq {n : ℕ} (d z : Fin n → ℝ) (j : Fin n) :
    cNat d z j.1 = z j * (1 - ∑ k ∈ Finset.Iio j, cNat d z k.1 ^ 2) / d j := by
  rw [cNat]
  simp only [j.2, ↓reduceDIte, Fin.eta]
  congr 3
  refine (Finset.sum_bij (fun (k : Fin n) _ => k.1)
    (fun (k : Fin n) hk => by
      have hkj : k < j := Finset.mem_Iio.mp hk
      exact Finset.mem_range.mpr hkj)
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, (Finset.mem_range.mp hk).trans j.2⟩,
      Finset.mem_Iio.mpr (Finset.mem_range.mp hk), rfl⟩)
    fun k hk => ?_).symm
  have hkj : k < j := Finset.mem_Iio.mp hk
  have hlt : (k : ℕ) < (j : ℕ) := hkj
  simp [hlt]

private lemma inv_diag_of_lower {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : OMA.S_mo_63555.lower J) (hJinv : OMA.S_mo_63555.lower J⁻¹)
    (hJunit : IsUnit J.det) (i : Fin n) :
    J⁻¹ i i = (J i i)⁻¹ := by
  have hmul : (J⁻¹ * J) i i = (1 : Matrix (Fin n) (Fin n) ℝ) i i := by
    rw [Matrix.nonsing_inv_mul J hJunit]
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
  have hsum : ∑ k : Fin n, J⁻¹ i k * J k i = J⁻¹ i i * J i i := by
    refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hk0 : J k i = 0 := hJ hlt
      simp [hk0]
    · have hik0 : J⁻¹ i k = 0 := hJinv hgt
      simp [hik0]
  rw [hsum] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

private lemma prod_diag_of_lower {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : OMA.S_mo_63555.lower A) (hB : OMA.S_mo_63555.lower B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · have hk0 : B k i = 0 := hB hlt
    simp [hk0]
  · have hik0 : A i k = 0 := hA hgt
    simp [hik0]

end OMA.P_mo_63555

open Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLdiag hJdiag hLLT z d S
  have hLdet : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLdiag i).ne'
  have hJdet : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J hJ]
    exact (Finset.prod_pos fun i _ => hJdiag i).ne'
  have hLunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hLdet
  have hJunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJdet
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hLunit
  let _ : Invertible J := Matrix.invertibleOfIsUnitDet J hJunit
  have hJinv_lower : OMA.S_mo_63555.lower J⁻¹ :=
    Matrix.blockTriangular_inv_of_blockTriangular hJ
  let B : Matrix (Fin n) (Fin n) ℝ := J⁻¹ * L
  have hB_lower : OMA.S_mo_63555.lower B := hJinv_lower.mul hL
  have hB_diag : ∀ i : Fin n, B i i = d i := by
    intro i
    dsimp [B]
    rw [OMA.P_mo_63555.prod_diag_of_lower hJinv_lower hL i,
      OMA.P_mo_63555.inv_diag_of_lower hJ hJinv_lower hJunit i]
    dsimp [d]
    rw [div_eq_inv_mul]
  have hJz : J *ᵥ z = v := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJunit, Matrix.one_mulVec]
  have hvv : Matrix.vecMulVec v v = J * Matrix.vecMulVec z z * Jᵀ := by
    ext i j
    rw [Matrix.vecMulVec_apply, ← hJz]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hJJt_eq : J * (1 + Matrix.vecMulVec z z) * Jᵀ = L * Lᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← hvv, hLLT]
  have hJinv_t : Jᵀ * (J⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hJunit, Matrix.transpose_one]
  have hBBt : B * Bᵀ = 1 + Matrix.vecMulVec z z := by
    calc
      B * Bᵀ = (J⁻¹ * L) * (Lᵀ * (J⁻¹)ᵀ) := by
        dsimp [B]; rw [Matrix.transpose_mul]
      _ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (J * (1 + Matrix.vecMulVec z z) * Jᵀ) * (J⁻¹)ᵀ := by rw [hJJt_eq]
      _ = (J⁻¹ * J) * (1 + Matrix.vecMulVec z z) * (Jᵀ * (J⁻¹)ᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = 1 + Matrix.vecMulVec z z := by
        rw [Matrix.nonsing_inv_mul J hJunit, hJinv_t, Matrix.one_mul, Matrix.mul_one]
  let c : Fin n → ℝ := fun i => OMA.P_mo_63555.cNat d z i.1
  have hc_rec : ∀ i : Fin n, c i = z i * (1 - ∑ k ∈ Finset.Iio i, c k ^ 2) / d i :=
    fun i => OMA.P_mo_63555.cNat_eq d z i
  have hB_off : ∀ (j : ℕ) (hj : j < n) (i : Fin n), ⟨j, hj⟩ < i →
      B i ⟨j, hj⟩ = z i * c ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj i hij
      let j₀ : Fin n := ⟨j, hj⟩
      change B i j₀ = z i * c j₀
      have h_entry := congrFun (congrFun hBBt i) j₀
      have hrhs : (1 + Matrix.vecMulVec z z) i j₀ = z i * z j₀ := by
        have hne : i ≠ j₀ := hij.ne'
        simp [Matrix.one_apply_ne hne, Matrix.vecMulVec_apply]
      have hsplit : (B * Bᵀ) i j₀ =
          B i j₀ * B j₀ j₀ + ∑ k ∈ Finset.Iio j₀, B i k * B j₀ k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        congr 1
        refine (Finset.sum_subset (fun k hk => Finset.mem_erase.mpr
          ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ k⟩) fun k hk hkn => ?_).symm
        have hgt : j₀ < k := lt_of_le_of_ne
          (not_lt.mp (fun h => hkn (Finset.mem_Iio.mpr h)))
          (Ne.symm (Finset.mem_erase.mp hk).1)
        have h0 : B j₀ k = 0 := hB_lower hgt
        simp [h0]
      rw [hsplit, hrhs] at h_entry
      have hsum_ih : ∑ k ∈ Finset.Iio j₀, B i k * B j₀ k =
          (z i * z j₀) * ∑ k ∈ Finset.Iio j₀, c k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j₀ := Finset.mem_Iio.mp hk
        have hki : k < i := hkj.trans hij
        have hk_lt : k.1 < j := hkj
        have hBik : B i k = z i * c k := ih k.1 hk_lt k.2 i hki
        have hBjk : B j₀ k = z j₀ * c k := ih k.1 hk_lt k.2 j₀ hkj
        rw [hBik, hBjk]
        ring
      rw [hsum_ih, hB_diag j₀] at h_entry
      have hdj_pos : 0 < d j₀ := div_pos (hLdiag j₀) (hJdiag j₀)
      have hmul_d : B i j₀ * d j₀ = z i * (z j₀ * (1 - ∑ k ∈ Finset.Iio j₀, c k ^ 2)) := by
        linarith
      have hdiv : B i j₀ = z i * (z j₀ * (1 - ∑ k ∈ Finset.Iio j₀, c k ^ 2)) / d j₀ :=
        eq_div_of_mul_eq hdj_pos.ne' hmul_d
      rw [hdiv, hc_rec j₀, mul_div_assoc]
  have happly_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      OMA.S_mo_63555.applyUpdate d z c M = B * M := by
    intro M
    ext i j
    have hsplit : (B * M) i j = B i i * M i j + ∑ k ∈ Finset.Iio i, B i k * M k j := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine (Finset.sum_subset (fun k hk => Finset.mem_erase.mpr
        ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ k⟩) fun k hk hkn => ?_).symm
      have hgt : i < k := lt_of_le_of_ne
        (not_lt.mp (fun h => hkn (Finset.mem_Iio.mpr h)))
        (Ne.symm (Finset.mem_erase.mp hk).1)
      have h0 : B i k = 0 := hB_lower hgt
      simp [h0]
    rw [hsplit, hB_diag i]
    have hsum_k : ∑ k ∈ Finset.Iio i, B i k * M k j =
        z i * ∑ k ∈ Finset.Iio i, c k * M k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k < i := Finset.mem_Iio.mp hk
      have hBik : B i k = z i * c k := hB_off k.1 k.2 i hki
      rw [hBik, mul_assoc]
    rw [hsum_k]
    rfl
  refine ⟨c, hc_rec, ?_⟩
  rw [happly_eq, happly_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hLt_inv : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hLunit, Matrix.transpose_one]
  calc
    J⁻¹ * D * (J⁻¹)ᵀ = J⁻¹ * (1 * D * 1) * (J⁻¹)ᵀ := by simp only [Matrix.one_mul, Matrix.mul_one]
    _ = J⁻¹ * ((L * L⁻¹) * D * ((L⁻¹)ᵀ * Lᵀ)) * (J⁻¹)ᵀ := by
      rw [Matrix.mul_nonsing_inv L hLunit, hLt_inv]
    _ = (J⁻¹ * L) * (L⁻¹ * D * (L⁻¹)ᵀ) * (Lᵀ * (J⁻¹)ᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = (B * S) * Bᵀ := by
      dsimp [B, S]
      rw [Matrix.transpose_mul]
