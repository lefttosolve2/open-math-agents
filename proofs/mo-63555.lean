import OMAStatements.S_mo_63555

namespace OMA.P_mo_63555

open Matrix Finset OMA.S_mo_63555

private lemma lower_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : lower M)
    {i j : Fin n} (hij : i < j) : M i j = 0 :=
  hM hij

private lemma isUnit_det_of_lower_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : lower M) (hpos : ∀ i, 0 < M i i) : IsUnit M.det := by
  have hdet : M.det = ∏ i : Fin n, M i i := Matrix.det_of_isLowerTriangular M hM
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')

private lemma lower_inv_and_diag {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : lower J) (hpos : ∀ i, 0 < J i i) :
    lower J⁻¹ ∧ ∀ i, J⁻¹ i i = (J i i)⁻¹ := by
  have hdet : IsUnit J.det := isUnit_det_of_lower_pos hJ hpos
  have hmul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hdet
  have hzero : ∀ (i_val : ℕ) (hi : i_val < n) (j : Fin n),
      (⟨i_val, hi⟩ : Fin n) < j → J⁻¹ ⟨i_val, hi⟩ j = 0 := by
    intro i_val
    induction i_val using Nat.strong_induction_on with
    | h i_val ih =>
      intro hi j hij
      let i : Fin n := ⟨i_val, hi⟩
      have hent := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hij.ne] at hent
      have hsplit : ∑ k : Fin n, J i k * J⁻¹ k j = J i i * J⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · have hkj : k < j := lt_trans hlt hij
            have h0 : J⁻¹ k j = 0 := ih k.val hlt k.isLt j hkj
            rw [h0, mul_zero]
          · rw [lower_eq_zero hJ hgt, zero_mul]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsplit] at hent
      exact (mul_eq_zero.mp hent).resolve_left (hpos i).ne'
  refine ⟨fun i j hij => hzero i.val i.isLt j hij, fun i => ?_⟩
  have hent := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hent
  have hsplit : ∑ k : Fin n, J i k * J⁻¹ k i = J i i * J⁻¹ i i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hzero k.val k.isLt i hlt, mul_zero]
      · rw [lower_eq_zero hJ hgt, zero_mul]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hsplit] at hent
  exact eq_inv_of_mul_eq_one_right hent

private lemma lower_mul_and_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : lower A) (hB : lower B) :
    lower (A * B) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  refine ⟨hA.mul hB, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [lower_eq_zero hB hlt, mul_zero]
    · rw [lower_eq_zero hA hgt, zero_mul]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private noncomputable def cSeq {n : ℕ} (d z : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then
    z ⟨k, hk⟩ * (1 - ∑ j ∈ (Finset.range k).attach,
      have : j.1 < k := Finset.mem_range.mp j.2
      (cSeq d z j.1) ^ 2) / d ⟨k, hk⟩
  else 0
termination_by k

private lemma cSeq_eq {n : ℕ} (d z : Fin n → ℝ) (i : Fin n) :
    cSeq d z i.val = z i * (1 - ∑ k ∈ Iio i, (cSeq d z k.val) ^ 2) / d i := by
  rw [cSeq, dif_pos i.isLt]
  congr 2
  congr 1
  rw [Finset.sum_attach (Finset.range i.val) (fun j => (cSeq d z j) ^ 2)]
  refine Finset.sum_bij (fun j hj => (⟨j, lt_trans (Finset.mem_range.mp hj) i.isLt⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hj))
  · intro j₁ _ j₂ _ h
    exact congrArg Fin.val h
  · intro k hk
    have hki : k < i := Finset.mem_Iio.mp hk
    refine ⟨k.val, Finset.mem_range.mpr hki, ?_⟩
    ext; rfl
  · intro j _; rfl

theorem solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLpos hJpos hEq
  dsimp only
  set z : Fin n → ℝ := J⁻¹ *ᵥ v
  set d : Fin n → ℝ := fun i => L i i / J i i
  set S : Matrix (Fin n) (Fin n) ℝ := L⁻¹ * D * (L⁻¹)ᵀ
  have hL_det : IsUnit L.det := isUnit_det_of_lower_pos hL hLpos
  have hJ_det : IsUnit J.det := isUnit_det_of_lower_pos hJ hJpos
  have hJinv : lower J⁻¹ ∧ ∀ i, J⁻¹ i i = (J i i)⁻¹ := lower_inv_and_diag hJ hJpos
  let T : Matrix (Fin n) (Fin n) ℝ := J⁻¹ * L
  have hT_info : lower T ∧ ∀ i, T i i = d i := by
    have hm := lower_mul_and_diag hJinv.1 hL
    refine ⟨hm.1, fun i => ?_⟩
    change (J⁻¹ * L) i i = L i i / J i i
    rw [hm.2 i, hJinv.2 i, div_eq_inv_mul]
  have hd_pos : ∀ i, 0 < d i := fun i => div_pos (hLpos i) (hJpos i)
  have hTTt : T * Tᵀ = 1 + vecMulVec z z := by
    have hmul : J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ = J⁻¹ * (J * Jᵀ + vecMulVec v v) * (J⁻¹)ᵀ := by
      rw [hEq]
    have hLhs : J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ = T * Tᵀ := by
      simp only [T, Matrix.transpose_mul, Matrix.mul_assoc]
    have hRhs : J⁻¹ * (J * Jᵀ + vecMulVec v v) * (J⁻¹)ᵀ = 1 + vecMulVec z z := by
      rw [Matrix.mul_add, Matrix.add_mul]
      have h1 : J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ = 1 := by
        calc J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ
            = (J⁻¹ * J) * (Jᵀ * (J⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 * (J⁻¹ * J)ᵀ := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hJ_det]
          _ = 1 := by rw [Matrix.nonsing_inv_mul J hJ_det, Matrix.transpose_one, Matrix.one_mul]
      have h2 : J⁻¹ * vecMulVec v v * (J⁻¹)ᵀ = vecMulVec z z := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply, z, Matrix.mulVec,
          dotProduct]
        calc ∑ k, (∑ l, J⁻¹ i l * (v l * v k)) * J⁻¹ j k
            = ∑ k, (∑ l, J⁻¹ i l * v l) * (v k * J⁻¹ j k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => by ring
          _ = (∑ l, J⁻¹ i l * v l) * (∑ k, J⁻¹ j k * v k) := by
                rw [← Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]
    rw [← hLhs, hmul, hRhs]
  let c : Fin n → ℝ := fun i => cSeq d z i.val
  have hc_rec : ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := fun i => cSeq_eq d z i
  -- Prove by strong induction on `j.val` that `T i j = z i * c j` for all `j < i`.
  have hT_off : ∀ (j_val : ℕ) (hj : j_val < n) (i : Fin n),
      (⟨j_val, hj⟩ : Fin n) < i → T i ⟨j_val, hj⟩ = z i * c ⟨j_val, hj⟩ := by
    intro j_val
    induction j_val using Nat.strong_induction_on with
    | h j_val ih =>
      intro hj i hji
      let j : Fin n := ⟨j_val, hj⟩
      have hent := congrFun (congrFun hTTt i) j
      rw [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_ne hji.ne', zero_add,
        vecMulVec_apply] at hent
      have hsum : ∑ k : Fin n, T i k * T j k =
          (∑ k ∈ Iio j, T i k * T j k) + T i j * T j j := by
        have hsub : (∑ k : Fin n, T i k * T j k) = ∑ k ∈ Iic j, T i k * T j k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hjk : j < k := lt_of_not_ge (by simpa [Finset.mem_Iic] using hk)
          rw [lower_eq_zero hT_info.1 hjk, mul_zero]
        rw [hsub]
        have hIic : Iic j = insert j (Iio j) := by
          ext k; simp [le_iff_eq_or_lt]
        rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
      have hsum_eq : ∑ k ∈ Iio j, T i k * T j k = z i * z j * ∑ k ∈ Iio j, c k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := Finset.mem_Iio.mp hk
        have hki : k < i := lt_trans hkj hji
        rw [ih k.val hkj k.isLt i hki, ih k.val hkj k.isLt j hkj]
        ring
      have hent' : (∑ k : Fin n, T i k * T j k) = z i * z j := by
        simpa [Matrix.transpose_apply] using hent
      rw [hsum, hsum_eq, hT_info.2 j] at hent'
      have hcd : c j * d j = z j * (1 - ∑ k ∈ Iio j, c k ^ 2) := by
        rw [hc_rec j, div_mul_cancel₀ _ (hd_pos j).ne']
      have hmul_d : T i j * d j = (z i * c j) * d j := by
        calc T i j * d j
            = z i * z j * (1 - ∑ k ∈ Iio j, c k ^ 2) := by linarith
          _ = z i * (z j * (1 - ∑ k ∈ Iio j, c k ^ 2)) := by ring
          _ = z i * (c j * d j) := by rw [← hcd]
          _ = (z i * c j) * d j := by ring
      exact mul_right_cancel₀ (hd_pos j).ne' hmul_d
  have happly : ∀ M : Matrix (Fin n) (Fin n) ℝ, applyUpdate d z c M = T * M := by
    intro M
    ext i j
    unfold applyUpdate
    rw [Matrix.mul_apply]
    have hsub : ∑ k : Fin n, T i k * M k j = ∑ k ∈ Iic i, T i k * M k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hik : i < k := lt_of_not_ge (by simpa [Finset.mem_Iic] using hk)
      rw [lower_eq_zero hT_info.1 hik, zero_mul]
    rw [hsub]
    have hIic : Iic i = insert i (Iio i) := by
      ext k; simp [le_iff_eq_or_lt]
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, hT_info.2 i]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k < i := Finset.mem_Iio.mp hk
    rw [hT_off k.val k.isLt i hki]
    ring
  refine ⟨c, hc_rec, ?_⟩
  have htr : ∀ A B : Matrix (Fin n) (Fin n) ℝ, (A * (A * B)ᵀ)ᵀ = A * B * Aᵀ := fun A B => by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [happly, happly, htr]
  have hTL : T * L⁻¹ = J⁻¹ := by
    dsimp only [T]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det, Matrix.mul_one]
  calc J⁻¹ * D * (J⁻¹)ᵀ
      = (T * L⁻¹) * D * (T * L⁻¹)ᵀ := by rw [hTL]
    _ = T * (L⁻¹ * D * (L⁻¹)ᵀ) * Tᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = T * S * Tᵀ := rfl

end OMA.P_mo_63555

theorem OMA.solution : type_of% @OMA.S_mo_63555.main :=
  OMA.P_mo_63555.solution
