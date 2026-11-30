import OMAStatements.S_mo_63555

open Matrix Finset OMA.S_mo_63555

private theorem sumLower {n : ℕ} (j : Fin n) (f : Fin n → ℝ)
    (hf : ∀ k, j < k → f k = 0) :
    (∑ k, f k) = f j + ∑ k ∈ Iio j, f k := by
  rw [← sum_insert ((by simp : j ∉ Iio j))]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  apply hf
  exact lt_of_not_ge fun h =>
    hk (by simpa using h)

private noncomputable def runningSum {n : ℕ} (z d : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    if h : j < n then
      let i : Fin n := ⟨j, h⟩
      runningSum z d j + (z i * (1 - runningSum z d j) / d i) ^ 2
    else runningSum z d j

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  classical
  intro n L J D v hL hJ hLd hJd hh z d S
  have hLdet : IsUnit L.det := by
    rw [det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLd i).ne'.isUnit
  have hJdet : IsUnit J.det := by
    rw [det_of_isLowerTriangular J hJ]
    exact (Finset.prod_pos fun i _ => hJd i).ne'.isUnit
  letI : Invertible J := J.invertibleOfIsUnitDet hJdet
  let T := J⁻¹ * L
  have hT : lower T := (blockTriangular_inv_of_blockTriangular hJ).mul hL
  have hz : J * T = L := J.mul_nonsing_inv_cancel_left L hJdet
  have hd (j : Fin n) : T j j = d j := by
    have hentry := congrFun (congrFun hz j) j
    rw [Matrix.mul_apply, sumLower j _ (fun k hk => by rw [hJ hk, zero_mul])] at hentry
    have hzero : (∑ k ∈ Iio j, J j k * T k j) = 0 :=
      sum_eq_zero fun k hk => by rw [hT (i := k) (j := j) (show k < j from mem_Iio.mp hk), mul_zero]
    rw [hzero, add_zero] at hentry
    apply (eq_div_iff (hJd j).ne').mpr
    linarith only [hentry]
  have hGram : T * Tᵀ = 1 + vecMulVec z z := by
    have h1 : J⁻¹ * J = 1 := J.nonsing_inv_mul hJdet
    have h2 : Jᵀ * (J⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    calc
      T * Tᵀ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by simp [T, transpose_mul, Matrix.mul_assoc]
      _ = 1 + vecMulVec z z := by
        rw [hh, mul_add, add_mul, ← Matrix.mul_assoc J⁻¹ J Jᵀ, h1, one_mul,
          h2, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  let running := runningSum z d
  let a (i : Fin n) : ℝ := z i * (1 - running i.val) / d i
  have hp (j : ℕ) (hj : j < n) :
      running j = ∑ k ∈ Iio (⟨j,hj⟩ : Fin n), a k ^ 2 := by
    induction j with
    | zero =>
      change 0 = _
      symm
      apply sum_eq_zero
      intro k hk
      have H : k < (⟨0,hj⟩ : Fin n) := mem_Iio.mp hk
      exact (Nat.not_lt_zero k.val H).elim
    | succ j ih =>
      have hlt : j < n := by omega
      rw [show running (j + 1) = running j + a ⟨j,hlt⟩ ^ 2 by simp [running, runningSum, a, hlt]]
      rw [ih hlt]
      have hs : Iio (⟨j + 1,hj⟩ : Fin n) = insert ⟨j,hlt⟩ (Iio ⟨j,hlt⟩) := by
        ext i
        simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]
        omega
      rw [hs, sum_insert ((by simp : (⟨j,hlt⟩ : Fin n) ∉ Iio ⟨j,hlt⟩)), add_comm]
  have hrec (j : Fin n) : a j = z j * (1 - ∑ k ∈ Iio j, a k ^ 2) / d j := by
    exact congrArg (fun x => z j * (1 - x) / d j) (hp j.val j.isLt)
  have hbelow (j i : Fin n) (hij : j < i) : T i j = z i * a j := by
    induction j using WellFoundedLT.induction generalizing i with
    | ind j ih =>
      have he := congrFun (congrFun hGram i) j
      rw [Matrix.mul_apply, sumLower j _ (fun k hk => by rw [transpose_apply, hT hk, mul_zero]),
        Matrix.add_apply, Matrix.one_apply_ne hij.ne', zero_add, Matrix.vecMulVec_apply] at he
      simp only [transpose_apply] at he
      rw [hd j] at he
      have heq : (∑ k ∈ Iio j, T i k * T j k) = z i * z j * ∑ k ∈ Iio j, a k ^ 2 := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        have hkj := mem_Iio.mp hk
        rw [ih k hkj i (hkj.trans hij), ih k hkj j hkj]
        ring
      rw [heq] at he
      rw [hrec, ← mul_div_assoc]
      apply (eq_div_iff (div_pos (hLd j) (hJd j)).ne').mpr
      linarith only [he]
  have hmul (M : Matrix (Fin n) (Fin n) ℝ) : T * M = applyUpdate d z a M := by
    ext i j
    unfold applyUpdate
    rw [Matrix.mul_apply, sumLower i _ (fun k hk => by rw [hT hk, zero_mul]),
      hd i, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hbelow k i (mem_Iio.mp hk), mul_assoc]
  refine ⟨a, hrec, ?_⟩
  rw [← hmul, ← hmul, transpose_mul, transpose_transpose]
  have ht : T * L⁻¹ = J⁻¹ := L.mul_nonsing_inv_cancel_right J⁻¹ hLdet
  calc
    J⁻¹ * D * (J⁻¹)ᵀ = (T * L⁻¹) * D * (T * L⁻¹)ᵀ := by rw [ht]
    _ = (T * S) * Tᵀ := by simp [S, transpose_mul, Matrix.mul_assoc]
