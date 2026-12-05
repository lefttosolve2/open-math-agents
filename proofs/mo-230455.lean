import OMAStatements.S_mo_230455

open Matrix OMA.S_mo_230455

private theorem diag_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((Aᴴ * A) i i).re = ∑ j, ‖A j i‖^2 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((starRingEnd ℂ) (A j i) * A j i).re = _
  rw [mul_comm, Complex.mul_conj]
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem diag_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((A * Aᴴ) i i).re = ∑ j, ‖A i j‖^2 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (A i j * (starRingEnd ℂ) (A i j)).re = _
  rw [Complex.mul_conj]
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem frob_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusSq A = (trace (Aᴴ * A)).re := by
  unfold frobeniusSq trace
  simp only [diag_apply, Complex.re_sum, diag_left]
  exact Finset.sum_comm

private theorem weighted_match {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), (∑ i, f i (π i)) ≤ ∑ i, ∑ j, M i j * f i j := by
  classical
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let c (π : Equiv.Perm (Fin n)) := ∑ i, f i (π i)
  obtain ⟨π, _, hπ⟩ := Finset.exists_min_image Finset.univ c
    ⟨1, Finset.mem_univ _⟩
  have hcost (τ : Equiv.Perm (Fin n)) (i : Fin n) :
      f i (τ i) = ∑ j, (τ.permMatrix ℝ) i j * f i j := by
    symm
    simpa only [mulVec, dotProduct, Function.comp_apply] using congrFun
      (permMatrix_mulVec (σ := τ) (v := f i)) i
  refine ⟨π, ?_⟩
  change c π ≤ _
  calc
    _ = ∑ τ, w τ * c π := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ τ, w τ * c τ := Finset.sum_le_sum fun τ hτ =>
      mul_le_mul_of_nonneg_left (hπ τ hτ) (hw0 τ)
    _ = _ := by
      simp_rw [c, hcost, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hwM
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
      simp only [← mul_assoc, ← Finset.sum_mul, he]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  let A := U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ
  let W := Uᴴ * V
  have hW : UnitaryMatrix W := by
    unfold UnitaryMatrix W
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ V, hU.2, one_mul, hV.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ U, hV.2, one_mul, hU.1]
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖W i j‖^2
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _, ?_, ?_⟩
    · intro i
      change ∑ j, ‖W i j‖^2 = 1
      rw [← diag_right, hW.2]
      simp
    · intro j
      change ∑ i, ‖W i j‖^2 = 1
      rw [← diag_left, hW.1]
      simp
  obtain ⟨π, hp⟩ := weighted_match M hM (fun i j => ‖lams i - ν j‖^2)
  refine ⟨π, hp.trans_eq ?_⟩
  change _ = frobeniusSq A
  have hrotate : Uᴴ * A * V = diagonal lams * W - W * diagonal ν := by
    unfold A W
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hh : Uᴴ * (U * diagonal lams * Uᴴ) * V = diagonal lams * (Uᴴ * V) := by
      simp only [← Matrix.mul_assoc, hU.1, one_mul]
    have hk : Uᴴ * (V * diagonal ν * Vᴴ) * V = Uᴴ * V * diagonal ν := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (Uᴴ * V * diagonal ν) Vᴴ V, hV.1, mul_one]
    rw [hh, hk]
  have hnorm : frobeniusSq (Uᴴ * A * V) = frobeniusSq A := by
    rw [frob_trace, frob_trace, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    trans trace (Vᴴ * (Aᴴ * A) * V)
    · congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ (A * V), hU.2, one_mul]
    · rw [trace_mul_cycle, hV.2, one_mul]
  rw [← hnorm, hrotate]
  unfold frobeniusSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ‖W i j‖^2 * ‖lams i - ν j‖^2 =
    ‖(diagonal lams * W - W * diagonal ν) i j‖^2
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (W i j),
    ← sub_mul, norm_mul, mul_pow, mul_comm]
