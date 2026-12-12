import OMAStatements.S_mo_360277

open Matrix Set OMA.S_mo_360277 in
open scoped BigOperators in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360277.main) := by
  intro h
  let P : Matrix (Fin 5) (Fin 5) ℝ := vecMulVec (fun _ => -(2 / 5)) (fun _ => 1)
  let A : Matrix (Fin 5) (Fin 5) ℝ := 1 + P
  have a_diag (i : Fin 5) : A i i = 3 / 5 := by norm_num [A, P, vecMulVec_apply]
  have offdiag {i j : Fin 5} (hij : i ≠ j) : A i j = -(2 / 5) := by
    norm_num [A, P, vecMulVec_apply, one_apply, hij]
  have a_orth : A ∈ orthogonalGroup (Fin 5) ℝ := by
    have hs : Pᵀ = P := by ext i j; simp [P, vecMulVec_apply]
    have h2 : P * P = -(P + P) := by
      ext i j; norm_num [P, mul_apply, vecMulVec_apply, Fin.sum_univ_succ]
    rw [mem_orthogonalGroup_iff]; change (1 + P) * (1 + P)ᵀ = 1
    rw [transpose_add, transpose_one, hs, add_mul, Matrix.one_mul, mul_add, Matrix.mul_one, h2]; abel
  have a_det : A.det = -1 := by
    dsimp only [A, P]
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    norm_num [dotProduct, Fin.sum_univ_succ]
  have a_max (i : Fin 5) : RowMax (by decide) A i = 3 / 5 := by
    unfold RowMax
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_)
      (by simpa [a_diag, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)] using
        Finset.le_sup' (fun j => |A i j|) (Finset.mem_univ i))
    by_cases hij : i = j
    · subst j; rw [a_diag]; norm_num
    · rw [offdiag hij]; norm_num
  let U : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
    {B | B.det < 0} ∩ ⋂ i, ⋂ j, {B | |B i j - A i j| < 1 / 10}
  have hU : IsOpen U := (isOpen_lt continuous_id.matrix_det continuous_const).inter <|
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
      have he : Continuous (fun B : Matrix (Fin 5) (Fin 5) ℝ => B i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact isOpen_lt (he.sub continuous_const).abs continuous_const
  obtain ⟨B, hBU, hB, hg⟩ := mem_closure_iff.mp
    (h 5 (by decide) A a_orth fun i => by rw [a_max]; norm_num) U hU (by norm_num [U, a_det])
  have ho := (mem_orthogonalGroup_iff _ _).mp hB
  have he : B.det = -1 := by
    have hd := congrArg det ho
    rw [det_mul, det_transpose, det_one] at hd
    rcases mul_self_eq_one_iff.mp hd with h1 | h1 <;> linarith [show B.det < 0 from hBU.1]
  have hsing : (B + 1).det = 0 := by
    have hd := congrArg det (show B * (Bᵀ + 1) = B + 1 by rw [mul_add, ho, mul_one, add_comm])
    rw [det_mul, ← show (B + 1)ᵀ = Bᵀ + 1 by simp, det_transpose, he] at hd; linarith
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.mpr hsing
  have hD (i : Fin 5) : ∑ j, (1 - B) i j * v j = 2 * v i := by
    have hk := congrFun hker i; rw [add_mulVec, one_mulVec] at hk
    change (B *ᵥ v) i + v i = 0 at hk
    change ((1 - B) *ᵥ v) i = 2 * v i; rw [sub_mulVec, one_mulVec]
    change v i - (B *ᵥ v) i = 2 * v i; linarith
  have hnorm : 0 < ∑ j, v j ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
    exact (Finset.sum_pos_iff_of_nonneg fun _ _ => sq_nonneg _).2 ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have hs : ∑ i, 4 * v i ^ 2 ≤ ∑ i, (∑ j, (1 - B) i j ^ 2) * ∑ j, v j ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ((1 - B) i) v
      rw [hD i] at this; nlinarith
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
  have hfour := le_of_mul_le_mul_right hs hnorm
  have hrow (i : Fin 5) : ∑ j, (1 - B) i j ^ 2 = 2 * (1 - B i i) := by
    have hdi : ∑ j, B i j ^ 2 = 1 := by simpa [mul_apply, pow_two] using congrFun (congrFun ho i) i
    have hp (j : Fin 5) : (1 - B) i j ^ 2 = B i j ^ 2 + if j = i then 1 - 2 * B i i else 0 := by
      by_cases hji : j = i
      · subst j; simp; ring
      · simp [hji, Ne.symm hji]
    simp_rw [hp]; rw [Finset.sum_add_distrib, hdi, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]; ring
  simp_rw [hrow] at hfour
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hfour
  have hdiag (i : Fin 5) : 3 / 5 < B i i := by
    have hi := hg i; rw [a_max] at hi
    have h0 := mem_iInter.mp (mem_iInter.mp hBU.2 i)
    by_contra! hle
    apply not_lt_of_ge _ hi
    refine Finset.sup'_le _ _ fun j _ => ?_
    have hj : |B i j - A i j| < 1 / 10 := h0 j; rw [abs_lt] at hj
    by_cases hij : i = j
    · subst j; rw [a_diag] at hj; rw [abs_of_pos (by linarith)]; exact hle
    · rw [offdiag hij] at hj; rw [abs_le]; constructor <;> linarith
  have hsum : (∑ _ : Fin 5, (3 / 5 : ℝ)) < ∑ i, B i i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hdiag i
  norm_num [Finset.sum_const] at hsum hfour
  linarith
