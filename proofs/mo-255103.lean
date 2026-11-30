import OMAStatements.S_mo_255103

open OMA.S_mo_255103 MvPolynomial

private abbrev Source := MvPolynomial ℕ ℚ
private abbrev Uni := Polynomial ℚ
private abbrev Dual := TrivSqZeroExt Uni Uni

private noncomputable def x (n : ℕ) : Source := X (Nat.pair n 0 + 1)

private noncomputable def y (n : ℕ) : ℕ → Source
  | 0 => X 0
  | i + 1 => X (Nat.pair n (i + 1) + 1)

-- Each block uses a separate x and chain of auxiliary variables, with a common y at index zero.
private noncomputable def relations : Set Source :=
  Set.range (fun v : ℕ × ℕ => x v.1 * y v.1 v.2 - y v.1 (v.2 + 1)) ∪
    Set.range (fun n : ℕ => y n (n + 1))

private noncomputable def chainIdeal : Ideal Source := Ideal.span relations

-- The square-zero component records terms linear in the y variables.
private noncomputable def evalVar (n : ℕ) : ℕ → Dual
  | 0 => TrivSqZeroExt.inr 1
  | j + 1 =>
    if (Nat.unpair j).1 = n then
      match (Nat.unpair j).2 with
      | 0 => TrivSqZeroExt.inl Polynomial.X
      | i + 1 => TrivSqZeroExt.inr (Polynomial.X ^ (i + 1))
    else 0

private noncomputable def evalBlock (n : ℕ) : Source →+* Dual :=
  eval₂Hom ((TrivSqZeroExt.inlHom Uni Uni).comp Polynomial.C) (evalVar n)

private theorem eval_x (n m : ℕ) :
    evalBlock n (x m) = if m = n then TrivSqZeroExt.inl Polynomial.X else 0 := by
  simp [evalBlock, x, evalVar, Nat.unpair_pair]

private theorem eval_y_zero (n m : ℕ) : evalBlock n (y m 0) = TrivSqZeroExt.inr 1 := by
  simp [evalBlock, y, evalVar]

private theorem eval_y_succ (n m i : ℕ) :
    evalBlock n (y m (i + 1)) =
      if m = n then TrivSqZeroExt.inr (Polynomial.X ^ (i + 1)) else 0 := by
  simp [evalBlock, y, evalVar, Nat.unpair_pair]

private theorem eval_relation (n m i : ℕ) :
    evalBlock n (x m * y m i - y m (i + 1)) = 0 := by
  rw [map_sub, map_mul, sub_eq_zero, eval_x, eval_y_succ]
  by_cases hm : m = n
  · subst m
    rw [if_pos rfl, if_pos rfl]
    cases i with
    | zero =>
      rw [eval_y_zero, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one, pow_one]
    | succ i =>
      rw [eval_y_succ, if_pos rfl, TrivSqZeroExt.inl_mul_inr]
      simp [pow_succ', smul_eq_mul]
  · simp [hm]

private theorem eval_mem_terminal (n : ℕ) {g : Source} (hg : g ∈ chainIdeal) :
    evalBlock n g ∈ Ideal.span {TrivSqZeroExt.inr (Polynomial.X ^ (n + 1) : Uni)} := by
  change g ∈ (Ideal.span _).comap (evalBlock n)
  refine (Ideal.span_le.mpr ?_) hg
  rintro _ (⟨⟨m, i⟩, rfl⟩ | ⟨m, rfl⟩)
  · change evalBlock n (x m * y m i - y m (i + 1)) ∈
      Ideal.span {TrivSqZeroExt.inr (Polynomial.X ^ (n + 1) : Uni)}
    rw [eval_relation]
    exact Ideal.zero_mem _
  · change evalBlock n (y m (m + 1)) ∈
      Ideal.span {TrivSqZeroExt.inr (Polynomial.X ^ (n + 1) : Uni)}
    rw [eval_y_succ]
    by_cases hm : m = n
    · subst m
      rw [if_pos rfl]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [if_neg hm]
      exact Ideal.zero_mem _

private theorem fst_degree (n : ℕ) (g : Source) :
    (evalBlock n g).fst.natDegree ≤ g.totalDegree := by
  classical
  change (TrivSqZeroExt.fstHom Uni Uni Uni (evalBlock n g)).natDegree ≤ g.totalDegree
  simp only [evalBlock, coe_eval₂Hom, eval₂_eq, map_sum, map_mul, map_prod, map_pow,
    RingHom.comp_apply, TrivSqZeroExt.inlHom_apply]
  simp only [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hterm : (∏ i ∈ d.support,
      (evalVar n i).fst ^ d i).natDegree ≤ ∑ i ∈ d.support, d i := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hvar : ((evalVar n i).fst).natDegree ≤ 1 := by
      cases i with
      | zero => simp [evalVar]
      | succ i =>
        by_cases h : (Nat.unpair i).1 = n
        · cases he : (Nat.unpair i).2 <;> simp [evalVar, h, he]
        · simp [evalVar, h]
    exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d i) hvar)
  refine (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_C, zero_add]
  exact hterm.trans (le_totalDegree hd)

private theorem witness_mem (n : ℕ) : x n ^ (n + 1) * X 0 ∈ chainIdeal := by
  let q := Ideal.Quotient.mk chainIdeal
  have hchain (i : ℕ) : q (x n ^ i * X 0) = q (y n i) := by
    induction i with
    | zero => simp [y]
    | succ i ih =>
      have hr : x n * y n i - y n (i + 1) ∈ chainIdeal :=
        Ideal.subset_span (Or.inl ⟨(n, i), rfl⟩)
      have he := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      change q (_ - _) = 0 at he
      rw [map_sub, sub_eq_zero] at he
      rw [pow_succ', mul_assoc, map_mul, ih, ← map_mul, he]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [hchain]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨n, rfl⟩))

theorem OMA.solution : type_of% @OMA.S_mo_255103.main := by
  intro h
  classical
  let J : Ideal Source := Ideal.span {X 0}
  have hI : GeneratedInFiniteDegree chainIdeal := by
    refine ⟨relations, 2, rfl, ?_⟩
    rintro _ (⟨⟨m, i⟩, rfl⟩ | ⟨m, rfl⟩)
    · have hd : (x m).totalDegree = 1 := by simp [x]
      have hy (j : ℕ) : (y m j).totalDegree = 1 := by cases j <;> simp [y]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by rw [hd, hy])
      · simp [hy]
    · simp [y]
  have hJ : GeneratedInFiniteDegree J := by
    refine ⟨{X 0}, 1, rfl, ?_⟩
    intro p hp
    rw [Set.mem_singleton_iff.mp hp, totalDegree_X]
  obtain ⟨S, n, hS, hdegree⟩ := h ℚ chainIdeal J hI hJ
  -- The degree bound forces each generator to vanish under this block evaluation.
  have hkill : Ideal.span S ≤ RingHom.ker (evalBlock n) := by
    apply Ideal.span_le.mpr
    intro f hf
    have hmem : f ∈ chainIdeal ⊓ J := hS ▸ Ideal.subset_span hf
    have hJmem : f ∈ J := hmem.2
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hJmem
    by_cases hg : g = 0
    · simp [hg]
    have hbound : g.totalDegree ≤ n := by
      have hf' := hdegree _ hf
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) hg, totalDegree_X] at hf'
      omega
    have hval : evalBlock n ((X 0 : Source) * g) =
        TrivSqZeroExt.inr (evalBlock n g).fst := by
      rw [map_mul]
      change evalBlock n (y n 0) * evalBlock n g = _
      rw [eval_y_zero]
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          zero_smul, zero_add, op_smul_eq_mul, one_mul]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (eval_mem_terminal n hmem.1)
    rw [hval] at hr
    have hdvd : (Polynomial.X : Uni) ^ (n + 1) ∣ (evalBlock n g).fst := by
      refine ⟨r.fst, ?_⟩
      simpa only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        zero_smul, zero_add, op_smul_eq_mul] using congrArg TrivSqZeroExt.snd hr
    have hz : (evalBlock n g).fst = 0 := by
      by_contra hne
      have hlo := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_X_pow] at hlo
      have hhi := (fst_degree n g).trans hbound
      omega
    change evalBlock n (X 0 * g) = 0
    rw [hval, hz, TrivSqZeroExt.inr_zero]
  have hw : x n ^ (n + 1) * (X 0 : Source) ∈ Ideal.span S := by
    rw [hS]
    exact ⟨witness_mem n, Ideal.mem_span_singleton.mpr ⟨x n ^ (n + 1), mul_comm _ _⟩⟩
  have hc := RingHom.mem_ker.mp (hkill hw)
  change evalBlock n (x n ^ (n + 1) * y n 0) = 0 at hc
  rw [map_mul, map_pow, eval_x, if_pos rfl, eval_y_zero] at hc
  rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one] at hc
  have hzero := congrArg TrivSqZeroExt.snd hc
  simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at hzero
  exact (pow_ne_zero _ Polynomial.X_ne_zero) hzero
