import OMAStatements.S_mo_389414

open scoped BigOperators

namespace ColoredJonesAux

open OMA.S_mo_389414

lemma ladder_vanish_of_lt {n k : ℕ} {out inp : Index n} (h : inp < out) :
    ladderEntry n k out inp = 0 := by
  change toLex (ofLex inp) < toLex (ofLex out) at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  change (if (ofLex out).1.val + k = (ofLex inp).1.val ∧
    (ofLex inp).2.val + k = (ofLex out).2.val then _ else _) = _
  apply if_neg
  rintro ⟨hx, hy⟩
  rcases h with h | ⟨h₁, h₂⟩
  · change (ofLex inp).1.val < (ofLex out).1.val at h
    omega
  · have hz := congrArg Fin.val h₁
    change (ofLex inp).2.val < (ofLex out).2.val at h₂
    omega

lemma rMatrix_triangular (n : ℕ) : (rMatrix n).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [rMatrix, ladder_vanish_of_lt h]

lemma rMatrix_diag (n : ℕ) (i : Index n) :
    rMatrix n i i = rootQ ^ (weight n (ofLex i).1 * weight n (ofLex i).2) := by
  unfold rMatrix
  have hsum : (∑ k ∈ Finset.range (n + 1), ladderEntry n k i i) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [ladderEntry, qFactorial]
    · intro k _ hne
      change (if (ofLex i).1.val + k = (ofLex i).1.val ∧
        (ofLex i).2.val + k = (ofLex i).2.val then _ else _) = _
      exact if_neg (fun h => hne (by omega))
    · simp
  rw [hsum, mul_one]

lemma weight_rev (n : ℕ) (i : Fin (n + 1)) : weight n i.rev = -weight n i := by
  unfold weight
  rw [Fin.val_rev]
  omega

lemma weight_sum (n : ℕ) : ∑ i : Fin (n + 1), weight n i = 0 := by
  have h := Equiv.sum_comp Fin.revPerm (weight n)
  change (∑ i : Fin (n + 1), weight n i.rev) = ∑ i : Fin (n + 1), weight n i at h
  simp_rw [weight_rev, Finset.sum_neg_distrib] at h
  omega

lemma pair_weight_sum (n : ℕ) :
    (∑ i : Index n, weight n (ofLex i).1 * weight n (ofLex i).2) = 0 := by
  rw [← Equiv.sum_comp (toLex : (Fin (n + 1) × Fin (n + 1)) ≃ Index n)]
  change (∑ i : Fin (n + 1) × Fin (n + 1), weight n i.1 * weight n i.2) = 0
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, weight_sum, mul_zero, Finset.sum_const_zero]

lemma rootQ_pow_sum {ι : Type} (s : Finset ι) (e : ι → ℤ) :
    (∏ i ∈ s, rootQ ^ e i) = rootQ ^ (∑ i ∈ s, e i) := by
  classical
  have hz : rootQ ≠ 0 := RatFunc.X_ne_zero
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, zpow_add₀ hz]

end ColoredJonesAux

theorem OMA.solution : type_of% @OMA.S_mo_389414.main := by
  open OMA.S_mo_389414 ColoredJonesAux in
  intro n
  rw [Matrix.det_of_isUpperTriangular (rMatrix_triangular n)]
  simp_rw [rMatrix_diag]
  rw [rootQ_pow_sum, pair_weight_sum, zpow_zero]
