import OMAStatements.S_mo_78906

open MvPolynomial OMA.S_mo_78906

private theorem prod_blocks {n : ℕ} (P : Finset (Finset (Fin n))) :
    (∏ B ∈ P, monomial (blockDegree B) (1 : ℕ)) =
      monomial (∑ B ∈ P, blockDegree B) 1 := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | insert B P hB ih =>
    rw [Finset.prod_insert hB, Finset.sum_insert hB, ih, monomial_mul, mul_one]

private theorem degree_eq {n : ℕ} (a : ℕ) (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1 := by
  classical
  have hmark : (∑ B ∈ P, blockDegree B) none = P.card := by
    simp [blockDegree, Finsupp.finsetSum_apply]
  have hitem (i : Fin n) :
      (∑ B ∈ P, blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
    simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have htargetnone : targetDegree a n none = a := by
    simp [targetDegree]
  have htargetsome (i : Fin n) : targetDegree a n (some i) = 1 := by
    simp [targetDegree, Finsupp.single_apply]
  constructor
  · intro h
    exact ⟨hmark.symm.trans ((congrFun (congrArg DFunLike.coe h) none).trans htargetnone),
      fun i => (hitem i).symm.trans ((congrFun (congrArg DFunLike.coe h) (some i)).trans (htargetsome i))⟩
  · rintro ⟨ha, hi⟩
    ext i
    cases i with
    | none => rw [hmark, htargetnone, ha]
    | some i => rw [hitem, htargetsome, hi]

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  classical
  intro a b _ _
  rw [generatingPolynomial, Finset.prod_one_add, coeff_sum]
  simp_rw [prod_blocks, coeff_monomial, degree_eq]
  rw [← Finset.sum_filter]
  simp [partitions]
