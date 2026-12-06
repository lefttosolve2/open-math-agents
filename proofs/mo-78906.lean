import OMAStatements.S_mo_78906

namespace OMA.P_mo_78906

open OMA.S_mo_78906 MvPolynomial

private lemma prod_monomial_one {σ : Type*} {ι : Type*} (s : Finset ι) (d : ι → (σ →₀ ℕ)) :
    ∏ x ∈ s, (monomial (d x) (1 : ℕ)) = monomial (∑ x ∈ s, d x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]

theorem solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  unfold generatingPolynomial
  rw [Finset.prod_one_add]
  simp_rw [prod_monomial_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hsum_card : ∑ P ∈ (admissibleBlocks b (a * b)).powerset,
      (if ∑ B ∈ P, blockDegree B = targetDegree a (a * b) then (1 : ℕ) else 0) =
      ((admissibleBlocks b (a * b)).powerset.filter
        (fun P => ∑ B ∈ P, blockDegree B = targetDegree a (a * b))).card := by
    rw [Finset.card_filter]
  rw [hsum_card]
  congr 1
  ext P
  simp only [partitions, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro heq
    have hcardP : P.card = a := by
      have h1 : (∑ B ∈ P, blockDegree B) none = P.card := by
        rw [Finsupp.finsetSum_apply]
        calc ∑ B ∈ P, (blockDegree B) none
            = ∑ _B ∈ P, 1 := Finset.sum_congr rfl fun B _ => by
                simp [blockDegree]
          _ = P.card := by simp
      have h2 : targetDegree a (a * b) none = a := by
        simp [targetDegree]
      rw [heq, h2] at h1
      exact h1.symm
    refine ⟨hcardP, fun i => ?_⟩
    have hsome := Finsupp.ext_iff.mp heq (some i)
    have h1 : (∑ B ∈ P, blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
      rw [Finsupp.finsetSum_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [blockDegree, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
        Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      by_cases hi : i ∈ B
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact (h hi).elim
      · rw [if_neg hi]
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
    have h2 : targetDegree a (a * b) (some i) = 1 := by
      simp only [targetDegree, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
        Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [h1, h2] at hsome
    exact hsome
  · rintro ⟨hcardP, hcov⟩
    ext x
    cases x with
    | none =>
      rw [Finsupp.finsetSum_apply]
      have h1 : ∑ B ∈ P, (blockDegree B) none = P.card := by
        calc ∑ B ∈ P, (blockDegree B) none
            = ∑ _B ∈ P, 1 := Finset.sum_congr rfl fun B _ => by
                simp [blockDegree]
          _ = P.card := by simp
      rw [h1, hcardP]
      simp [targetDegree]
    | some i =>
      rw [Finsupp.finsetSum_apply]
      have h1 : ∑ B ∈ P, (blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp only [blockDegree, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
          Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hi : i ∈ B
        · rw [if_pos hi, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro h; exact (h hi).elim
        · rw [if_neg hi]
          apply Finset.sum_eq_zero
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [hji]
      rw [h1, hcov i]
      simp only [targetDegree, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
        Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ i)).elim

end OMA.P_mo_78906

theorem OMA.solution : type_of% @OMA.S_mo_78906.main :=
  OMA.P_mo_78906.solution
