import OMAStatements.S_mo_78906

open OMA.S_mo_78906
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  classical
  unfold generatingPolynomial
  rw [Finset.prod_one_add]
  have hprod : ∀ P : Finset (Finset (Fin (a * b))),
      ∏ B ∈ P, monomial (blockDegree B) (1 : ℕ) = monomial (∑ B ∈ P, blockDegree B) 1 := by
    intro P
    induction P using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert B s hB ih =>
      rw [Finset.prod_insert hB, Finset.sum_insert hB, ih, MvPolynomial.monomial_mul, mul_one]
  rw [Finset.sum_congr rfl (fun P _ => hprod P), MvPolynomial.coeff_sum]
  have hcoeff : ∀ P ∈ (admissibleBlocks b (a * b)).powerset,
      (monomial (∑ B ∈ P, blockDegree B) (1 : ℕ)).coeff (targetDegree a (a * b)) =
        if P.card = a ∧ ∀ i : Fin (a * b), (P.filter (fun B => i ∈ B)).card = 1 then 1 else 0 := by
    intro P _
    rw [MvPolynomial.coeff_monomial]
    have hsum_some : ∀ i : Fin (a * b),
        (∑ B ∈ P, blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
      intro i
      rw [Finsupp.finset_sum_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp [blockDegree, Finsupp.single_apply, Finset.sum_ite_eq']
    have hsum_none : (∑ B ∈ P, blockDegree B) none = P.card := by
      simp [blockDegree, Finsupp.finset_sum_apply, Finsupp.single_apply]
    have hiff : (∑ B ∈ P, blockDegree B = targetDegree a (a * b)) ↔
        (P.card = a ∧ ∀ i : Fin (a * b), (P.filter (fun B => i ∈ B)).card = 1) := by
      rw [Finsupp.ext_iff]
      constructor
      · intro h
        refine ⟨?_, fun i => ?_⟩
        · have h0 := h none
          rw [hsum_none] at h0
          simpa [targetDegree, Finsupp.single_apply] using h0
        · have hi := h (some i)
          rw [hsum_some i] at hi
          simpa [targetDegree, Finsupp.single_apply, Finset.sum_ite_eq'] using hi
      · rintro ⟨hcard, hcov⟩ x
        cases x with
        | none =>
          rw [hsum_none, hcard]
          simp [targetDegree, Finsupp.single_apply]
        | some i =>
          rw [hsum_some i, hcov i]
          simp [targetDegree, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hcond : P.card = a ∧ ∀ i : Fin (a * b), (P.filter (fun B => i ∈ B)).card = 1
    · rw [if_pos (hiff.2 hcond), if_pos hcond]
    · rw [if_neg (fun h => hcond (hiff.1 h)), if_neg hcond]
  rw [Finset.sum_congr rfl hcoeff]
  unfold partitions
  rw [Finset.card_filter]
