import OMAStatements.S_mo_78906

/-!
# Counting equal-size, equal-sum partitions

We prove `OMA.S_mo_78906.main`: expanding `∏ B ∈ admissibleBlocks b (a * b), (1 + monomial (blockDegree B) 1)`
via `Finset.prod_one_add` yields `∑ P ∈ powerset, monomial (∑ B ∈ P, blockDegree B) 1`.
Comparing coordinates at `none` and `some i` shows `∑ B ∈ P, blockDegree B = targetDegree a (a * b)`
holds if and only if `P.card = a` and every `i : Fin (a * b)` lies in a unique block of `P`,
so extracting the `targetDegree` coefficient counts `(partitions a b).card`.
-/

open MvPolynomial Finset OMA.S_mo_78906

namespace OMA.P_mo_78906

private lemma prod_monomial_blockDegree {n : ℕ}
    (P : Finset (Finset (Fin n))) :
    (∏ B ∈ P, (monomial (blockDegree B) (1 : ℕ))) = monomial (∑ B ∈ P, blockDegree B) 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert B P hBP ih =>
    rw [prod_insert hBP, sum_insert hBP, ih, monomial_mul, mul_one]

private lemma blockDegree_none {n : ℕ} (B : Finset (Fin n)) :
    blockDegree B none = 1 := by
  simp [blockDegree]

private lemma blockDegree_some {n : ℕ} (B : Finset (Fin n)) (i : Fin n) :
    blockDegree B (some i) = if i ∈ B then 1 else 0 := by
  simp [blockDegree, Finsupp.single_apply]

private lemma targetDegree_none (a n : ℕ) :
    targetDegree a n none = a := by
  simp [targetDegree]

private lemma targetDegree_some (a n : ℕ) (i : Fin n) :
    targetDegree a n (some i) = 1 := by
  simp [targetDegree, Finsupp.single_apply]

private lemma sum_blockDegree_eq_iff {a n : ℕ}
    (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i : Fin n, (P.filter (fun B => i ∈ B)).card = 1 := by
  rw [Finsupp.ext_iff, Option.forall]
  constructor
  · rintro ⟨hnone, hsome⟩
    refine ⟨?_, fun i => ?_⟩
    · simpa [Finsupp.finsetSum_apply, blockDegree_none, targetDegree_none] using hnone
    · have hi := hsome i
      simp only [Finsupp.finsetSum_apply, blockDegree_some, targetDegree_some,
        Finset.sum_boole] at hi
      exact_mod_cast hi
  · rintro ⟨hcard, hcov⟩
    refine ⟨?_, fun i => ?_⟩
    · simp [Finsupp.finsetSum_apply, blockDegree_none, targetDegree_none, hcard]
    · have hi := hcov i
      simp only [Finsupp.finsetSum_apply, blockDegree_some, targetDegree_some,
        Finset.sum_boole]
      exact_mod_cast hi

end OMA.P_mo_78906

/-- Proof of `OMA.S_mo_78906.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  classical
  intro a b _ _
  unfold generatingPolynomial partitions
  rw [prod_one_add]
  simp_rw [OMA.P_mo_78906.prod_monomial_blockDegree, coeff_sum, coeff_monomial,
    OMA.P_mo_78906.sum_blockDegree_eq_iff, ← card_filter]
