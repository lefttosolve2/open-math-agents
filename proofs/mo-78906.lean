import OMAStatements.S_mo_78906
import Mathlib

namespace OMA.X_mo_78906

open OMA.S_mo_78906 MvPolynomial Finset

variable {n : ℕ}

lemma block_none (B : Finset (Fin n)) : blockDegree B none = 1 := by
  simp [blockDegree]

lemma block_some (B : Finset (Fin n)) (i : Fin n) :
    blockDegree B (some i) = if i ∈ B then 1 else 0 := by
  classical
  have hne : (none : Option (Fin n)) ≠ some i := by simp
  simp only [blockDegree, Finsupp.add_apply, Finsupp.single_apply, hne, if_false,
    zero_add, Finsupp.finsetSum_apply, Option.some.injEq, sum_ite_eq']

lemma target_none (a n : ℕ) : targetDegree a n none = a := by
  simp [targetDegree]

lemma target_some (a n : ℕ) (i : Fin n) : targetDegree a n (some i) = 1 := by
  classical
  have hne : (none : Option (Fin n)) ≠ some i := by simp
  simp only [targetDegree, Finsupp.add_apply, Finsupp.single_apply, hne, if_false,
    Finsupp.finsetSum_apply, zero_add, Option.some.injEq, sum_ite_eq', mem_univ, if_true]

lemma degree_eq_iff (P : Finset (Finset (Fin n))) (a : ℕ) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i : Fin n, (P.filter (fun B => i ∈ B)).card = 1 := by
  have hnone : (∑ B ∈ P, blockDegree B) none = P.card := by
    simp only [Finsupp.finsetSum_apply, block_none, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsome (i : Fin n) : (∑ B ∈ P, blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
    simp only [Finsupp.finsetSum_apply, block_some, Finset.sum_boole]
    rfl
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · rw [← hnone, h, target_none]
    · rw [← hsome, h, target_some]
  · rintro ⟨ha, hi⟩
    ext1 x
    cases x with
    | none => rw [hnone, target_none, ha]
    | some i => rw [hsome, target_some, hi]

end OMA.X_mo_78906

open OMA.S_mo_78906 OMA.X_mo_78906 MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  classical
  rw [generatingPolynomial, Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial, OMA.X_mo_78906.degree_eq_iff]
  rw [Finset.sum_boole, partitions]
  rfl
