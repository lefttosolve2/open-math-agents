import OMAStatements.S_mo_78906
import Mathlib

namespace Mo78906

open MvPolynomial OMA.S_mo_78906

theorem bd_none {n : ℕ} (B : Finset (Fin n)) : blockDegree B none = 1 := by
  simp [blockDegree, Finsupp.single_apply]

theorem bd_some {n : ℕ} (B : Finset (Fin n)) (j : Fin n) :
    blockDegree B (some j) = if j ∈ B then 1 else 0 := by
  simp [blockDegree, Finsupp.single_apply, Finset.sum_ite_eq']

theorem td_none (a n : ℕ) : targetDegree a n none = a := by
  simp [targetDegree, Finsupp.single_apply]

theorem td_some (a n : ℕ) (j : Fin n) : targetDegree a n (some j) = 1 := by
  simp [targetDegree, Finsupp.single_apply]

theorem deg_iff {n : ℕ} (a : ℕ) (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B = targetDegree a n) ↔
      (P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1) := by
  have hnone : (∑ B ∈ P, blockDegree B) none = P.card := by
    rw [Finsupp.finsetSum_apply]
    simp [bd_none]
  have hsome : ∀ j, (∑ B ∈ P, blockDegree B) (some j) = (P.filter (fun B => j ∈ B)).card := by
    intro j
    rw [Finsupp.finsetSum_apply, Finset.card_filter]
    exact Finset.sum_congr rfl (fun B _ => bd_some B j)
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · rw [← hnone, h, td_none]
    · rw [← hsome, h, td_some]
  · rintro ⟨h1, h2⟩
    ext x
    cases x with
    | none => rw [hnone, td_none, h1]
    | some j => rw [hsome, td_some, h2]

theorem main' (a b : ℕ) :
    (generatingPolynomial b (a * b)).coeff (targetDegree a (a * b)) = (partitions a b).card := by
  classical
  unfold generatingPolynomial partitions
  rw [Finset.prod_one_add, coeff_sum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro P _
  rw [← monomial_sum_one, coeff_monomial]
  exact if_congr (deg_iff a P) rfl rfl

end Mo78906

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := fun a b _ _ => Mo78906.main' a b
