import OMAStatements.S_mo_78906
import Mathlib

open MvPolynomial BigOperators
open OMA.S_mo_78906

namespace Mo78906Proof

private lemma prod_monomial_one {σ ι : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ x ∈ s, (monomial (f x) (1 : ℕ) : MvPolynomial σ ℕ)) = monomial (∑ x ∈ s, f x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [monomial_zero']
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, monomial_mul, mul_one]

private lemma blockDegree_none {n : ℕ} (B : Finset (Fin n)) :
    blockDegree B none = 1 := by
  unfold blockDegree
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply]
  have h0 : ∑ i ∈ B, (Finsupp.single (some i) 1 : Option (Fin n) →₀ ℕ) none = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact Finsupp.single_eq_of_ne (by simp)
  rw [h0, add_zero]

private lemma blockDegree_some {n : ℕ} (B : Finset (Fin n)) (j : Fin n) :
    blockDegree B (some j) = if j ∈ B then 1 else 0 := by
  unfold blockDegree
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, Finsupp.finsetSum_apply]
  have hterm : ∀ i ∈ B, (Finsupp.single (some i) 1 : Option (Fin n) →₀ ℕ) (some j) =
      if i = j then 1 else 0 := by
    intro i _
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h]; exact Finsupp.single_eq_of_ne (fun heq => h (Option.some.inj heq).symm)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma targetDegree_none (a n : ℕ) :
    targetDegree a n none = a := by
  unfold targetDegree
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply]
  have h0 : ∑ i : Fin n, (Finsupp.single (some i) 1 : Option (Fin n) →₀ ℕ) none = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact Finsupp.single_eq_of_ne (by simp)
  rw [h0, add_zero]

private lemma targetDegree_some (a n : ℕ) (j : Fin n) :
    targetDegree a n (some j) = 1 := by
  unfold targetDegree
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, Finsupp.finsetSum_apply]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (Finsupp.single (some i) 1 : Option (Fin n) →₀ ℕ) (some j) =
        if i = j then 1 else 0 := by
    intro i _
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h]; exact Finsupp.single_eq_of_ne (fun heq => h (Option.some.inj heq).symm)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

private lemma sum_blockDegree_eq_targetDegree_iff {a n : ℕ}
    (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i : Fin n, (P.filter (fun B => i ∈ B)).card = 1 := by
  rw [Finsupp.ext_iff]
  constructor
  · intro h
    constructor
    · have h0 := h none
      rw [Finsupp.finsetSum_apply, targetDegree_none] at h0
      simp only [blockDegree_none, Finset.sum_const, smul_eq_mul, mul_one] at h0
      exact h0
    · intro i
      have hi := h (some i)
      rw [Finsupp.finsetSum_apply, targetDegree_some] at hi
      simp only [blockDegree_some, Finset.sum_boole, Nat.cast_id] at hi
      exact hi
  · rintro ⟨hcard, hcov⟩ x
    cases x with
    | none =>
      rw [Finsupp.finsetSum_apply, targetDegree_none]
      simp only [blockDegree_none, Finset.sum_const, smul_eq_mul, mul_one]
      exact hcard
    | some i =>
      rw [Finsupp.finsetSum_apply, targetDegree_some]
      simp only [blockDegree_some, Finset.sum_boole, Nat.cast_id]
      exact hcov i

private lemma main_proof : ∀ a b : ℕ, 0 < a → 0 < b →
    (generatingPolynomial b (a * b)).coeff (targetDegree a (a * b)) =
      (partitions a b).card := by
  classical
  intro a b _ _
  unfold generatingPolynomial partitions
  rw [Finset.prod_one_add, coeff_sum]
  have hterm : ∀ P ∈ (admissibleBlocks b (a * b)).powerset,
      (∏ B ∈ P, (monomial (blockDegree B) (1 : ℕ) : MvPolynomial (Option (Fin (a * b))) ℕ)).coeff
          (targetDegree a (a * b)) =
        if P.card = a ∧ ∀ i : Fin (a * b), (P.filter (fun B => i ∈ B)).card = 1 then 1 else 0 := by
    intro P _
    rw [prod_monomial_one, coeff_monomial]
    simp only [sum_blockDegree_eq_targetDegree_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]

end Mo78906Proof

theorem OMA.solution : type_of% @OMA.S_mo_78906.main :=
  Mo78906Proof.main_proof
