import OMAStatements.S_mo_238039
import Mathlib

lemma w249_prod_monomial {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → ℕ) (g : ι → R) :
    ∏ i ∈ s, Polynomial.monomial (f i) (g i) =
      Polynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      Polynomial.monomial_mul_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_238039.main := by
  intro n k G
  have hG : G = ∑ m : Fin n → Fin (k + 1), ∏ i : Fin n, Polynomial.monomial (m i).val
        (Polynomial.monomial ((i.val + 1) * (m i).val) ((i.val + 1).factorial ^ (m i).val)) :=
    Fintype.prod_sum _
  rw [hG]
  simp only [w249_prod_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  unfold OMA.S_mo_238039.partitionWeight
  apply Finset.sum_congr rfl
  intro m _
  by_cases h1 : ∑ i, (m i).val = k
  · by_cases h2 : ∑ i, (i.val + 1) * (m i).val = n
    · simp [h1, h2]
    · simp [h1, h2, Polynomial.coeff_monomial]
  · simp [h1]
