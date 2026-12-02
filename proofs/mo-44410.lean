import OMAStatements.S_mo_44410

namespace D8PolynomialVanishing
open Polynomial

noncomputable def poly {F : Type} [Field F] {n : ℕ} (c : Fin (n+1) → F) : F[X] :=
  ∑ i : Fin (n+1), monomial (i : ℕ) (c i)

lemma coeff_poly {F : Type} [Field F] {n : ℕ} (c : Fin (n+1) → F) (m : Fin (n+1)) :
    (poly c).coeff m = c m := by
  classical
  simp [poly, finsetSum_coeff, coeff_monomial, Fin.val_inj]

lemma eval_poly {F : Type} [Field F] {n : ℕ} (c : Fin (n+1) → F) (x : F) :
    (poly c).eval x = ∑ i, c i * x^(i : ℕ) := by
  classical
  simp [poly, eval_finsetSum, eval_monomial]

lemma degree_poly {F : Type} [Field F] {n : ℕ} (c : Fin (n+1) → F) :
    (poly c).natDegree ≤ n := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  simp only [poly, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg]
  omega

lemma finite_case (F : Type) [Field F] (n : ℕ) (c : Fin (n+1) → F) (s : Finset F)
    (hs : n < s.card) (he : ∀ x ∈ s, ∑ i, c i*x^(i : ℕ)=0) : ∀ i, c i=0 := by
  classical
  have hz : poly c = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
    (by intro x hx; rw [eval_poly]; exact he x hx) (lt_of_le_of_lt (degree_poly c) hs)
  intro i
  simpa only [coeff_poly, coeff_zero] using congrArg (fun p : F[X] => p.coeff i) hz

lemma infinite_case (F : Type) [Field F] (hF : Infinite F) (n : ℕ) (c : Fin (n+1) → F)
    (he : ∀ x : F, ∑ i, c i*x^(i : ℕ)=0) : ∀ i, c i=0 := by
  classical
  letI := hF
  have hz : poly c = 0 := zero_of_eval_zero _ (by intro x; rw [eval_poly];exact he x)
  intro i
  simpa only [coeff_poly,coeff_zero] using congrArg (fun p : F[X] => p.coeff i) hz

end D8PolynomialVanishing

theorem OMA.solution : type_of% @OMA.S_mo_44410.main :=
  ⟨D8PolynomialVanishing.finite_case, D8PolynomialVanishing.infinite_case⟩
