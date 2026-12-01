import OMAStatements.S_mo_286473
import Mathlib

/-!
Proof for mo-286473: the partial derivatives of p_k are k x_i^(k-1), distinct monomials,
hence linearly independent; and sum_j x_j d^2 p_k/dx_j^2 = (k-1) * sum_j dp_k/dx_j lies in their span.
-/

open MvPolynomial OMA.S_mo_286473

theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  intro n _ k hk
  have hk1 : k - 1 ≠ 0 := by omega
  set v : Fin n → MvPolynomial (Fin n) ℝ := fun i => monomial (Finsupp.single i (k - 1)) (k : ℝ)
    with hv
  have hd : ∀ i, pderiv i (psum (Fin n) ℝ k) = v i := by
    intro i
    simp only [psum, map_sum, X_pow_eq_monomial, pderiv_monomial]
    rw [Finset.sum_eq_single i]
    · simp [hv, Finsupp.single_tsub]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hE : ∀ j, X j * pderiv j (v j) = (k - 1 : ℕ) • v j := by
    intro j
    rw [X_mul_pderiv_monomial]
    simp [hv]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (coeff (Finsupp.single i (k - 1))) hg
    simp only [coeff_sum, coeff_smul, hv, coeff_monomial, Finsupp.single_left_inj hk1,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      coeff_zero] at this
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_right hk0
  refine ⟨?_, psum_isSymmetric _ _ _, ?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i k)
  · have hr : Set.range (fun i => pderiv i (psum (Fin n) ℝ k)) = Set.range v := by
      congr 1; funext i; exact hd i
    have hmem : E (psum (Fin n) ℝ k) ∈ Submodule.span ℝ (Set.range v) := by
      unfold E
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [hd j, hE j]
      exact nsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
    unfold A
    rw [hr, Submodule.span_union, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hmem),
      finrank_span_eq_card hli, Fintype.card_fin]
