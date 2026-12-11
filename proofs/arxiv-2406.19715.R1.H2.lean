import OMAReductions.R_arxiv_2406_19715_R1
import Mathlib

-- Step arxiv-2406.19715.R1.H2: hypothesis H2 of reduction arxiv-2406.19715.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct
open scoped TensorProduct BigOperators
open OMA.S_arxiv_2406_19715


namespace OMA.AuxStep
open OMA.S_arxiv_2406_19715

noncomputable def charPoly (n : ℕ) : Polynomial (Commuting n) :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C ((MvPolynomial.X j : Commuting n) ^ 2))

theorem charPoly_map (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    (charPoly n).map ((MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i)) *
      MvPolynomial.X (σ i)) : Commuting n →ₐ[ℂ] Commuting n) : Commuting n →+* Commuting n) =
      charPoly n := by
  unfold charPoly
  rw [Polynomial.map_prod]
  have h : ∀ j : Fin n, ((MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i)) *
      MvPolynomial.X (σ i)) : Commuting n →ₐ[ℂ] Commuting n) : Commuting n →+* Commuting n)
      ((MvPolynomial.X j : Commuting n) ^ 2) = (MvPolynomial.X (σ j) : Commuting n) ^ 2 := by
    intro j
    have hs : sign (s j) ^ 2 = 1 := by cases s j <;> simp [sign]
    simp [mul_pow, ← MvPolynomial.C_pow, hs]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h]
  exact Equiv.prod_comp σ
    (fun j => Polynomial.X - Polynomial.C ((MvPolynomial.X j : Commuting n) ^ 2))

theorem charPoly_map_zero (n : ℕ) :
    (charPoly n).map ((MvPolynomial.aeval (fun _ => (0 : ℂ)) : Commuting n →ₐ[ℂ] ℂ) :
      Commuting n →+* ℂ) = Polynomial.X ^ n := by
  unfold charPoly
  rw [Polynomial.map_prod]
  simp

theorem coeff_mem (n : ℕ) (k : ℕ) (hk : k < n) (a b : SuperPolynomial n) :
    a * ((-(charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b ∈ invariantRelations n := by
  apply Submodule.subset_span
  refine ⟨a, b, (-(charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n), ?_, ?_, rfl⟩
  · unfold constantTerm
    erw [Algebra.TensorProduct.lift_tmul]
    have := congrArg (fun p => Polynomial.coeff p k) (charPoly_map_zero n)
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
    rw [if_neg (by omega)] at this
    rw [map_one, mul_one, map_neg]
    erw [this]
    exact neg_zero
  · intro σ s
    unfold signedAction
    simp only [Algebra.TensorProduct.map_tmul, map_one]
    congr 1
    have := congrArg (fun p => Polynomial.coeff p k) (charPoly_map n σ s)
    simp only [Polynomial.coeff_map] at this
    rw [map_neg]
    erw [this]

theorem key (n : ℕ) (i : Fin n) (a b : SuperPolynomial n) :
    a * (((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b ∈
      invariantRelations n := by
  have hmon : (charPoly n).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hdeg : (charPoly n).natDegree = n := by
    unfold charPoly
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have h0 : (charPoly n).eval ((MvPolynomial.X i : Commuting n) ^ 2) = 0 := by
    unfold charPoly
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, hdeg] at h0
  have hsum : (MvPolynomial.X i : Commuting n) ^ (2 * n) =
      ∑ k ∈ Finset.range n, (-(charPoly n).coeff k) *
        ((MvPolynomial.X i : Commuting n) ^ 2) ^ k := by
    rw [pow_mul]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h0
  have htm : ((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ] (1 : Anticommuting n) =
      ∑ k ∈ Finset.range n, ((-(charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)) *
        ((((MvPolynomial.X i : Commuting n) ^ 2) ^ k) ⊗ₜ[ℂ] (1 : Anticommuting n)) := by
    rw [hsum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [htm, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ (fun k hk => ?_)
  have := coeff_mem n k (Finset.mem_range.mp hk) a
    (((((MvPolynomial.X i : Commuting n) ^ 2) ^ k) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b)
  rw [← mul_assoc] at this
  rw [← mul_assoc]
  exact this

end OMA.AuxStep

theorem OMA.solution : OMA.R_arxiv_2406_19715_R1.H2 := by
  unfold OMA.R_arxiv_2406_19715_R1.H2
  intro n
  apply Submodule.span_le.mpr
  rintro z ⟨i, a, b, rfl⟩
  exact OMA.AuxStep.key n i a b
