import OMAReductions.R_Schanuel_schanuel_conjecture_R1

-- Reduction Schanuel.schanuel_conjecture.R1.H2.R1 of step Schanuel.schanuel_conjecture.R1.H2
-- Credit: @para1lel

/-
For algebraic arguments, every polynomial relation among the exponentials
would give a rational linear relation among exponentials of distinct
algebraic numbers. The exponents are the natural linear combinations indexed
by the polynomial's monomials. The remaining case has a transcendental
argument and requires information from both families.
-/

namespace OMA.R_Schanuel_schanuel_conjecture_R1_H2_R1

open IntermediateField

/-- The rational-coefficient case of the Lindemann–Weierstrass theorem. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (z : ι → ℂ), Function.Injective z →
    (∀ i, IsAlgebraic ℚ (z i)) → LinearIndependent ℚ (Complex.exp ∘ z)

/-- The mixed case, where neither family alone supplies all the witnesses. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ), 1 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    (∃ i, Transcendental ℚ (w i)) → ¬ AlgebraicIndependent ℚ w →
    ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    ∃ t : Fin n → ℂ,
      (∀ i, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem independent_exp_of_algebraic (lindemann : H1) {n : ℕ} {w : Fin n → ℂ}
    (hw : LinearIndependent ℚ w) (halg : ∀ i, IsAlgebraic ℚ (w i)) :
    AlgebraicIndependent ℚ (Complex.exp ∘ w) := by
  classical
  let exponent (d : Fin n →₀ ℕ) : ℂ := ∑ i, (d i : ℂ) * w i
  have injective_exponent : Function.Injective exponent := by
    intro d e heq
    have h := Fintype.linearIndependent_iffₛ.mp hw (fun i => (d i : ℚ))
      (fun i => (e i : ℚ)) (by simpa [exponent, Algebra.smul_def] using heq)
    ext i
    exact_mod_cast h i
  have algebraic_exponent (d : Fin n →₀ ℕ) : IsAlgebraic ℚ (exponent d) := by
    apply mem_algebraicClosure_iff.mp
    change (∑ i, (d i : ℂ) * w i) ∈ algebraicClosure ℚ ℂ
    exact sum_mem fun i _ => (algebraicClosure ℚ ℂ).mul_mem (by simp)
      (mem_algebraicClosure_iff.mpr (halg i))
  refine algebraicIndependent_iff.mpr fun p hp => ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  simp only [Function.comp_apply, ← Complex.exp_nat_mul, ← Complex.exp_sum] at hp
  have hind := lindemann p.support (fun d => exponent d) (injective_exponent.comp
    Subtype.val_injective) (fun d => algebraic_exponent d)
  have hsum : ∑ d : p.support, p.coeff d • (Complex.exp ∘ fun e : p.support => exponent e) d = 0 := by
    simp only [Function.comp_apply, Algebra.smul_def, exponent]
    exact (Finset.sum_coe_sort p.support
      (fun d => (algebraMap ℚ ℂ) (p.coeff d) * Complex.exp (∑ i, (d i : ℂ) * w i))).trans hp
  have hzero := Fintype.linearIndependent_iff.mp hind (fun d => p.coeff d) hsum
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · exact hzero ⟨d, hd⟩
  · exact MvPolynomial.notMem_support_iff.mp hd

theorem main : H1 → H2 → OMA.R_Schanuel_schanuel_conjecture_R1.H2 := by
  classical
  intro lindemann mixed n w hn hw hnorm hsep
  by_cases harg : AlgebraicIndependent ℚ w
  · exact ⟨w, fun i => subset_adjoin _ _ (Or.inl ⟨i, rfl⟩), harg⟩
  have exp_witness (hexp : AlgebraicIndependent ℚ (Complex.exp ∘ w)) :
      ∃ t : Fin n → ℂ,
        (∀ i, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
        AlgebraicIndependent ℚ t :=
    ⟨Complex.exp ∘ w, fun i => subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩), hexp⟩
  by_cases hexp : AlgebraicIndependent ℚ (Complex.exp ∘ w)
  · exact exp_witness hexp
  by_cases halg : ∀ i, IsAlgebraic ℚ (w i)
  · exact exp_witness (independent_exp_of_algebraic lindemann hw halg)
  · exact mixed n w hn hw hnorm hsep (not_forall.mp halg) harg hexp

end OMA.R_Schanuel_schanuel_conjecture_R1_H2_R1
