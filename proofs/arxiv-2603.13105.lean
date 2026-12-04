import OMAStatements.S_arxiv_2603_13105
import Mathlib

namespace OMA.S_arxiv_2603_13105

open scoped BigOperators Nat

lemma q_hom {V : Type} [Fintype V] (r : ℕ) :
    ((∑ v, MvPolynomial.X v : MvPolynomial V ℕ) ^ r).IsHomogeneous r := by
  have h1 : (∑ v, MvPolynomial.X v : MvPolynomial V ℕ).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun v _ => MvPolynomial.isHomogeneous_X ℕ v)
  simpa using h1.pow r

lemma q_prod {V : Type} [Fintype V] (k : V → ℕ) :
    (∏ i, (MvPolynomial.X i : MvPolynomial V ℕ) ^ (k i)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
  · simp
  · intro i; simp

lemma q_coeff_free {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (free : V →₀ ℕ)
    (hr : r = ∑ v, free v) :
    MvPolynomial.coeff free ((∑ v, MvPolynomial.X v : MvPolynomial V ℕ) ^ r) =
      Nat.multinomial Finset.univ free := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  simp_rw [q_prod, ← map_natCast (MvPolynomial.C (σ := V) (R := ℕ)), MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (⇑free)]
  · simp
  · intro k _ hk
    rw [if_neg, mul_zero]
    intro h; apply hk; rw [← h]; simp
  · intro h; exfalso; apply h
    rw [Finset.mem_piAntidiag]
    exact ⟨hr.symm, by intro x _; exact Finset.mem_univ x⟩

theorem q_main : ∀ (V : Type) [Fintype V] (r : ℕ) (free : V →₀ ℕ),
    r = ∑ v, free v →
    ∀ remaining : V →₀ ℕ,
      removalCoeff r free remaining =
        if remaining = 0 then r ! / ∏ v, (free v)! else 0 := by
  intro V _ r free hr remaining
  classical
  unfold removalCoeff
  by_cases h0 : remaining = 0
  · subst h0
    rw [if_pos (by simp), if_pos rfl, tsub_zero]
    convert q_coeff_free r free hr using 1
    have := Nat.multinomial_spec Finset.univ free
    rw [← hr] at this
    rw [← this, Nat.mul_div_cancel_left _ (Finset.prod_pos (fun i _ => Nat.factorial_pos _))]
  · rw [if_neg h0]
    split_ifs with hle
    · apply (q_hom r).coeff_eq_zero
      intro hdeg
      apply h0
      have hs : (Finsupp.degree (free - remaining)) + Finsupp.degree remaining = Finsupp.degree free := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      have hf : Finsupp.degree free = r := by
        rw [hr, Finsupp.degree_eq_sum]
      have hd : Finsupp.degree remaining = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff _).1 hd
    · rfl

end OMA.S_arxiv_2603_13105

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  exact OMA.S_arxiv_2603_13105.q_main
