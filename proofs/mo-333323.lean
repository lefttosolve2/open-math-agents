import OMAStatements.S_mo_333323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  classical
  let T : Set (Fin 2 →₀ ℕ) := {s | 4 ∣ s 0 + s 1 ∧ ¬ (s 0 = 2 ∧ s 1 = 2)}
  let A : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) :=
    { carrier := {f | ∀ s, f.coeff s ≠ 0 → s ∈ T}
      mul_mem' := by
        intro f g hf hg s hs
        rw [MvPolynomial.coeff_mul] at hs
        obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        replace hx : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h1 := hf x.1 (left_ne_zero_of_mul hne)
        have h2 := hg x.2 (right_ne_zero_of_mul hne)
        subst hx
        simp only [T, Set.mem_setOf_eq, Finsupp.add_apply] at h1 h2 ⊢
        omega
      add_mem' := by
        intro f g hf hg s hs
        rw [MvPolynomial.coeff_add] at hs
        by_cases h : f.coeff s = 0
        · rw [h, zero_add] at hs; exact hg s hs
        · exact hf s h
      algebraMap_mem' := by
        intro r s hs
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C] at hs
        split_ifs at hs with h
        · subst h; simp [T]
        · exact absurd rfl hs }
  have hmon : ∀ m ∈ T, MvPolynomial.monomial m (1 : ℂ) ∈ A := by
    intro m hm s hs
    rw [MvPolynomial.coeff_monomial] at hs
    split_ifs at hs with h
    · exact h ▸ hm
    · exact absurd rfl hs
  have hRA : OMA.S_mo_333323.R ≤ A := by
    unfold OMA.S_mo_333323.R
    apply Algebra.adjoin_le
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, one_pow,
        mul_one]
      apply hmon
      simp only [T, Set.mem_setOf_eq, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      norm_num
  have g1 : (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := by
    unfold OMA.S_mo_333323.R
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have g2 : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := by
    unfold OMA.S_mo_333323.R
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  refine ⟨(MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1) ^ 2, Subalgebra.pow_mem _ g1 2, ?_,
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3) ^ 2, Subalgebra.pow_mem _ g2 2, by ring⟩
  rintro ⟨h, hh, he⟩
  have hX : (MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
  have heq : h = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 :=
    mul_left_cancel₀ hX (he.symm.trans (by ring))
  have hA := hRA hh
  rw [heq] at hA
  simp only [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, one_pow,
    mul_one] at hA
  have := hA _ (by rw [MvPolynomial.coeff_monomial, if_pos rfl]; exact one_ne_zero)
  simp only [T, Set.mem_setOf_eq, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul] at this
  norm_num at this
