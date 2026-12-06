import OMAStatements.S_arxiv_1910_11723

open OMA.S_arxiv_1910_11723 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  have comm : ∀ (i j : Fin (n - 1)) (g : MvPolynomial (Fin (n - 1)) ℝ),
      pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
    intro i j g
    have h : ⁅pderiv (R := ℝ) i, pderiv (R := ℝ) j⁆ = 0 := by
      apply MvPolynomial.derivation_ext
      intro l
      rw [Derivation.commutator_apply]
      classical
      simp [pderiv_X, Pi.single_apply, apply_ite]
    have := congrArg (fun D => D g) h
    simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
    exact sub_eq_zero.mp this
  have hu : ∀ (A : Finset (Fin (n - 1))), pderiv α (uSum A) = C (delta α A) := by
    intro A
    classical
    simp only [uSum, map_sum, pderiv_X, delta]
    simp [Pi.single_apply, eq_comm]
  have hE : pderiv α (Eop k f) = pderiv α f + Eop k (pderiv α f) := by
    classical
    simp only [Eop, map_sub, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul]
    simp only [Pi.single_apply]
    rw [Finset.sum_add_distrib]
    simp [comm α]
    ring
  constructor
  · rw [Derivation.leibniz, hu, hE, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Derivation.leibniz, hu, smul_eq_mul, smul_eq_mul]
    ring

