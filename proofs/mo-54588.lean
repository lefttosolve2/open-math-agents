import OMAStatements.S_mo_54588

/-!
# Disproof of `mo-54588`

We disprove the claim that every finite Markov chain with a unique absorbing state has all
non-trivial eigenvalues strictly inside the unit disk (counted with algebraic multiplicity).
The 3x3 stochastic matrix with one absorbing state and one 2-cycle has `-1` as an eigenvalue,
which remains in the root multiset of the characteristic polynomial after erasing a single `1`,
and has norm `1`.
-/

open scoped BigOperators

namespace OMA.S_mo_54588

private def counterexampleP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

private lemma counterexampleP_nonneg : ∀ i j, 0 ≤ counterexampleP i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleP]

private lemma counterexampleP_row_sum : ∀ i, ∑ j, counterexampleP i j = 1 := by
  intro i
  fin_cases i <;> simp [counterexampleP, Fin.sum_univ_three]

private lemma counterexampleP_unique_absorbing : ∃! i, counterexampleP i i = 1 := by
  refine ⟨0, by norm_num [counterexampleP], ?_⟩
  intro j hj
  fin_cases j
  · rfl
  · norm_num [counterexampleP] at hj
  · norm_num [counterexampleP] at hj

private lemma neg_one_mem_roots :
    (-1 : ℂ) ∈ (counterexampleP.map Complex.ofReal).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, counterexampleP]

end OMA.S_mo_54588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54588.main) := by
  intro h
  obtain ⟨bound, hlt, hle⟩ :=
    h 3 OMA.S_mo_54588.counterexampleP OMA.S_mo_54588.counterexampleP_nonneg
      OMA.S_mo_54588.counterexampleP_row_sum OMA.S_mo_54588.counterexampleP_unique_absorbing
  have hmem :
      (-1 : ℂ) ∈ ((OMA.S_mo_54588.counterexampleP.map Complex.ofReal).charpoly.roots).erase 1 :=
    (Multiset.mem_erase_of_ne (by norm_num : (-1 : ℂ) ≠ 1)).2 OMA.S_mo_54588.neg_one_mem_roots
  have h1 : (1 : ℝ) ≤ bound := by
    simpa using hle (-1) hmem
  linarith
