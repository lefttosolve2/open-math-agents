import OMAStatements.S_wp_hilbert_s_12th_problem

/-!
# Cyclotomic extensions of `ℚ` are abelian

This is `IsCyclotomicExtension.isAbelianGalois`: a cyclotomic extension is Galois with commutative
Galois group.
-/

-- Problem: Wikipedia, Hilbert's twelfth problem (the Kronecker–Weber direction over ℚ)
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem.main := by
  intro L _ _ n _ _
  exact IsCyclotomicExtension.isAbelianGalois {n} ℚ L
