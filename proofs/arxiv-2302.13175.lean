import OMAStatements.S_arxiv_2302_13175

private lemma int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | h
  · apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    rw [Submodule.mem_bot]
    rcases Int.isUnit_eq_one_or (Ideal.mem_jacobson_bot.mp hx x) with h | h
    · exact (mul_eq_zero.mp (show x * x = 0 by omega)).elim id id
    · nlinarith [sq_nonneg x]
  · have : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  let R := MvPolynomial (Fin k) ℤ
  let K := R ⧸ J
  let p : Ideal ℤ := J.comap (algebraMap ℤ R)
  let : Field K := Ideal.Quotient.field J
  have := int_jacobson
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hp : p = RingHom.ker (algebraMap ℤ K) := by
    ext x
    change algebraMap ℤ R x ∈ J ↔ Ideal.Quotient.mk J (algebraMap ℤ R x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have : p.IsMaximal := hp.symm ▸ Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ K
  have : Finite (ℤ ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient
    (ne_of_lt (Ideal.bot_lt_of_maximal p Int.not_isField)).symm
  have : Module.Finite (ℤ ⧸ p) K := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ p) K
  exact Module.finite_of_finite (ℤ ⧸ p)
