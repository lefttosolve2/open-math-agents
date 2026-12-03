import OMAStatements.S_arxiv_2302_13175

namespace OMA.X_arxiv_2302_13175

private theorem jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases h : I = ⊥
  · subst I
    apply le_antisymm ?_ bot_le
    intro z hz
    rw [Ideal.mem_bot]
    by_contra hne
    let J := Ideal.span ({z*z+1} : Set ℤ)
    have hJ : J ≠ ⊤ := by
      intro he
      have hu := Ideal.span_singleton_eq_top.mp he
      have hs : (1 : ℤ) ≤ z*z := by
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    obtain ⟨M,hM,hJM⟩ := Ideal.exists_le_maximal J hJ
    have hzM : z ∈ M := Ideal.mem_sInf.mp hz ⟨bot_le,hM⟩
    have hprod := M.mul_mem_left z hzM
    have hz' : z*z+1 ∈ M := hJM (Ideal.subset_span (Set.mem_singleton _))
    have h1 : (1 : ℤ) ∈ M := by simpa using M.sub_mem hz' hprod
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)
  · have := hI.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

end OMA.X_arxiv_2302_13175

open OMA.X_arxiv_2302_13175

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J _
  let K := MvPolynomial (Fin k) ℤ ⧸ J
  letI : Field K := Ideal.Quotient.field J
  haveI : Algebra.FiniteType ℤ K :=
    inferInstanceAs (Algebra.FiniteType ℤ (MvPolynomial (Fin k) ℤ ⧸ J))
  haveI : IsJacobsonRing ℤ := jacobson_int
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  haveI : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  let p : Ideal ℤ := (⊥ : Ideal K).comap (algebraMap ℤ K)
  have hp : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  haveI : Finite (ℤ ⧸ p) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ring.ne_bot_of_isMaximal_of_not_isField hp Int.not_isField)
  haveI : Module.Finite (ℤ ⧸ p) (K ⧸ (⊥ : Ideal K)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : Finite (K ⧸ (⊥ : Ideal K)) := Module.finite_of_finite (ℤ ⧸ p)
  exact Finite.of_injective (RingEquiv.quotientBot K).symm (RingEquiv.quotientBot K).symm.injective
