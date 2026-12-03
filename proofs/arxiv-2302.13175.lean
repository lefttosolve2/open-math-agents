import OMAStatements.S_arxiv_2302_13175
import Mathlib

/-!
The integers form a Jacobson ring, so the residue field of a maximal ideal of a polynomial ring
over them is integral, hence finite as a module, over the integers (Mathlib's
`MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing`). The kernel of the integers in a
field that is integral over them is a maximal ideal, so it is nonzero and the residue field is a
finitely generated torsion abelian group, which is finite.
-/

private lemma int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · rw [hbot]
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.mp hx (2 * x)
    rw [Int.isUnit_iff] at hu
    rw [Ideal.mem_bot]
    rcases hu with h | h
    · have h2 : x * x = 0 := by linarith
      exact mul_self_eq_zero.mp h2
    · exfalso
      linarith [mul_self_nonneg x]
  · have hmax : P.IsMaximal := hP.isMaximal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  have hjac : IsJacobsonRing ℤ := int_isJacobsonRing
  obtain ⟨f, hf⟩ : ∃ f : ℤ →+* (MvPolynomial (Fin k) ℤ ⧸ J),
      f = (Ideal.Quotient.mk J).comp MvPolynomial.C := ⟨_, rfl⟩
  have hint : f.IsIntegral := by
    rw [hf]
    exact MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing J
  have hft : f.FiniteType := by
    rw [hf]
    refine RingHom.FiniteType.comp_surjective ?_ Ideal.Quotient.mk_surjective
    rw [← MvPolynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfin : f.Finite := hint.to_finite hft
  have hfield : IsField (MvPolynomial (Fin k) ℤ ⧸ J) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mp hJ
  have hnt : Nontrivial (MvPolynomial (Fin k) ℤ ⧸ J) := hfield.nontrivial
  have hbot : (⊥ : Ideal (MvPolynomial (Fin k) ℤ ⧸ J)).IsMaximal :=
    (@Ring.isField_iff_maximal_bot _ _ hnt).mp hfield
  have hker : ((⊥ : Ideal (MvPolynomial (Fin k) ℤ ⧸ J)).comap f).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f hint ⊥
  have hne : (⊥ : Ideal (MvPolynomial (Fin k) ℤ ⧸ J)).comap f ≠ ⊥ := by
    intro h
    rw [h] at hker
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hker)
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfm : f m = 0 := Ideal.mem_bot.mp (Ideal.mem_comap.mp hm)
  have htors : @Module.IsTorsion ℤ (MvPolynomial (Fin k) ℤ ⧸ J) _ _ f.toAlgebra.toModule := by
    intro x
    refine ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm0⟩, ?_⟩
    change f m * x = 0
    rw [hfm, zero_mul]
  exact @Module.finite_of_fg_torsion (MvPolynomial (Fin k) ℤ ⧸ J) _ f.toAlgebra.toModule
    hfin htors
