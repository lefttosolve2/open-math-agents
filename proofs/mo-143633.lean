import OMAStatements.S_mo_143633

open OMA.S_mo_143633

namespace OMA.P_mo_143633
open AlgebraicGeometry CategoryTheory

lemma mvpoly_countable (n : ℕ) : Countable (MvPolynomial (Fin n) ℚ) :=
  Cardinal.mk_le_aleph0_iff.mp ((MvPolynomial.cardinalMk_le_max).trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

end OMA.P_mo_143633

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143633.main) := by
  intro h
  have hyp : ∀ (M : Type) [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M],
      ∃ (r : ℕ) (f : (Fin r → ℝ) →ₗ[ℝ] M), Function.Surjective f :=
    fun M _ _ _ => Module.Finite.exists_fin' ℝ M
  obtain ⟨Y, g, hg, i, hi, hcomp⟩ := h ℚ ℝ hyp
  have := hi
  have hlft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ))) := by
    rw [← hcomp]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hlft
  have hft : Algebra.FiniteType ℚ ℝ := RingHom.finiteType_algebraMap.mp hlft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have := OMA.P_mo_143633.mvpoly_countable n
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hf.countable)
