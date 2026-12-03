import OMAStatements.S_mo_478879

namespace OMA.X_mo_478879

open scoped TensorProduct

abbrev A := Polynomial ℚ
abbrev B := A ⊗[ℚ] A

noncomputable def polyEquiv : B ≃ₐ[ℚ] MvPolynomial (Unit ⊕ Unit) ℚ :=
  let e := (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm
  (Algebra.TensorProduct.congr e e).trans (MvPolynomial.tensorEquivSum ℚ Unit Unit ℚ)

lemma different_variables :
    (Polynomial.X : A) ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] (Polynomial.X : A) ≠ (0 : B) := by
  intro h
  have hh := congrArg polyEquiv (sub_eq_zero.mp h)
  have hX : (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm (Polynomial.X : A) =
      MvPolynomial.X Unit.unit := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X Unit.unit) Polynomial.X = _
    exact Polynomial.eval₂_X _ _
  have he : (MvPolynomial.X (Sum.inl Unit.unit) : MvPolynomial (Unit ⊕ Unit) ℚ) =
      MvPolynomial.X (Sum.inr Unit.unit) := by
    simp [polyEquiv, hX] at hh
  exact Sum.inl_ne_inr (MvPolynomial.X_injective he)

end OMA.X_mo_478879

open OMA.X_mo_478879
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  let μ := Algebra.TensorProduct.lmul' (S := A) ℚ
  let _ : Algebra B A := μ.toRingHom.toAlgebra
  change Module.Projective A A ∧ ¬ Module.Projective B A
  refine ⟨inferInstance, ?_⟩
  intro h
  let π := Algebra.linearMap B A
  have hπ (a b : A) : π (a ⊗ₜ[ℚ] b) = a * b :=
    Algebra.TensorProduct.lmul'_apply_tmul (R := ℚ) (S := A) a b
  have hs : π.range = ⊤ := LinearMap.range_eq_top.mpr (fun x =>
    ⟨1 ⊗ₜ[ℚ] x, by rw [hπ, one_mul]⟩)
  obtain ⟨f, hf⟩ := π.exists_rightInverse_of_surjective hs
  let w : B := Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X
  have hw0 : π w = 0 := by
    simp [w, hπ]
  have hfg : π (f 1) = 1 :=
    LinearMap.congr_fun hf 1
  have hprod : w * f 1 = 0 := by
    change w • f 1 = 0
    rw [← f.map_smul, Algebra.smul_def]
    change f (π w * 1) = 0
    simp [hw0]
  let _ : IsDomain B := polyEquiv.toRingEquiv.isDomain_iff.mpr inferInstance
  have hz : f 1 = 0 := (mul_eq_zero.mp hprod).resolve_left different_variables
  rw [hz, map_zero] at hfg
  exact zero_ne_one hfg
