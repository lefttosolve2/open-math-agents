import OMAStatements.S_mo_275736
import Mathlib

open scoped TensorProduct
open KaehlerDifferential

open OMA.S_mo_275736 in
theorem OMA.solution : type_of% @OMA.S_mo_275736.main := by
  intro A _ n h
  let P := Polynomial A
  let I := relations h
  let B := P ⧸ I
  let q := Ideal.Quotient.mk I
  let J : Ideal B := Ideal.span (Set.range fun i => q (h i).derivative)
  change (∃ t : B ⊗[A] B, _) ↔ J = ⊤
  rw [← Algebra.FormallyUnramified.iff_exists_tensorProduct, Algebra.formallyUnramified_iff]
  have hq : Function.Surjective (algebraMap P B) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (algebraMap P B) = I := Ideal.mk_ker
  let κ := kerCotangentToTensor A P B
  let ψ := mapBaseChange A P B
  have hex : Function.Exact κ ψ :=
    exact_kerCotangentToTensor_mapBaseChange A P B hq
  let e : B ⊗[P] Ω[P⁄A] ≃ₗ[B] B :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv A)).trans
      (TensorProduct.AlgebraTensorModule.rid P B B)
  have he (f : P) : e (1 ⊗ₜ[P] D A P f) = q f.derivative := by
    change (TensorProduct.AlgebraTensorModule.rid P B B)
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv A))
        ((1 : B) ⊗ₜ[P] D A P f)) = _
    rw [TensorProduct.AlgebraTensorModule.congr_tmul, polynomialEquiv_D,
      TensorProduct.AlgebraTensorModule.rid_tmul]
    change f.derivative • (1 : B) = _
    exact (Algebra.algebraMap_eq_smul_one (R := P) (A := B) f.derivative).symm
  have hm (f : P) (hf : f ∈ I) : q f.derivative ∈ J := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact Ideal.subset_span ⟨i, rfl⟩
    | zero => simp
    | add f g _ _ hf hg => simpa using Ideal.add_mem J hf hg
    | smul a f hf hfd =>
      have hz : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
      simpa [smul_eq_mul, Polynomial.derivative_mul, hz] using
        Ideal.mul_mem_left J (q a) hfd
  constructor
  · intro hsub
    have hzero : ψ (e.symm 1) = 0 := hsub.elim _ _
    obtain ⟨z, hz⟩ := (hex (e.symm 1)).mp hzero
    obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
    have hval : q f.derivative = 1 := by
      have hei := congrArg e hz
      simpa [κ, he] using hei
    exact J.eq_top_iff_one.mpr (hval ▸ hm f (hker ▸ hf))
  · intro hJ
    let g := ψ.comp e.symm.toLinearMap
    have hle : J ≤ g.ker := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : h i ∈ RingHom.ker (algebraMap P B) :=
        hker.symm ▸ Ideal.subset_span ⟨i, rfl⟩
      change ψ (e.symm (q (h i).derivative)) = 0
      rw [← he, LinearEquiv.symm_apply_apply]
      exact (hex _).mpr ⟨Ideal.toCotangent _ ⟨h i, hi⟩, rfl⟩
    have hzero (x) : ψ x = 0 := by
      have hx : e x ∈ g.ker := hle (hJ.symm ▸ show e x ∈ (⊤ : Ideal B) from trivial)
      simpa [g] using hx
    have hs := mapBaseChange_surjective A P B hq
    exact ⟨fun x y => by
      obtain ⟨x', rfl⟩ := hs x
      obtain ⟨y', rfl⟩ := hs y
      rw [hzero, hzero]⟩
