import OMAStatements.S_mo_360814

/-!
# Proof of OMA.S_mo_360814.main

Given a Galois extension `L / ℚ` inside `AlgebraicClosure ℚ`, a character
`η : (L ≃ₐ[ℚ] L) →* ℚ_[p]ˣ`, an integer `r`, and `χ` satisfying
`χ g = η (g.restrictNormal L) * cyc p g ^ r`, we exhibit a nonzero vector
in `H⁰((Spec L)_{Qbar}, ℚ_p(r))`, modeled as `(L →ₐ[ℚ] AlgebraicClosure ℚ) → ℚ_[p]`,
transforming under `g` by `χ g`.

Since `L / ℚ` is normal and finite-dimensional, every `ℚ`-algebra embedding
`x : L →ₐ[ℚ] AlgebraicClosure ℚ` factors uniquely through `L.val` via an
automorphism `toGal x : L ≃ₐ[ℚ] L`. Defining `f x = (η ((toGal x)⁻¹) : ℚ_[p])`,
left composition by `g.symm` sends `toGal x` to `(g.restrictNormal L)⁻¹ * toGal x`,
whose inverse evaluates under `η` to `η (g.restrictNormal L) * η ((toGal x)⁻¹)`.
-/

open OMA.S_mo_360814

namespace MO360814Proof

private lemma mem_of_algHom {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) (y : L) : x y ∈ L := by
  have hy_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  let q : Polynomial ↥L := Polynomial.map (algebraMap ℚ ↥L) (minpoly ℚ y)
  have hq_ne : q ≠ 0 := ((minpoly.monic hy_int).map (algebraMap ℚ ↥L)).ne_zero
  have hsplits : q.Splits := Normal.splits (inferInstance : Normal ℚ ↥L) y
  have hprod : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun a : ↥L => Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots
  have haeval : Polynomial.aeval (x y) (minpoly ℚ y) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have heval0 : Polynomial.eval (x y) (Polynomial.map L.val.toRingHom q) = 0 := by
    have hcomp : L.val.toRingHom.comp (algebraMap ℚ ↥L) =
        algebraMap ℚ (AlgebraicClosure ℚ) := RingHom.ext fun q => L.val.commutes q
    dsimp [q]
    rw [Polynomial.map_map]
    erw [hcomp]
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact haeval
  have hrhs : Polynomial.eval (x y) (Polynomial.map L.val.toRingHom q) =
      L.val q.leadingCoeff *
        (q.roots.map fun a : ↥L => x y - L.val a).prod := by
    conv_lhs => rw [hprod]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    rfl
  rw [heval0] at hrhs
  have hlead : (L.val q.leadingCoeff : AlgebraicClosure ℚ) ≠ 0 := by
    simpa using (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have hprod0 : (q.roots.map fun a : ↥L => x y - L.val a).prod = 0 :=
    (mul_eq_zero.mp hrhs.symm).resolve_left hlead
  rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0) with ⟨a, _, ha⟩
  have hxy : x y = (a : AlgebraicClosure ℚ) := sub_eq_zero.mp ha
  rw [hxy]
  exact SetLike.coe_mem a

private noncomputable def toGal {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) : L ≃ₐ[ℚ] L :=
  let toEnd : L →ₐ[ℚ] L :=
    { toFun := fun y => ⟨x y, mem_of_algHom x y⟩
      map_one' := Subtype.ext x.map_one
      map_mul' := fun a b => Subtype.ext (x.map_mul a b)
      map_zero' := Subtype.ext x.map_zero
      map_add' := fun a b => Subtype.ext (x.map_add a b)
      commutes' := fun q => Subtype.ext (x.commutes q) }
  have hbij : Function.Bijective toEnd := by
    have hinj : Function.Injective toEnd := fun a b hab =>
      x.injective (congrArg Subtype.val hab)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := toEnd.toLinearMap) hinj⟩
  AlgEquiv.ofBijective toEnd hbij

private lemma toGal_apply {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) (y : L) :
    ((toGal x y : L) : AlgebraicClosure ℚ) = x y := rfl

private lemma toGal_comp_symm {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    toGal (g.symm.toAlgHom.comp x) = (g.restrictNormal L)⁻¹ * toGal x := by
  ext y
  change (g.symm.toAlgHom.comp x) y =
    (((g.restrictNormal L)⁻¹ * toGal x) y : AlgebraicClosure ℚ)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change g.symm (x y) = (((g.restrictNormal L).symm (toGal x y) : L) : AlgebraicClosure ℚ)
  rw [← toGal_apply x y]
  have hcomm : ∀ z : L, (((g.restrictNormal L) z : L) : AlgebraicClosure ℚ) =
      g (z : AlgebraicClosure ℚ) :=
    fun z => AlgEquiv.restrictNormal_commutes g L z
  have hz := hcomm ((g.restrictNormal L).symm (toGal x y))
  simp only [AlgEquiv.apply_symm_apply] at hz
  rw [hz, AlgEquiv.symm_apply_apply]

theorem proof_main :
    ∀ (p : ℕ) [Fact p.Prime]
      (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (η : (L ≃ₐ[ℚ] L) →* ℚ_[p]ˣ) (r : ℤ)
      (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℚ_[p]ˣ),
      (∀ g, χ g = η (g.restrictNormal L) * cyc p g ^ r) →
      ∃ f : (L →ₐ[ℚ] AlgebraicClosure ℚ) → ℚ_[p], f ≠ 0 ∧
        ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
          (x : L →ₐ[ℚ] AlgebraicClosure ℚ),
          (↑(cyc p g ^ r) : ℚ_[p]) * f (g.symm.toAlgHom.comp x) =
            (↑(χ g) : ℚ_[p]) * f x := by
  intro p _ L _ _ η r χ hχ
  refine ⟨fun x => (η ((toGal x)⁻¹) : ℚ_[p]), ?_, ?_⟩
  · intro hzero
    have hval := congrFun hzero L.val
    exact Units.ne_zero _ hval
  · intro g x
    dsimp only
    rw [toGal_comp_symm g x, mul_inv_rev, inv_inv, map_mul, mul_comm (η (toGal x)⁻¹),
      Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_comm (cyc p g ^ r), ← hχ g]

end MO360814Proof

theorem OMA.solution : type_of% @OMA.S_mo_360814.main := MO360814Proof.proof_main
