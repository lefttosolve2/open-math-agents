import OMAStatements.S_mo_38034

open OMA.S_mo_38034
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_38034.main := by
  classical
  let K := RatFunc (ZMod 2)
  let t : K := RatFunc.X
  let p : Polynomial K := X ^ 2 - C t
  have hp : Irreducible p := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have ht : t ≠ 0 := RatFunc.X_ne_zero
    have hb0 : b ≠ 0 := by
      intro h
      subst b
      simp at hb
      exact ht hb.symm
    rw [pow_two] at hb
    have hdeg := RatFunc.intDegree_mul hb0 hb0
    rw [hb] at hdeg
    change RatFunc.intDegree (RatFunc.X : RatFunc (ZMod 2)) = _ at hdeg
    rw [RatFunc.intDegree_X] at hdeg
    omega
  letI : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  have hm : p.Monic := monic_X_pow_sub_C t (by decide)
  letI : Module.Finite K L := hm.finite_adjoinRoot
  letI : Module.Free K L := hm.free_adjoinRoot
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  haveI : IsFinite f := IsFinite.SpecMap_iff _ |>.mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hfs : Flat f ∧ Surjective f :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  letI : Flat f := hfs.1
  letI : Surjective f := hfs.2
  letI : LocallyOfFinitePresentation f :=
    inferInstance
  refine ⟨K, inferInstance, Spec (.of K), Spec (.of L), Spec (.of L), f, f, 𝟙 _, 
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hr
  letI : AlgebraicGeometry.IsReduced (pullback f f) := hr
  have hr' : _root_.IsReduced (L ⊗[K] L) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (pullbackSpecIso K L L).inv)
  letI : _root_.IsReduced (L ⊗[K] L) := hr'
  let a : L := AdjoinRoot.root p
  have ha : a ^ 2 = algebraMap K L t := by
    have h := AdjoinRoot.eval₂_root p
    change (X ^ 2 - C t).eval₂ (AdjoinRoot.of p) a = 0 at h
    change a ^ 2 = (algebraMap K (AdjoinRoot p)) t
    rw [AdjoinRoot.algebraMap_eq]
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, sub_eq_zero] using h
  letI : CharP (L ⊗[K] L) 2 :=
    charP_of_injective_algebraMap (algebraMap K (L ⊗[K] L)).injective 2
  have hz : (a ⊗ₜ[K] (1 : L) - (1 : L) ⊗ₜ[K] a) ^ 2 = 0 := by
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, ha,
      Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  have he : a ⊗ₜ[K] (1 : L) = (1 : L) ⊗ₜ[K] a :=
    sub_eq_zero.mp (IsNilpotent.eq_zero ⟨2, hz⟩)
  let pb := AdjoinRoot.powerBasis' hm
  have hd : pb.dim = 2 := natDegree_X_pow_sub_C
  let i : Fin pb.dim := ⟨1, by omega⟩
  let j : Fin pb.dim := ⟨0, by omega⟩
  have hi : pb.basis i = a := by
    rw [pb.basis_eq_pow]
    change a ^ 1 = a
    simp
  have hj : pb.basis j = 1 := by
    rw [pb.basis_eq_pow]
    change a ^ 0 = 1
    simp
  let c := pb.basis.coord i
  have hca : c a = 1 := by
    rw [← hi]
    simp only [c, Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_true]
  have hc1 : c 1 = 0 := by
    rw [← hj]
    have hji : j ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp [i, j] at this
    simp only [c, Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_neg hji]
  have h := congrArg (c.lTensor L) he
  simp only [LinearMap.lTensor_tmul, hc1, hca, tmul_zero] at h
  have hh := congrArg (TensorProduct.rid K L) h
  simp at hh
