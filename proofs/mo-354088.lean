import OMAStatements.S_mo_354088

open OMA.S_mo_354088
open scoped BigOperators

open scoped NumberField

private noncomputable def quotientKernels {R M Q : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] :
    (Σ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)},
      (M ⧸ N.val) ≃ₗ[R] Q) ≃ {f : M →ₗ[R] Q // Function.Surjective f} := by
  let map (p : Σ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)},
      (M ⧸ N.val) ≃ₗ[R] Q) : {f : M →ₗ[R] Q // Function.Surjective f} :=
    ⟨p.2.toLinearMap.comp p.1.val.mkQ, p.2.surjective.comp (Submodule.mkQ_surjective _)⟩
  have ker (N : Submodule R M) (e : (M ⧸ N) ≃ₗ[R] Q) :
      LinearMap.ker (e.toLinearMap.comp N.mkQ) = N := by
    rw [LinearMap.ker_comp_of_ker_eq_bot N.mkQ e.ker, Submodule.ker_mkQ]
  apply Equiv.ofBijective map
  constructor
  · rintro ⟨⟨N, hN⟩, e⟩ ⟨⟨P, hP⟩, g⟩ h
    have hm : e.toLinearMap.comp N.mkQ = g.toLinearMap.comp P.mkQ :=
      congrArg Subtype.val h
    have hNP : N = P := (ker N e).symm.trans ((congrArg LinearMap.ker hm).trans (ker P g))
    subst P
    have heg : e = g := by
      ext y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N y
      exact LinearMap.congr_fun hm x
    subst g
    rfl
  · rintro ⟨f, hf⟩
    let e := f.quotKerEquivOfSurjective hf
    refine ⟨⟨⟨LinearMap.ker f, ⟨e⟩⟩, e⟩, ?_⟩
    apply Subtype.ext
    ext x
    exact f.quotKerEquivOfSurjective_apply_mk hf x

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  let R := 𝓞 K
  let Q := (i : Fin d) → R ⧸ I i
  let M := Fin d → R
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)}
  let G := {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤}
  let b : Module.Basis (Fin d) R M := Pi.basisFun R (Fin d)
  let c : (Fin d → Q) ≃ₗ[R] (M →ₗ[R] Q) := b.constr R
  have gen (v : Fin d → Q) : Submodule.span R (Set.range v) = ⊤ ↔ Function.Surjective (c v) := by
    rw [← LinearMap.range_eq_top]
    have hv : (c v) '' Set.range b = Set.range v := by
      rw [← Set.range_comp]
      congr 1
      funext i
      exact b.constr_basis R v i
    rw [← hv, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  let eGen : G ≃ {f : M →ₗ[R] Q // Function.Surjective f} :=
    Equiv.subtypeEquiv c.toEquiv gen
  classical
  let eAuto (N : S) : ((M ⧸ N.val) ≃ₗ[R] Q) ≃ (Q ≃ₗ[R] Q) :=
    let e := Classical.choice N.property
    { toFun := fun f => e.symm.trans f
      invFun := fun f => e.trans f
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  let e : G ≃ S × (Q ≃ₗ[R] Q) :=
    eGen.trans (quotientKernels.symm.trans (Equiv.sigmaEquivProdOfEquiv eAuto))
  change Cardinal.mk S * Cardinal.mk (Q ≃ₗ[R] Q) = Cardinal.mk G
  have hprod : Cardinal.mk (S × (Q ≃ₗ[R] Q)) = Cardinal.mk S * Cardinal.mk (Q ≃ₗ[R] Q) := by
    simp
  rw [← hprod]
  exact Cardinal.mk_congr e.symm
