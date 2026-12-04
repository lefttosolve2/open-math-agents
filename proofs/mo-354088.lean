import OMAStatements.S_mo_354088

open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  classical
  intro K _ _ d I _ R Q
  let P := Fin d → R
  let S := {N : Submodule R P // Nonempty ((P ⧸ N) ≃ₗ[R] Q)}
  let Y := {f : P →ₗ[R] Q // Function.Surjective f}
  let e (N : S) : (P ⧸ N.1) ≃ₗ[R] Q := Classical.choice N.2
  let F (z : S × (Q ≃ₗ[R] Q)) : Y :=
    ⟨((e z.1).trans z.2).toLinearMap.comp z.1.1.mkQ,
      ((e z.1).trans z.2).surjective.comp z.1.1.mkQ_surjective⟩
  have ker (N : S) (a : Q ≃ₗ[R] Q) : (F (N,a)).1.ker = N.1 := by
    change (((e N).trans a).toLinearMap.comp N.1.mkQ).ker = _
    rw [LinearEquiv.ker_comp,Submodule.ker_mkQ]
  have inj : Function.Injective F := by
    rintro ⟨N,a⟩ ⟨N',a'⟩ h
    have eqN := congrArg (fun y : Y => y.1.ker) h
    simp only [ker] at eqN
    have : N = N' := Subtype.ext eqN
    subst N'
    congr 1
    apply LinearEquiv.ext
    intro q
    obtain ⟨u,rfl⟩ := (e N).surjective q
    obtain ⟨x,rfl⟩ := N.1.mkQ_surjective u
    exact congrArg (fun y : Y => y.1 x) h
  have sur : Function.Surjective F := by
    rintro ⟨f,hf⟩
    let iso := f.quotKerEquivOfSurjective hf
    let N : S := ⟨f.ker,⟨iso⟩⟩
    refine ⟨⟨N,(e N).symm.trans iso⟩,Subtype.ext ?_⟩
    apply LinearMap.ext
    intro x
    change iso ((e N).symm ((e N) (Submodule.Quotient.mk x))) = f x
    rw [LinearEquiv.symm_apply_apply]
    exact f.quotKerEquivOfSurjective_apply_mk hf x
  let b := Pi.basisFun R (Fin d)
  let w : {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} ≃ Y :=
    (b.constr (M' := Q) R).toEquiv.subtypeEquiv (fun v => by
      change _ ↔ Function.Surjective (b.constr R v)
      rw [← LinearMap.range_eq_top,b.constr_range])
  simpa [Cardinal.mk_prod] using Cardinal.mk_congr ((Equiv.ofBijective F ⟨inj,sur⟩).trans w.symm)
