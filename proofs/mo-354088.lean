import OMAStatements.S_mo_354088

namespace OMA.Aux

universe u

variable {R M Q : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

noncomputable def fiberEquiv (N : Submodule R M) :
    {f : {f : M →ₗ[R] Q // Function.Surjective f} // LinearMap.ker f.1 = N} ≃ ((M ⧸ N) ≃ₗ[R] Q) where
  toFun f := (Submodule.quotEquivOfEq _ _ f.2.symm).trans (f.1.1.quotKerEquivOfSurjective f.1.2)
  invFun e := ⟨⟨e.toLinearMap.comp N.mkQ, e.surjective.comp N.mkQ_surjective⟩, by
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩
  left_inv f := by
    obtain ⟨⟨f, hf⟩, h⟩ := f
    subst h
    apply Subtype.ext; apply Subtype.ext
    ext x
    simp [LinearMap.quotKerEquivOfSurjective_apply_mk]
  right_inv e := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp [LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem key :
    Cardinal.mk {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)} * Cardinal.mk (Q ≃ₗ[R] Q) =
      Cardinal.mk {f : M →ₗ[R] Q // Function.Surjective f} := by
  let g : {f : M →ₗ[R] Q // Function.Surjective f} → {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)} :=
    fun f => ⟨LinearMap.ker f.1, ⟨f.1.quotKerEquivOfSurjective f.2⟩⟩
  rw [← Cardinal.mk_congr (Equiv.sigmaFiberEquiv g), Cardinal.mk_sigma, ← Cardinal.sum_const']
  congr 1
  funext s
  obtain ⟨N, ⟨e₀⟩⟩ := s
  symm
  refine Cardinal.mk_congr ?_
  refine (Equiv.subtypeEquivRight (fun f => ?_)).trans ((fiberEquiv (Q := Q) N).trans
    { toFun := fun a => (e₀.symm.trans a), invFun := fun b => e₀.trans b,
      left_inv := fun a => by ext; simp, right_inv := fun b => by ext; simp })
  simp [g]

noncomputable def tuples (ι : Type u) [Fintype ι] [DecidableEq ι] :
    {v : ι → Q // Submodule.span R (Set.range v) = ⊤} ≃
      {f : (ι → R) →ₗ[R] Q // Function.Surjective f} where
  toFun v := ⟨Fintype.linearCombination R v.1,
    (span_range_eq_top_iff_surjective_fintypeLinearCombination R v.1).1 v.2⟩
  invFun f := ⟨fun i => f.1 (Pi.single i 1), by
    rw [span_range_eq_top_iff_surjective_fintypeLinearCombination]
    convert f.2
    ext x
    simp [Fintype.linearCombination_apply]⟩
  left_inv v := by
    ext i
    simp [Fintype.linearCombination_apply_single]
  right_inv f := by
    apply Subtype.ext
    ext i
    simp [Fintype.linearCombination_apply_single]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  simp only
  rw [OMA.Aux.key, Cardinal.mk_congr (OMA.Aux.tuples (Fin d))]
