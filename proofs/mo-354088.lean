import OMAStatements.S_mo_354088
import Mathlib

universe u v w

section
variable (R : Type u) [Ring R] (M : Type v) (Q : Type w) [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

noncomputable def OMA.auxF
    (p : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)} × (Q ≃ₗ[R] Q)) : M →ₗ[R] Q :=
  p.2.toLinearMap ∘ₗ (Classical.choice p.1.2).toLinearMap ∘ₗ p.1.1.mkQ

theorem OMA.auxF_ker (p : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)} × (Q ≃ₗ[R] Q)) :
    LinearMap.ker (OMA.auxF R M Q p) = p.1.1 := by
  ext x
  simp [OMA.auxF]

theorem OMA.auxF_inj : Function.Injective (OMA.auxF R M Q) := by
  rintro ⟨N, α⟩ ⟨N', α'⟩ h
  have hN : N = N' := by
    apply Subtype.ext
    have := congrArg LinearMap.ker h
    rwa [OMA.auxF_ker, OMA.auxF_ker] at this
  subst hN
  have hα : α = α' := by
    apply LinearEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := (Classical.choice N.2).surjective q
    obtain ⟨x, rfl⟩ := N.1.mkQ_surjective y
    exact LinearMap.congr_fun h x
  rw [hα]

theorem OMA.auxF_range :
    Set.range (OMA.auxF R M Q) = {φ : M →ₗ[R] Q | Function.Surjective φ} := by
  ext φ
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2.surjective.comp ((Classical.choice p.1.2).surjective.comp p.1.1.mkQ_surjective)
  · intro hφ
    let N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)} :=
      ⟨LinearMap.ker φ, ⟨φ.quotKerEquivOfSurjective hφ⟩⟩
    refine ⟨(N, (Classical.choice N.2).symm.trans (φ.quotKerEquivOfSurjective hφ)), ?_⟩
    ext x
    simp [OMA.auxF, N]

end

theorem OMA.aux_main (R : Type) [CommRing R] (d : ℕ) (Q : Type) [AddCommGroup Q] [Module R Q] :
    Cardinal.mk {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} *
      Cardinal.mk (Q ≃ₗ[R] Q) =
    Cardinal.mk {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} := by
  rw [Cardinal.mul_def]
  have e1 : ({N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} ×
      (Q ≃ₗ[R] Q)) ≃ {φ : (Fin d → R) →ₗ[R] Q // Function.Surjective φ} :=
    (Equiv.ofInjective _ (OMA.auxF_inj R (Fin d → R) Q)).trans
      (Equiv.setCongr (OMA.auxF_range R (Fin d → R) Q))
  have e2 : {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} ≃
      {φ : (Fin d → R) →ₗ[R] Q // Function.Surjective φ} :=
    Equiv.subtypeEquiv ((Pi.basisFun R (Fin d)).constr ℕ).toEquiv (by
      intro v
      rw [← LinearMap.range_eq_top, ← Module.Basis.constr_range (Pi.basisFun R (Fin d)) ℕ]
      rfl)
  exact Cardinal.mk_congr (e1.trans e2.symm)

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  exact OMA.aux_main _ d _
