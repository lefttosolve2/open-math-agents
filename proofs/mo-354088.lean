import OMAStatements.S_mo_354088

open scoped BigOperators NumberField

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  dsimp only
  let R := 𝓞 K
  let F := Fin d → R
  let Q := (i : Fin d) → R ⧸ I i
  let S := {N : Submodule R F // Nonempty ((F ⧸ N) ≃ₗ[R] Q)}
  let b := Pi.basisFun R (Fin d)
  let eN : ∀ N : S, (F ⧸ N.1) ≃ₗ[R] Q := fun N => Classical.choice N.2
  have hmk : ∀ (M₁ M₂ : S) (h : M₁ = M₂) (x : F),
      eN M₁ (M₁.1.mkQ x) = eN M₂ (M₂.1.mkQ x) := by
    rintro M _ rfl x
    rfl
  let e₁ : (S × (Q ≃ₗ[R] Q)) ≃ {φ : F →ₗ[R] Q // Function.Surjective φ} :=
    { toFun := fun ⟨N, α⟩ =>
        ⟨((eN N).trans α).toLinearMap.comp N.1.mkQ,
          ((eN N).trans α).surjective.comp (Submodule.mkQ_surjective N.1)⟩
      invFun := fun ⟨φ, hφ⟩ =>
        let N : S := ⟨LinearMap.ker φ, ⟨φ.quotKerEquivOfSurjective hφ⟩⟩
        ⟨N, (eN N).symm.trans (φ.quotKerEquivOfSurjective hφ)⟩
      left_inv := by
        rintro ⟨N, α⟩
        let φ : F →ₗ[R] Q := ((eN N).trans α).toLinearMap.comp N.1.mkQ
        have hφ : Function.Surjective φ :=
          ((eN N).trans α).surjective.comp (Submodule.mkQ_surjective N.1)
        have hker : LinearMap.ker φ = N.1 := by
          ext x
          simp [φ]
        let N' : S := ⟨LinearMap.ker φ, ⟨φ.quotKerEquivOfSurjective hφ⟩⟩
        have hN : N' = N := Subtype.ext hker
        refine Prod.ext hN ?_
        apply LinearEquiv.ext
        intro q
        obtain ⟨x, rfl⟩ : ∃ x : F, eN N' ((LinearMap.ker φ).mkQ x) = q := by
          obtain ⟨y, rfl⟩ := (eN N').surjective q
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker φ) y
          exact ⟨x, rfl⟩
        change (φ.quotKerEquivOfSurjective hφ) ((eN N').symm (eN N' ((LinearMap.ker φ).mkQ x))) =
          α (eN N' ((LinearMap.ker φ).mkQ x))
        rw [(eN N').symm_apply_apply]
        change (φ.quotKerEquivOfSurjective hφ) (Submodule.Quotient.mk x) = _
        rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
        change α (eN N (N.1.mkQ x)) = α (eN N' ((LinearMap.ker φ).mkQ x))
        rw [hmk N' N hN x]
      right_inv := by
        rintro ⟨φ, hφ⟩
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        let N : S := ⟨LinearMap.ker φ, ⟨φ.quotKerEquivOfSurjective hφ⟩⟩
        change (φ.quotKerEquivOfSurjective hφ) ((eN N).symm (eN N ((LinearMap.ker φ).mkQ x))) = φ x
        rw [(eN N).symm_apply_apply]
        change (φ.quotKerEquivOfSurjective hφ) (Submodule.Quotient.mk x) = φ x
        exact LinearMap.quotKerEquivOfSurjective_apply_mk φ hφ x }
  have hrange : ∀ φ : F →ₗ[R] Q,
      LinearMap.range φ = Submodule.span R (Set.range (fun i => φ (b i))) := by
    intro φ
    rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  let e₂ : {φ : F →ₗ[R] Q // Function.Surjective φ} ≃
      {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} :=
    { toFun := fun ⟨φ, hφ⟩ =>
        ⟨fun i => φ (b i), by
          rw [← hrange φ, LinearMap.range_eq_top.mpr hφ]⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨b.constr R v, by
          rw [← LinearMap.range_eq_top, hrange]
          have hfun : (fun i => b.constr R v (b i)) = v := by
            funext i
            exact b.constr_basis R v i
          rw [hfun, hv]⟩
      left_inv := by
        rintro ⟨φ, hφ⟩
        apply Subtype.ext
        apply b.ext
        intro i
        exact b.constr_basis R (fun j => φ (b j)) i
      right_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        funext i
        exact b.constr_basis R v i }
  calc
    Cardinal.mk S * Cardinal.mk (Q ≃ₗ[R] Q)
        = Cardinal.mk (S × (Q ≃ₗ[R] Q)) := by simp [Cardinal.mk_prod]
    _ = Cardinal.mk {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} :=
        Cardinal.mk_congr (e₁.trans e₂)
