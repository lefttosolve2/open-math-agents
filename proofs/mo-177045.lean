import OMAStatements.S_mo_177045

open OMA.S_mo_177045

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m n k l _ M R C I hdet
  set A := M.submatrix R C with hA
  have hli : LinearIndependent ℂ A.row := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have htop : Submodule.span ℂ (Set.range A.row) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  let P : (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ) := LinearMap.funLeft ℂ ℂ I
  let v : Fin l → (Fin k → ℂ) := fun i => P (A.row i)
  have hv : Submodule.span ℂ (Set.range v) = ⊤ := by
    have h1 : Set.range v = P '' Set.range A.row := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.funLeft_surjective_of_injective _ _ _ I.injective
  obtain ⟨κ, a, ha, hsp, hli2⟩ := exists_linearIndependent' ℂ v
  let bas : Module.Basis κ ℂ (Fin k → ℂ) := Module.Basis.mk hli2 (by rw [hsp, hv])
  let e : Fin k ≃ κ := (Pi.basisFun ℂ (Fin k)).indexEquiv bas
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hrows : LinearIndependent ℂ (M.submatrix (R ∘ (a ∘ e)) (C ∘ I)).row := by
    have : (M.submatrix (R ∘ (a ∘ e)) (C ∘ I)).row = (v ∘ a) ∘ e := by
      funext j j'
      rfl
    rw [this]
    exact hli2.comp e e.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
