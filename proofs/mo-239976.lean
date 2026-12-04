import OMAStatements.S_mo_239976

namespace OMA.X_mo_239976

open Polynomial IntermediateField OMA.S_mo_239976

theorem isIntegral_of_root (p : ℚ[X]) (lo hi : ℚ) (x : ℝ) (h : specifiedRoot p lo hi x) :
    IsIntegral ℚ x := by
  obtain ⟨hirr, -, -, hroot, -⟩ := h
  exact isAlgebraic_iff_isIntegral.mp ⟨p, hirr.ne_zero, hroot⟩

end OMA.X_mo_239976

open Polynomial IntermediateField OMA.S_mo_239976 OMA.X_mo_239976 in
theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hint : ∀ y ∈ Set.range x, IsIntegral ℚ y := by
    rintro _ ⟨i, rfl⟩; exact isIntegral_of_root _ _ _ _ (hx i)
  set K : IntermediateField ℚ ℝ := adjoin ℚ (Set.range x) with hK
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hαi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  set pb := adjoin.powerBasis hαi with hpb
  set θ : ℝ := (α : ℝ) with hθ
  have hmin : minpoly ℚ θ = minpoly ℚ α := minpoly.algHom_eq K.val Subtype.val_injective α
  -- the linear map from coordinates to reals
  let φ : (Fin pb.dim → ℚ) →ₗ[ℚ] ℝ :=
    (K.val.toLinearMap ∘ₗ (ℚ⟮α⟯).val.toLinearMap) ∘ₗ pb.basis.equivFun.symm.toLinearMap
  have hφ : ∀ c : Fin pb.dim → ℚ, φ c = ∑ j : Fin pb.dim, (c j : ℝ) * θ ^ j.val := by
    intro c
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      AlgHom.toLinearMap_apply]
    rw [Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, map_mul, map_mul]
    congr 1
    rw [PowerBasis.coe_basis]
    simp only [map_pow]
    have hg : K.val (ℚ⟮α⟯.val pb.gen) = θ := by
      simp only [hpb, adjoin.powerBasis_gen]
      rfl
    rw [hg]
  have hφinj : Function.Injective φ := by
    intro a b hab
    have := hab
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this
    exact pb.basis.equivFun.symm.injective (Subtype.val_injective (Subtype.val_injective this))
  have hmem : ∀ i, (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : K) ∈ ℚ⟮α⟯ := by
    intro i; rw [hα]; trivial
  let z : Fin n → ℚ⟮α⟯ := fun i => ⟨⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩, hmem i⟩
  let C : Matrix (Fin n) (Fin pb.dim) ℚ := fun i => pb.basis.equivFun (z i)
  have hxC : ∀ i, x i = φ (C i) := by
    intro i
    simp only [φ, C, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨θ, pb.dim, C, ?_, ?_, ?_, ?_⟩
  · exact (isIntegral_algHom_iff K.val Subtype.val_injective).mpr hαi
  · rw [hmin]; rfl
  · intro i; rw [hxC i, hφ]
  · have hx' : x = φ ∘ C.row := by funext i; exact hxC i
    rw [hx', LinearMap.linearIndependent_iff_of_injOn φ hφinj.injOn]
    constructor
    · intro h; simpa using h.rank_matrix
    · intro h
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, h]
      simp
