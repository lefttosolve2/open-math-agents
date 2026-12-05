import OMAStatements.S_mo_167379

open Matrix LinearMap

private theorem splitMap {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ e : E ≃ₗ[ℝ] (range f × ker f), ∀ x, ((e x).1 : F) = f x := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ker f)
  let g := (ker f).projectionOnto Q hQ
  have hg : range g = ⊤ := Submodule.range_projectionOnto hQ
  have hk : IsCompl (ker f.rangeRestrict) (ker g) := by
    simpa [g, Submodule.ker_projectionOnto] using hQ
  refine ⟨equivProdOfSurjectiveOfIsCompl _ _ f.range_rangeRestrict hg hk, ?_⟩
  intro x
  rfl

private theorem precomposeEquiv {E F : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (f g : E →ₗ[ℝ] F) (hr : range f = range g) :
    ∃ e : E ≃ₗ[ℝ] E, ∀ x, f (e x) = g x := by
  obtain ⟨ef, hf⟩ := splitMap f
  obtain ⟨eg, hg⟩ := splitMap g
  have hk : Module.finrank ℝ (ker g) = Module.finrank ℝ (ker f) := by
    have hf' := f.finrank_range_add_finrank_ker
    have hg' := g.finrank_range_add_finrank_ker
    rw [hr] at hf'
    omega
  let e := LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ hr.symm)
    (LinearEquiv.ofFinrankEq _ _ hk)
  refine ⟨eg.trans (e.trans ef.symm), fun x => ?_⟩
  rw [← hf, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ef.apply_symm_apply]
  exact hg x

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  classical
  intro m n M edge
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨(P * M).row, h, ?_⟩
    rw [← range_vecMulLinear, ← range_vecMulLinear]
    change range (P * M).toLinearMapRight' = range M.toLinearMapRight'
    rw [toLinearMapRight'_mul]
    refine range_comp_of_range_eq_top _ ?_
    exact range_eq_top.mpr (vecMul_surjective_iff_isUnit.mpr hP)
  · rintro ⟨rows, he, hr⟩
    let N : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    have hnr : range M.vecMulLinear = range N.vecMulLinear := by
      rw [range_vecMulLinear, range_vecMulLinear]
      exact hr.symm
    obtain ⟨e, heq⟩ := precomposeEquiv M.vecMulLinear N.vecMulLinear hnr
    let P : Matrix (Fin m) (Fin m) ℝ := (Matrix.toLinearMapRight' (R := ℝ)).symm e.toLinearMap
    have hP : P.vecMulLinear = e.toLinearMap :=
      (Matrix.toLinearMapRight' (R := ℝ)).apply_symm_apply _
    have hPN : P * M = N := by
      apply (Matrix.toLinearMapRight' (R := ℝ)).injective
      rw [toLinearMapRight'_mul]
      change M.vecMulLinear.comp P.vecMulLinear = N.vecMulLinear
      rw [hP]
      exact LinearMap.ext heq
    refine ⟨P, ?_, ?_⟩
    · apply vecMul_injective_iff_isUnit.mp
      change Function.Injective P.vecMulLinear
      rw [hP]
      exact e.injective
    · simpa [hPN, N] using he
