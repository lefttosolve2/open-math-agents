import OMAStatements.S_mo_167379

namespace OMA.X_mo_167379

open Matrix LinearMap

lemma sameRange {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (f g : V →ₗ[ℝ] W)
    (h : LinearMap.range g = LinearMap.range f) :
    ∃ e : V ≃ₗ[ℝ] V, ∀ x, f (e x) = g x := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl f.ker
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl g.ker
  have hn : Module.finrank ℝ g.ker = Module.finrank ℝ f.ker := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    rw [h] at hg
    omega
  let ek : g.ker ≃ₗ[ℝ] f.ker := LinearEquiv.ofFinrankEq _ _ hn
  let cf := f.kerComplementEquivRange hC.symm
  let cg := g.kerComplementEquivRange hD.symm
  let u := LinearEquiv.ofEq (LinearMap.range g) (LinearMap.range f) h
  let ec : D ≃ₗ[ℝ] C := cg.trans (u.trans cf.symm)
  have hc (d : D) : f (ec d) = g d := by
    have hd := congrArg Subtype.val (cf.apply_symm_apply (u (cg d)))
    exact hd
  let ef := f.ker.prodEquivOfIsCompl C hC
  let eg := g.ker.prodEquivOfIsCompl D hD
  refine ⟨eg.symm.trans ((LinearEquiv.prodCongr ek ec).trans ef), ?_⟩
  intro x
  obtain ⟨⟨k, d⟩, rfl⟩ := eg.surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
  change f (ef (ek k, ec d)) = g (eg (k, d))
  rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add, map_add,
    (ek k).property, k.property, hc]

lemma span_rows_eq_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range M.row) = LinearMap.range Mᵀ.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.col_transpose]

lemma invariant_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsUnit P) :
    Submodule.span ℝ (Set.range (P * M).row) = Submodule.span ℝ (Set.range M.row) := by
  have hs : Function.Surjective (Pᵀ.mulVecLin) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_transpose P).mpr hP)
  rw [span_rows_eq_range, span_rows_eq_range, Matrix.transpose_mul, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]

lemma realize_rows {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (h : Submodule.span ℝ (Set.range N.row) = Submodule.span ℝ (Set.range M.row)) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧ N = P * M := by
  rw [span_rows_eq_range, span_rows_eq_range] at h
  obtain ⟨e, he⟩ := sameRange Mᵀ.mulVecLin Nᵀ.mulVecLin h
  let Q : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.toLinearMap
  have hq : Q.mulVecLin = e.toLinearMap :=
    Matrix.toLin'_toMatrix' e.toLinearMap
  have hu : IsUnit Q :=
    Matrix.mulVec_surjective_iff_isUnit.mp (by
      change Function.Surjective Q.mulVecLin
      rw [hq]
      exact e.surjective)
  have hm : Nᵀ = Mᵀ * Q := by
    apply Matrix.toLin'.injective
    change Nᵀ.mulVecLin = (Mᵀ * Q).mulVecLin
    rw [Matrix.mulVecLin_mul, hq]
    exact LinearMap.ext fun x => (he x).symm
  refine ⟨Qᵀ, (Matrix.isUnit_transpose Q).mpr hu, ?_⟩
  rwa [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose]

end OMA.X_mo_167379

open OMA.X_mo_167379 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨P, hP, hEdge⟩
    exact ⟨(P * M).row, hEdge, invariant_rows M P hP⟩
  · rintro ⟨rows, hEdge, hSpan⟩
    let N : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    obtain ⟨P, hP, hN⟩ := realize_rows M N hSpan
    exact ⟨P, hP, fun i j => by rw [← hN]; exact hEdge i j⟩
