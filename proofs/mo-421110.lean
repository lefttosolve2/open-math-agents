import OMAStatements.S_mo_421110

open OMA.S_mo_421110
open Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology

namespace OMA.P_mo_421110

noncomputable def signR (a : ℝ) : ℤ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

lemma signR_mul (a b : ℝ) : signR (a * b) = signR a * signR b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [signR, *, not_lt_of_ge, le_of_lt, mul_pos, mul_pos_of_neg_of_neg,
      mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos]

lemma sign_coprod {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b c : Basis (Fin 2) ℝ Plane) (d : Basis (Fin 4) ℝ W)
    (A V : Plane →ₗ[ℝ] W) (D : Plane →ₗ[ℝ] Plane) :
    localSign ((b.prod b).reindex finSumFinEquiv) d (A.coprod (A + V.comp D)) =
      localSign ((b.prod c).reindex finSumFinEquiv) d (A.coprod V) * localSign b c D := by
  let Q : (Plane × Plane) →ₗ[ℝ] (Plane × Plane) :=
    (LinearMap.id.coprod LinearMap.id).prod (D.comp (LinearMap.snd ℝ Plane Plane))
  have hQ : A.coprod (A + V.comp D) = (A.coprod V).comp Q := by
    apply LinearMap.ext
    intro z
    simp [Q, LinearMap.coprod_apply, map_add, add_assoc]
  let E : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let M := LinearMap.toMatrix ((b.prod b).reindex E) ((b.prod c).reindex E) Q
  have hM : M.submatrix E E = Matrix.fromBlocks 1 1 0 (LinearMap.toMatrix b c D) := by
    ext (i | i) (j | j) <;>
      simp [M, Q, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        LinearMap.coprod_apply, Matrix.one_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hd : M.det = (LinearMap.toMatrix b c D).det := by
    rw [← Matrix.det_submatrix_equiv_self E M, hM, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
  unfold localSign
  rw [hQ, LinearMap.toMatrix_comp _ ((b.prod c).reindex E), Matrix.det_mul]
  change signR (_ * M.det) = signR _ * signR _
  rw [hd, signR_mul]

end OMA.P_mo_421110

open OMA.P_mo_421110

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_421110.main := by
  classical
  intro S X _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ _ _ _ _ oS oX f hf hf_interior
    tube htube_smooth htube_inverse htube_interior htube_zero s hs_smooth hs_small hs_transverse
  dsimp only
  let g := fun x ↦ tube (TotalSpace.mk' Plane x (s x))
  have hm (x : S) : TotalSpace.mk' Plane x (s x) ∈ tube.source := by
    simpa using hs_small x 1 (by simp)
  have heq (p : S × S) (hp : f p.1 = g p.2) : p.1 = p.2 ∧ s p.2 = 0 := by
    have h := tube.injOn (htube_zero p.1).1 (hm p.2)
      ((htube_zero p.1).2.trans hp)
    have hh : p.1 = p.2 := congrArg TotalSpace.proj h
    rcases p with ⟨x,y⟩
    dsimp at hh ⊢
    subst x
    exact ⟨rfl, (TotalSpace.mk_injective y h).symm⟩
  let e : {x : S // s x = 0} ≃ {p : S × S // f p.1 = g p.2} :=
    { toFun := fun x ↦ ⟨(x.val, x.val), by
        change f x.val = tube (TotalSpace.mk' Plane x.val (s x.val))
        rw [x.property, (htube_zero x.val).2]⟩
      invFun := fun p ↦ ⟨p.val.2, (heq p.val p.property).2⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext (heq p.val p.property).1.symm rfl) }
  left
  change intersectionNumber oS oX f g = normalChernNumber oS oX f tube s
  unfold intersectionNumber normalChernNumber
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro p
  let x : S := p.val
  have hx : s x = 0 := p.property
  let t := trivializationAt Plane N x
  have hx' : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt Plane N x
  let F : S × Plane → X := tube ∘ t.toOpenPartialHomeomorph.symm
  let h : S → Plane := fun y ↦ (t (TotalSpace.mk' Plane y (s y))).2
  have ht (y : S) (hy : y ∈ t.baseSet) (v : Plane) :
      t.toOpenPartialHomeomorph.symm (y,v) =
        TotalSpace.mk' Plane y (t.symmL ℝ y v) := by
    rw [t.symmL_apply hy]
    exact (t.mk_symm hy v).symm
  have ht0 : t.toOpenPartialHomeomorph.symm (x, (0 : Plane)) =
      TotalSpace.mk' Plane x (0 : N x) := by rw [ht x hx', map_zero]
  have hF : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x,0) := by
    have ht' : ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
        t.toOpenPartialHomeomorph.symm (x, (0 : Plane)) :=
      (t.contMDiffOn_symm (IB := 𝓡 2)).contMDiffAt
        (t.open_target.mem_nhds (t.mem_target.mpr hx'))
    have hs0 : t.toOpenPartialHomeomorph.symm (x, (0 : Plane)) ∈ tube.source := by
      rw [ht0]; exact (htube_zero x).1
    have htu := htube_smooth.contMDiffAt (tube.open_source.mem_nhds hs0)
    exact (htu.comp (x,0) ht').mdifferentiableAt (by simp)
  have hh0 : h x = 0 := by
    change (t (TotalSpace.mk' Plane x (s x))).2 = 0
    rw [hx, t.apply_eq_prod_continuousLinearEquivAt ℝ x hx', map_zero]
  have hh : MDifferentiableAt (𝓡 2) (𝓡 2) h x :=
    ((t.contMDiffAt_section_iff (IB := 𝓡 2) hx').mp (hs_smooth x)).mdifferentiableAt (by simp)
  have hfe : (fun y ↦ F (y,0)) =ᶠ[𝓝 x] f := by
    filter_upwards [t.open_baseSet.mem_nhds hx'] with y hy
    change tube (t.toOpenPartialHomeomorph.symm (y,0)) = f y
    rw [ht y hy, map_zero, (htube_zero y).2]
  have hge : (fun y ↦ F (y,h y)) =ᶠ[𝓝 x] g := by
    filter_upwards [t.open_baseSet.mem_nhds hx'] with y hy
    change tube (t.toOpenPartialHomeomorph.symm (y,h y)) =
      tube (TotalSpace.mk' Plane y (s y))
    rw [ht y hy, t.symmL_apply hy]
    congr 2
    exact t.symm_apply_apply_mk hy (s y)
  have hv : (fun v : Plane ↦ F (x,v)) =
      (fun v : Plane ↦ tube (TotalSpace.mk' Plane x (t.symmL ℝ x v))) := by
    funext v
    exact congrArg tube (ht x hx' v)
  have hdf := hfe.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ 4)
  have hdg := hge.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ 4)
  erw [show (fun y ↦ F (y,h y)) = F ∘ (fun y ↦ (y,h y)) from rfl,
    mfderiv_comp_of_eq hF (mdifferentiableAt_id.prodMk hh) (by simp [hh0]),
    mfderiv_prodMk mdifferentiableAt_id hh, mfderiv_id] at hdg
  let A : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap
  let B : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4) g x).toLinearMap
  let V : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 2) (𝓡∂ 4) (fun v : Plane ↦ tube (TotalSpace.mk' Plane x (t.symmL ℝ x v))) 0).toLinearMap
  let D : Plane →ₗ[ℝ] Plane := (sectionDerivative s x).toLinearMap
  have hder : B = A + V.comp D := by
    apply LinearMap.ext
    intro u
    change mfderiv (𝓡 2) (𝓡∂ 4) g x u = _
    erw [← hdg]
    have hpt : (id x, h x) = (x, (0 : Plane)) := by simp [hh0]
    erw [hpt]
    change mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x,0) (u,mfderiv (𝓡 2) (𝓡 2) h x u) = _
    erw [mfderiv_prod_eq_add_apply hF, hdf, hv]
    rfl
  let b : Basis (Fin 2) ℝ Plane := orientedBasis (oS.fiber x)
  let c : Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let d : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := orientedBasis (oX.fiber (f x))
  change localSign ((b.prod b).reindex finSumFinEquiv) d (A.coprod B) =
    localSign ((b.prod c).reindex finSumFinEquiv) d (A.coprod V) * localSign b c D
  rw [hder]
  exact sign_coprod _ _ _ _ _ _
