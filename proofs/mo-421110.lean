import OMAStatements.S_mo_421110

/-
Crux. For all topological spaces S and X with charted spaces over Plane and
EuclideanHalfSpace 4 respectively and IsManifold instances of order ∞ for 𝓡 2
and 𝓡∂ 4 respectively, for all N : S → Type* with additive commutative group and
real module fibers, topologies on each fiber and on TotalSpace Plane N, and
instances FiberBundle Plane N, VectorBundle ℝ Plane N and
ContMDiffVectorBundle ∞ Plane N (𝓡 2), take any f : S → X and
tube : OpenPartialHomeomorph (TotalSpace Plane N) X. Assume tube is ContMDiffOn
from (𝓡 2).prod (𝓡 2) to 𝓡∂ 4 of order ∞ on tube.source, and for every y : S
the zero vector at y belongs to tube.source and maps to f y. For every section
s : (y : S) → N y whose total-space map is ContMDiff of order ∞ from 𝓡 2 to
(𝓡 2).prod (𝓡 2), and every x : S with s x = 0, set
g y = tube (TotalSpace.mk' Plane y (s y)). If V is the manifold derivative at
0 of v ↦ tube (TotalSpace.mk' Plane x ((trivializationAt Plane N x).symmL ℝ x v)),
then mfderiv (𝓡 2) (𝓡∂ 4) g x equals mfderiv (𝓡 2) (𝓡∂ 4) f x plus V composed
with sectionDerivative s x, viewed as linear maps.
-/

open Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology

namespace OMA.S_mo_421110

section Derivative

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace Plane S] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ X]
  {N : S → Type*} [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)]
  [TopologicalSpace (TotalSpace Plane N)] [∀ x, TopologicalSpace (N x)]
  [FiberBundle Plane N] [VectorBundle ℝ Plane N]
  [ContMDiffVectorBundle ∞ Plane N (𝓡 2)]

private theorem pushOff_derivative_at_zero
    (f : S → X) (tube : OpenPartialHomeomorph (TotalSpace Plane N) X)
    (htube_smooth : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube tube.source)
    (htube_zero : ∀ y, TotalSpace.mk' Plane y (0 : N y) ∈ tube.source ∧
      tube (TotalSpace.mk' Plane y (0 : N y)) = f y)
    (s : (y : S) → N y)
    (hs_smooth : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun y ↦ TotalSpace.mk' Plane y (s y)))
    (x : S) (hsx : s x = 0) :
    let g := fun y ↦ tube (TotalSpace.mk' Plane y (s y))
    let A : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap
    let V : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4)
      (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
        ((trivializationAt Plane N x).symmL ℝ x v))) 0).toLinearMap
    let D : Plane →ₗ[ℝ] Plane := (sectionDerivative s x).toLinearMap
    (mfderiv (𝓡 2) (𝓡∂ 4) g x).toLinearMap = A + V.comp D := by
  let e := trivializationAt Plane N x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt Plane N x
  letI : MemTrivializationAtlas e := by
    dsimp [e]
    infer_instance
  let F : S × Plane → X := tube ∘ e.toOpenPartialHomeomorph.symm
  let u : S → Plane := fun y ↦ (e (TotalSpace.mk' Plane y (s y))).2
  have hcoords (y : S) (hy : y ∈ e.baseSet) (v : Plane) :
      e.toOpenPartialHomeomorph.symm (y, v) =
        TotalSpace.mk' Plane y (e.symmL ℝ y v) := by
    rw [e.symmL_apply hy]
    exact (e.mk_symm hy v).symm
  have hzero (y : S) (hy : y ∈ e.baseSet) :
      e.toOpenPartialHomeomorph.symm (y, 0) = TotalSpace.mk' Plane y (0 : N y) := by
    rw [hcoords y hy, map_zero]
  have hu0 : u x = 0 := by
    dsimp only [u]
    rw [hsx]
    exact congrArg Prod.snd (e.zeroSection (R := ℝ) hx)
  have hF : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (x, 0) := by
    have he : ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
        e.toOpenPartialHomeomorph.symm (x, 0) :=
      e.contMDiffOn_symm.contMDiffAt
        (e.toOpenPartialHomeomorph.open_target.mem_nhds (e.mem_target.mpr hx))
    have ht : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube
        (e.toOpenPartialHomeomorph.symm (x, 0)) :=
      htube_smooth.contMDiffAt (tube.open_source.mem_nhds (by
        rw [hzero x hx]
        exact (htube_zero x).1))
    exact ht.comp (x, 0) he
  have hu : ContMDiffAt (𝓡 2) (𝓡 2) ∞ u x :=
    (e.contMDiffAt_section_iff hx).mp hs_smooth.contMDiffAt
  let DF : Plane × Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, 0)
  have hDF : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, 0) DF :=
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDFg : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, u x) DF := by
    rw [hu0]
    exact hDF
  have hDu : HasMFDerivAt (𝓡 2) (𝓡 2) u x (sectionDerivative s x) :=
    (hu.mdifferentiableAt (by simp)).hasMFDerivAt
  have hi := hasMFDerivAt_id (I := 𝓡 2) x
  have h0 := hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡 2) (0 : Plane) x
  have hxconst := hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡 2) x (0 : Plane)
  have hf_eq : f =ᶠ[𝓝 x] F ∘ (fun y ↦ (id y, (0 : Plane))) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change f y = tube (e.toOpenPartialHomeomorph.symm (y, 0))
    rw [hzero y hy, (htube_zero y).2]
  have hg_eq : (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) =ᶠ[𝓝 x]
      F ∘ (fun y ↦ (id y, u y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hy' : TotalSpace.mk' Plane y (s y) ∈ e.source := e.mem_source.mpr hy
    change tube (TotalSpace.mk' Plane y (s y)) =
      tube (e.toOpenPartialHomeomorph.symm (y, u y))
    rw [show (y, u y) = e (TotalSpace.mk' Plane y (s y)) from e.mk_proj_snd hy',
      e.symm_apply_apply hy']
  have hv_eq : (fun v : Plane ↦ tube (TotalSpace.mk' Plane x (e.symmL ℝ x v))) =ᶠ[𝓝 0]
      F ∘ (fun v ↦ (x, id v)) := Filter.Eventually.of_forall fun v ↦ by
    change _ = tube (e.toOpenPartialHomeomorph.symm (x, v))
    rw [hcoords x hx v]
  have df := (hDF.comp x (hi.prodMk h0)).congr_of_eventuallyEq hf_eq
  have dg := (hDFg.comp x (hi.prodMk hDu)).congr_of_eventuallyEq hg_eq
  have hv := hxconst.prodMk (hasMFDerivAt_id (I := 𝓡 2) (0 : Plane))
  have dv := (hDF.comp (0 : Plane) hv).congr_of_eventuallyEq hv_eq
  dsimp only
  apply LinearMap.ext
  intro v
  change Plane at v
  rw [dg.mfderiv, df.mfderiv, dv.mfderiv]
  change DF (v, sectionDerivative s x v) = DF (v, 0) + DF (0, sectionDerivative s x v)
  have hp : ((v, (0 : Plane)) + ((0 : Plane), sectionDerivative s x v) : Plane × Plane) =
      (v, sectionDerivative s x v) :=
    Prod.ext (add_zero v) (zero_add (sectionDerivative s x v))
  exact (congrArg (fun p ↦ DF p) hp).symm.trans (DF.map_add _ _)

end Derivative

section Determinant

variable {U V W : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

private theorem sign_coprod_add_comp
    (a : Basis (Fin 2) ℝ U) (c : Basis (Fin 2) ℝ V) (b : Basis (Fin 4) ℝ W)
    (A : U →ₗ[ℝ] W) (V' : V →ₗ[ℝ] W) (D : U →ₗ[ℝ] V) :
    localSign ((a.prod a).reindex finSumFinEquiv) b (A.coprod (A + V'.comp D)) =
      localSign ((a.prod c).reindex finSumFinEquiv) b (A.coprod V') * localSign a c D := by
  let L : U × U →ₗ[ℝ] U × V :=
    (LinearMap.fst ℝ U U + LinearMap.snd ℝ U U).prod (D.comp (LinearMap.snd ℝ U U))
  have hcomp : A.coprod (A + V'.comp D) = (A.coprod V').comp L := by
    apply LinearMap.ext
    intro v
    simp [L, LinearMap.coprod_apply, add_assoc]
  have hblock : LinearMap.toMatrix (a.prod a) (a.prod c) L =
      Matrix.fromBlocks 1 1 0 (LinearMap.toMatrix a c D) := by
    ext (i | i) (j | j) <;>
      simp [L, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hreindex :
      LinearMap.toMatrix ((a.prod a).reindex finSumFinEquiv)
          ((a.prod c).reindex finSumFinEquiv) L =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (LinearMap.toMatrix (a.prod a) (a.prod c) L) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  have hdet : (LinearMap.toMatrix ((a.prod a).reindex finSumFinEquiv)
      ((a.prod c).reindex finSumFinEquiv) L).det = (LinearMap.toMatrix a c D).det := by
    rw [hreindex, Matrix.det_reindex_self, hblock, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
  have hmatrix :
      LinearMap.toMatrix ((a.prod a).reindex finSumFinEquiv) b
          (A.coprod (A + V'.comp D)) =
        LinearMap.toMatrix ((a.prod c).reindex finSumFinEquiv) b (A.coprod V') *
          LinearMap.toMatrix ((a.prod a).reindex finSumFinEquiv)
            ((a.prod c).reindex finSumFinEquiv) L := by
    rw [hcomp, LinearMap.toMatrix_comp _ ((a.prod c).reindex finSumFinEquiv)]
  have hsign (r : ℝ) : (↑(SignType.sign r) : ℤ) =
      if 0 < r then 1 else if r < 0 then -1 else 0 := by
    rw [sign_apply]
    split_ifs <;> rfl
  simp only [localSign, hmatrix, Matrix.det_mul, hdet, ← hsign, sign_mul, SignType.coe_mul]

end Determinant

end OMA.S_mo_421110

open OMA.S_mo_421110

theorem OMA.solution : type_of% @OMA.S_mo_421110.main := by
  intro S X _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ _ _ _ _
    oS oX f _ _ tube htube_smooth _ _ htube_zero s hs_smooth hs_small _ g
  left
  have hsection (x : S) : TotalSpace.mk' Plane x (s x) ∈ tube.source := by
    simpa only [one_smul] using hs_small x 1 (by simp)
  let intersections := {p : S × S // f p.1 = g p.2}
  let zeros := {x : S // s x = 0}
  have diagonal (p : intersections) : p.val.1 = p.val.2 ∧ s p.val.2 = 0 := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    have h := tube.injOn (htube_zero x).1 (hsection y) ((htube_zero x).2.trans hp)
    have hxy : x = y := congrArg TotalSpace.proj h
    subst y
    exact ⟨rfl, (TotalSpace.mk_inj.mp h).symm⟩
  let e : zeros ≃ intersections :=
    { toFun := fun z ↦ ⟨(z.val, z.val), by
        change f z.val = tube (TotalSpace.mk' Plane z.val (s z.val))
        rw [z.property, (htube_zero z.val).2]⟩
      invFun := fun p ↦ ⟨p.val.2, (diagonal p).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext (diagonal p).1.symm rfl) }
  unfold intersectionNumber normalChernNumber
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro z
  let x := z.val
  let a := orientedBasis (oS.fiber x)
  let b := orientedBasis (oX.fiber (f x))
  let c := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let A : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap
  let G : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 2) (𝓡∂ 4) g x).toLinearMap
  let V : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4)
    (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
      ((trivializationAt Plane N x).symmL ℝ x v))) 0).toLinearMap
  let D : Plane →ₗ[ℝ] Plane := (sectionDerivative s x).toLinearMap
  change localSign ((a.prod a).reindex finSumFinEquiv) b (A.coprod G) =
    localSign ((a.prod c).reindex finSumFinEquiv) b (A.coprod V) * localSign a c D
  have hG : G = A + V.comp D :=
    pushOff_derivative_at_zero f tube htube_smooth htube_zero s hs_smooth x z.property
  rw [hG]
  exact sign_coprod_add_comp a c b A V D


