import OMAStatements.S_mo_417225

/-
Crux (normalHomeomorph). For all universe levels u, v, w, z, take
E := PUnit.{u + 1}, F := ULift.{v} ℝ, N := PUnit.{w + 1}, M := ULift.{z} ℝ,
with the global charts below. Let i : N → M be the constant zero embedding.
Then ∃ Φ : NormalBundle (E := E) (F := F) i ≃ₜ F,
  ∀ (x : N) (r : F), Φ (normalQuotient (E := E) (F := F) i ⟨x, r⟩) = r.
-/

open scoped ContDiff Manifold Topology
open Manifold Topology OMA.S_mo_417225

universe u v w z

private abbrev PointModel := PUnit.{u + 1}
private abbrev LineModel := ULift.{v} ℝ
private abbrev Point := PUnit.{w + 1}
private abbrev Line := ULift.{z} ℝ

private def pointChart : Point.{w} ≃ₜ PointModel.{u} :=
  (Equiv.ofUnique _ _).toHomeomorphOfDiscrete

private def lineChart : Line.{z} ≃ₜ LineModel.{v} :=
  Homeomorph.ulift.trans Homeomorph.ulift.symm

local instance pointChartedSpace : ChartedSpace PointModel.{u} Point.{w} :=
  pointChart.toOpenPartialHomeomorph.singletonChartedSpace rfl

local instance lineChartedSpace : ChartedSpace LineModel.{v} Line.{z} :=
  lineChart.toOpenPartialHomeomorph.singletonChartedSpace rfl

local instance pointManifold : IsManifold 𝓘(ℝ, PointModel.{u}) ∞ Point.{w} :=
  pointChart.toOpenPartialHomeomorph.isManifold_singleton rfl

local instance lineManifold : IsManifold 𝓘(ℝ, LineModel.{v}) ∞ Line.{z} :=
  lineChart.toOpenPartialHomeomorph.isManifold_singleton rfl

private def point (_ : Point.{w}) : Line.{z} := 0

private theorem point_embedding :
    IsSmoothEmbedding 𝓘(ℝ, PointModel.{u}) 𝓘(ℝ, LineModel.{v}) ∞ point.{w,z} := by
  refine ⟨?_, IsEmbedding.of_subsingleton _⟩
  apply IsImmersionOfComplement.isImmersion (F := LineModel.{v})
  intro x
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const
    (ContinuousLinearEquiv.uniqueProd ℝ LineModel.{v} PointModel.{u})
    (chartAt PointModel.{u} x) (chartAt LineModel.{v} (point x))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (point x))
  intro y hy
  rfl

private theorem point_range (x : Point.{w}) :
    (mfderiv 𝓘(ℝ, PointModel.{u}) 𝓘(ℝ, LineModel.{v}) point.{w,z} x).toLinearMap.range = ⊥ := by
  unfold point
  rw [mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]

private noncomputable def coordinate (x : Point.{w}) :
    NormalFiber (E := PointModel.{u}) (F := LineModel.{v}) point.{w,z} x ≃ₗ[ℝ] LineModel.{v} :=
  Submodule.quotEquivOfEqBot _ (point_range x)

private noncomputable def pullbackHomeomorph :
    LineModel.{v} ≃ₜ PullbackTangent (F := LineModel.{v}) point.{w,z} := by
  let m : LineModel.{v} ≃ PullbackTangent (F := LineModel.{v}) point.{w,z} :=
    { toFun := fun v => ⟨PUnit.unit, v⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟩, v⟩
        rfl }
  apply m.toHomeomorphOfIsInducing
  exact IsInducing.of_comp (f := m) (g := Bundle.Pullback.lift point)
    (Pullback.continuous_totalSpaceMk LineModel.{v} (TangentSpace 𝓘(ℝ, LineModel.{v})))
    (Pullback.continuous_lift LineModel.{v} (TangentSpace 𝓘(ℝ, LineModel.{v})) point)
    (FiberBundle.totalSpaceMk_isInducing LineModel.{v} (TangentSpace 𝓘(ℝ, LineModel.{v})) (0 : Line.{z}))

private noncomputable def normalHomeomorph :
    NormalBundle (E := PointModel.{u}) (F := LineModel.{v}) point.{w,z} ≃ₜ LineModel.{v} where
  toFun p := coordinate p.proj p.2
  invFun := normalQuotient (E := PointModel.{u}) (F := LineModel.{v}) point.{w,z} ∘
    pullbackHomeomorph.{v,w,z}
  left_inv := by
    rintro ⟨⟨⟩, v⟩
    change Bundle.TotalSpace.mk PUnit.unit (Submodule.Quotient.mk (coordinate PUnit.unit v)) =
      Bundle.TotalSpace.mk PUnit.unit v
    exact congrArg (Bundle.TotalSpace.mk PUnit.unit) ((coordinate PUnit.unit).symm_apply_apply v)
  right_inv := by
    intro v
    exact Submodule.quotEquivOfEqBot_apply_mk _ _ v
  continuous_toFun := by
    rw [continuous_coinduced_dom]
    convert pullbackHomeomorph.{v,w,z}.symm.continuous using 1
    funext p
    rfl
  continuous_invFun :=
    (continuous_coinduced_rng
      (f := normalQuotient (E := PointModel.{u}) (F := LineModel.{v}) point.{w,z})).comp
        pullbackHomeomorph.{v,w,z}.continuous

private noncomputable def pointNorm :
    FiberNorm (E := PointModel.{u}) (F := LineModel.{v}) point.{w,z} where
  fiber x := (normSeminorm ℝ LineModel.{v}).comp (coordinate x).toLinearMap
  separates x v hv := (coordinate x).injective (by simpa using hv)
  continuous_norm := normalHomeomorph.continuous.norm

private noncomputable def positiveEmbedding : TubularEmbedding pointNorm.{u,v,w,z} where
  toFun p := lineChart.symm (normalHomeomorph p.1)
  openEmbedding :=
    (lineChart.symm.isOpenEmbedding.comp normalHomeomorph.isOpenEmbedding).comp
      (isOpen_lt pointNorm.continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  onZero x := by
    change lineChart.symm (coordinate x 0) = point x
    rw [map_zero]
    rfl

private noncomputable def negativeEmbedding : TubularEmbedding pointNorm.{u,v,w,z} where
  toFun p := -positiveEmbedding.toFun p
  openEmbedding := (Homeomorph.neg Line.{z}).isOpenEmbedding.comp positiveEmbedding.openEmbedding
  onZero x := by
    rw [positiveEmbedding.onZero]
    exact neg_zero

private theorem not_isotopic :
    ¬ Isotopic positiveEmbedding.{u,v,w,z} negativeEmbedding.{u,v,w,z} := by
  rintro ⟨H, hzero, hone, hemb, hbase⟩
  let p : OpenDiskBundle pointNorm.{u,v,w,z} :=
    ⟨normalHomeomorph.{u,v,w,z}.symm (ULift.up (1 / 2)), by
      change ‖normalHomeomorph.{u,v,w,z} (normalHomeomorph.{u,v,w,z}.symm (ULift.up (1 / 2)))‖ < 1
      rw [Homeomorph.apply_symm_apply, ULift.norm_up]
      norm_num [Real.norm_eq_abs]⟩
  have hp' : normalHomeomorph.{u,v,w,z} p.1 = ULift.up (1 / 2) :=
    normalHomeomorph.{u,v,w,z}.apply_symm_apply _
  have hp : (positiveEmbedding.toFun p).down = 1 / 2 := congrArg (fun v : LineModel.{v} => v.down) hp'
  have hn : (negativeEmbedding.toFun p).down = -(1 / 2) := congrArg Neg.neg hp
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (H (t, p)).down) :=
    continuous_uliftDown.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hz : (0 : ℝ) ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 => (H (t, p)).down) := by
    apply mem_range_of_exists_le_of_exists_ge hc
    · exact ⟨1, by rw [hone, hn]; norm_num⟩
    · exact ⟨0, by rw [hzero, hp]; norm_num⟩
  obtain ⟨t, ht⟩ := hz
  have he : H (t, p) = point.{w,z} PUnit.unit := ULift.ext _ _ ht
  have hEq : p = diskZero pointNorm.{u,v,w,z} PUnit.unit :=
    (hemb t).injective (he.trans (hbase t PUnit.unit).symm)
  have hh := congrArg ULift.down ((congrArg positiveEmbedding.toFun hEq).trans
    (positiveEmbedding.onZero PUnit.unit))
  rw [hp] at hh
  change (1 / 2 : ℝ) = 0 at hh
  norm_num at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417225.main) := by
  intro h
  exact not_isotopic (h (E := PointModel) (F := LineModel) (N := Point) (M := Line)
    point point_embedding pointNorm positiveEmbedding negativeEmbedding)
