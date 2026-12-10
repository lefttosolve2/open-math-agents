import OMAStatements.S_mo_176075

open OMA.S_mo_176075 Filter Topology
open scoped Topology

local instance : TopologicalSpace (ZMod 2) := ⊥
local instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance : IsTopologicalAddGroup (ZMod 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private abbrev Sequence := ℕ → ZMod 2
private abbrev Base := Multiplicative (Sequence × ZMod 2)
private abbrev Shears := Multiplicative (Sequence →ₜ+ ZMod 2)

local instance : TopologicalSpace Shears := ⊥
local instance : DiscreteTopology Shears := ⟨rfl⟩
local instance : IsTopologicalGroup Shears where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private def shearAut (h : Shears) : MulAut Base where
  toFun p := Multiplicative.ofAdd (p.toAdd.1, p.toAdd.2 + h.toAdd p.toAdd.1)
  invFun p := Multiplicative.ofAdd (p.toAdd.1, p.toAdd.2 - h.toAdd p.toAdd.1)
  left_inv p := by
    change (p.toAdd.1, p.toAdd.2 + h.toAdd p.toAdd.1 - h.toAdd p.toAdd.1) = p.toAdd
    simp
  right_inv p := by
    change (p.toAdd.1, p.toAdd.2 - h.toAdd p.toAdd.1 + h.toAdd p.toAdd.1) = p.toAdd
    simp
  map_mul' p q := by
    change (p.toAdd.1 + q.toAdd.1, p.toAdd.2 + q.toAdd.2 + h.toAdd (p.toAdd.1 + q.toAdd.1)) =
      (p.toAdd.1 + q.toAdd.1, (p.toAdd.2 + h.toAdd p.toAdd.1) + (q.toAdd.2 + h.toAdd q.toAdd.1))
    rw [map_add]
    congr 1
    ac_rfl

private def shearAction : Shears →* MulAut Base where
  toFun := shearAut
  map_one' := by
    apply MulEquiv.ext
    intro p
    change (p.toAdd.1, p.toAdd.2 + (0 : Sequence →ₜ+ ZMod 2) p.toAdd.1) = p.toAdd
    simp
  map_mul' h k := by
    apply MulEquiv.ext
    intro p
    change (p.toAdd.1, p.toAdd.2 + (h.toAdd + k.toAdd) p.toAdd.1) =
      (p.toAdd.1, (p.toAdd.2 + k.toAdd p.toAdd.1) + h.toAdd p.toAdd.1)
    rw [ContinuousAddMonoidHom.add_apply]
    congr 1
    ac_rfl

private theorem continuous_shearAction : Continuous (fun p : Shears × Base => shearAction p.1 p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro h
  change Continuous (fun p : Sequence × ZMod 2 => (p.1, p.2 + h.toAdd p.1))
  have hAdd : Continuous (fun (p : ZMod 2 × ZMod 2) => p.1 + p.2) :=
    continuous_of_discreteTopology
  have hShear : Continuous (fun p : Sequence × ZMod 2 => h.toAdd p.1) :=
    h.toAdd.continuous.comp continuous_fst
  exact continuous_fst.prodMk (hAdd.comp (continuous_snd.prodMk hShear))

private abbrev GroupExample := Base ⋊[shearAction] Shears

local instance : TopologicalSpace GroupExample :=
  TopologicalSpace.induced (SemidirectProduct.equivProd : GroupExample ≃ Base × Shears) inferInstance

private def exampleHomeo : GroupExample ≃ₜ Base × Shears :=
  SemidirectProduct.equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

private theorem continuous_left : Continuous (SemidirectProduct.left : GroupExample → Base) :=
  continuous_fst.comp exampleHomeo.continuous

private theorem continuous_right : Continuous (SemidirectProduct.right : GroupExample → Shears) :=
  continuous_snd.comp exampleHomeo.continuous

private theorem exampleT2 : T2Space GroupExample := exampleHomeo.isEmbedding.t2Space

private theorem exampleLocallyCompact : LocallyCompactSpace GroupExample :=
  exampleHomeo.isOpenEmbedding.locallyCompactSpace

private theorem exampleTopological : IsTopologicalGroup GroupExample where
  continuous_mul := by
    apply exampleHomeo.isInducing.continuous_iff.mpr
    change Continuous (fun p : GroupExample × GroupExample =>
      (p.1.left * shearAction p.1.right p.2.left, p.1.right * p.2.right))
    have h := continuous_shearAction.comp
      ((continuous_right.comp continuous_fst).prodMk (continuous_left.comp continuous_snd))
    exact ((continuous_left.comp continuous_fst).mul h).prodMk
      ((continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd))
  continuous_inv := by
    apply exampleHomeo.isInducing.continuous_iff.mpr
    change Continuous (fun g : GroupExample => (shearAction g.right⁻¹ g.left⁻¹, g.right⁻¹))
    exact (continuous_shearAction.comp (continuous_right.inv.prodMk continuous_left.inv)).prodMk
      continuous_right.inv

private def firstCoordinate (i : ℕ) : GroupExample →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.left.toAdd.1 i)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem firstCoordinate_continuous (i : ℕ) : Continuous (firstCoordinate i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_left)

private theorem core_maps_to_one {G D : Type} [Group G] [CommGroup D] [TopologicalSpace G]
    [TopologicalSpace D] [DiscreteTopology D] (f : G →* D) (hf : Continuous f)
    {x : G} (hx : x ∈ invariantCore G) : f x = 1 := by
  let S := f ⁻¹' ({1} : Set D)
  have hSOne : (1 : G) ∈ S := by simp [S]
  have hclosed : IsClosed S := isClosed_singleton.preimage hf
  have hopen : IsOpen S := (isOpen_discrete _).preimage hf
  have hxS := hx S hclosed (hopen.mem_nhds hSOne) (by
    intro g y hy
    change f y = 1 at hy
    change f (g * y * g⁻¹) = 1
    simp [hy])
  exact hxS

private def spike (n : ℕ) : Sequence := fun i => if i = n then 1 else 0

private theorem spike_tendsto : Tendsto spike atTop (𝓝 (0 : Sequence)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he : (fun n => spike n i) =ᶠ[atTop] fun _ => 0 :=
    (eventually_gt_atTop i).mono (fun n hn => by simp [spike, ne_of_lt hn])
  exact (tendsto_congr' he).mpr tendsto_const_nhds

private def lifted (x : Sequence) (t : ZMod 2) : GroupExample :=
  SemidirectProduct.inl (Multiplicative.ofAdd (x, t))

private theorem lifted_tendsto (t : ZMod 2) :
    Tendsto (fun n => lifted (spike n) t) atTop (𝓝 (lifted 0 t)) := by
  have hc : Continuous (fun x => lifted x t) := by
    apply exampleHomeo.isInducing.continuous_iff.mpr
    change Continuous (fun x : Sequence => ((x, t), (1 : Shears)))
    exact (continuous_id.prodMk continuous_const).prodMk continuous_const
  exact hc.continuousAt.tendsto.comp spike_tendsto

private def evaluationShear (n : ℕ) : Shears := Multiplicative.ofAdd
  { toFun x := x n
    map_zero' := rfl
    map_add' _ _ := rfl
    continuous_toFun := continuous_apply n }

private theorem spike_conjugate (n : ℕ) :
    lifted (spike n) 1 = (SemidirectProduct.inr (evaluationShear n) : GroupExample) *
      lifted (spike n) 0 * (SemidirectProduct.inr (evaluationShear n))⁻¹ := by
  have ha : shearAction (evaluationShear n) (Multiplicative.ofAdd (spike n, 0)) =
      Multiplicative.ofAdd (spike n, 1) := by
    change (spike n, 0 + spike n n) = (spike n, (1 : ZMod 2))
    simp [spike]
  unfold lifted
  rw [← ha, SemidirectProduct.inl_aut, map_inv]

private theorem lifted_one_mem : lifted 0 1 ∈ invariantCore GroupExample := by
  intro S hS hSN hinv
  have hzero : ∀ᶠ n in atTop, lifted (spike n) 0 ∈ S := (lifted_tendsto 0) hSN
  have hone : ∀ᶠ n in atTop, lifted (spike n) 1 ∈ S := hzero.mono (fun n hn => by
    rw [spike_conjugate]
    exact hinv _ _ hn)
  exact hS.mem_of_tendsto (lifted_tendsto 1) hone

theorem OMA.solution : type_of% @OMA.S_mo_176075.main := by
  refine ⟨GroupExample, inferInstance, inferInstance, exampleT2, exampleTopological,
    exampleLocallyCompact, ⟨lifted 0 1, lifted_one_mem, ?_⟩, ?_⟩
  · intro h
    have hh := congrArg (fun g : GroupExample => g.left.toAdd.2) h
    exact one_ne_zero hh
  · let U : Set GroupExample := {g | g.left.toAdd.2 = 0}
    have hUOpen : IsOpen U := (isOpen_discrete ({0} : Set (ZMod 2))).preimage
      (continuous_snd.comp continuous_left)
    have hUOne : (1 : GroupExample) ∈ U := rfl
    refine ⟨U, hUOpen.mem_nhds hUOne, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxK, hxU⟩
      apply Set.mem_singleton_iff.mpr
      have hright : x.right = 1 :=
        core_maps_to_one SemidirectProduct.rightHom continuous_right hxK
      have hseq : x.left.toAdd.1 = 0 := by
        funext i
        exact core_maps_to_one (firstCoordinate i) (firstCoordinate_continuous i) hxK
      exact SemidirectProduct.ext (Prod.ext hseq hxU) hright
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨fun S _ hSN _ => mem_of_mem_nhds hSN, hUOne⟩
