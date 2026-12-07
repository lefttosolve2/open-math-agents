import OMAStatements.S_mo_442036
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Proof of equivalence of Stein open intersections and Stein neighborhood bases

For a compact subset `K` of an `n`-dimensional Stein manifold `X`, we prove the equivalence of:
1. `HasSteinNhdsBasis n K` (`K` admits an open neighborhood basis of Stein opens in `X`);
2. `IsDecreasingSteinOpenInter n K` (`K` is the intersection of a decreasing sequence of Stein
   opens in `X`);
3. `IsSteinOpenFamilyInter n K` (`K` is the intersection of an arbitrary family of Stein opens
   in `X`).

## Proof outline

* **(1) ⇒ (2):** Since `X` is a second-countable locally compact Hausdorff space, choosing a
  countable open basis and discarding elements whose closure meets `K` yields a sequence of open
  neighborhoods `W j` of `K` with `⋂ j, W j = K`. Applying (1) recursively to `V j ∩ W (j + 1)`
  produces a decreasing sequence of Stein opens with intersection `K`.
* **(2) ⇒ (3):** Reindex `ℕ` into `ULift ℕ`.
* **(3) ⇒ (1):** First, the intersection of two Stein open subsets of `X` is Stein, since for
  every compact `L ⊆ U₁ ∩ U₂` its holomorphically convex hull in `U₁ ∩ U₂` is closed in
  `U₁ ∩ U₂` and contained in the compact intersection of its hulls in `U₁` and `U₂`, while
  holomorphic separability and coordinates restrict along open inclusions. Second, for every
  Stein open `M` containing `K`, the holomorphically convex hull `H_M` of `K` in `M` is compact
  and admits a Stein open neighborhood basis in `X`: inside any open `W ⊇ H_M` we choose a
  relatively compact open `G` with `H_M ⊆ G ⊆ closure G ⊆ W ∩ M`, cover the compact frontier
  `closure G \ G` by finitely many open sets `{‖f p ·‖ > 1}` using scaled holomorphic functions
  on `M` satisfying `‖f p ·‖ < 1` on `K`, and form the open analytic polyhedron
  `U = {y ∈ G | ∀ p ∈ t, ‖f p y‖ < 1}`, which is directly verified to be holomorphically convex
  and hence Stein. Third, any finite nonempty intersection of compact sets with a Stein open
  neighborhood basis again has a Stein open neighborhood basis (by Hausdorff separation of
  compact sets). Finally, if `K = ⋂ i, U i` is contained in an open `W`, either `I` is empty (so
  `K = W = univ`, which is Stein) or `K = ⋂ i, H_{U i} ⊆ W`, so by compactness a finite
  subintersection `⋂ i ∈ t, H_{U i}` lies in `W` and therefore admits a Stein open neighborhood
  contained in `W`.
-/

namespace OMA.P_mo_442036

open Set TopologicalSpace
open scoped Manifold ContDiff
open OMA.S_mo_442036

universe u

section BasicHelpers

variable {n : ℕ}

/-- Constant complex functions are holomorphic. -/
private theorem isHolomorphic_const {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] (c : ℂ) : IsHolomorphic n (fun _ : Y => c) :=
  mdifferentiable_const

/-- Scalar multiples of holomorphic functions are holomorphic. -/
private theorem isHolomorphic_const_mul {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] {f : Y → ℂ} (hf : IsHolomorphic n f) (c : ℂ) :
    IsHolomorphic n (fun y => c * f y) := by
  have hc : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => c * w) :=
    ((differentiable_const c).mul differentiable_id).mdifferentiable
  exact hc.comp hf

/-- Every subset is contained in its holomorphically convex hull. -/
private theorem subset_holoHull {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] {L : Set Y} (hL : IsCompact L) :
    L ⊆ holoHull n L := by
  intro y hy f hf
  have hbdd : BddAbove ((fun z => ‖f z‖) '' L) :=
    (hL.image hf.continuous.norm).bddAbove
  exact le_csSup hbdd ⟨y, hy, rfl⟩

/-- The holomorphically convex hull of the empty set is empty. -/
private theorem holoHull_empty {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] :
    holoHull n (∅ : Set Y) = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy
  have h1 := hy (fun _ => (1 : ℂ)) (isHolomorphic_const 1)
  simp only [image_empty, Real.sSup_empty, norm_one] at h1
  exact not_lt_of_ge h1 zero_lt_one

/-- The holomorphically convex hull of any subset is closed. -/
private theorem isClosed_holoHull {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] (L : Set Y) :
    IsClosed (holoHull n L) := by
  have hEq : holoHull n L =
      ⋂ (f : Y → ℂ) (_ : IsHolomorphic n f),
        {y : Y | ‖f y‖ ≤ sSup ((fun z => ‖f z‖) '' L)} := by
    ext y
    simp [holoHull]
  rw [hEq]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_le hf.continuous.norm continuous_const

/-- A map into `ℂ^n` is manifold-differentiable at `x` when all of its components are. -/
private theorem mdifferentiableAt_pi {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] {f : Fin n → Y → ℂ} {x : Y}
    (hf : ∀ i : Fin n, IsHolomorphic n (f i)) :
    MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun y i => f i y) x := by
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_pi fun i => (hf i).continuous).continuousAt, ?_⟩
  rw [differentiableWithinAt_pi]
  intro i
  have hi := hf i x
  rw [mdifferentiableAt_iff] at hi
  exact hi.2

/-- Inclusion map between nested open subsets viewed as `TopologicalSpace.Opens X`. -/
private def opensIncl {X : Type u} [TopologicalSpace X] {U V : Opens X}
    (hUV : (U : Set X) ⊆ V) (x : U) : V :=
  ⟨x.1, hUV x.2⟩

/-- Continuity of `opensIncl hUV`. -/
private theorem continuous_opensIncl {X : Type u} [TopologicalSpace X] {U V : Opens X}
    (hUV : (U : Set X) ⊆ V) : Continuous (opensIncl hUV) :=
  continuous_subtype_val.subtype_mk fun x => hUV x.2

/-- The inclusion `Subtype.val : U → X` has identity manifold derivative at every `x : U`. -/
private theorem hasMFDerivAt_opensCoe {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (U : Opens X) (x : U) :
    HasMFDerivAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (Subtype.val : U → X) x
      (ContinuousLinearMap.id ℂ (Fin n → ℂ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hmem : extChartAt 𝓘(ℂ, Fin n → ℂ) x x ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target :=
    mem_extChartAt_target x
  have hnhds : (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target ∈
      nhdsWithin (extChartAt 𝓘(ℂ, Fin n → ℂ) x x) (Set.range 𝓘(ℂ, Fin n → ℂ)) :=
    nhdsWithin_le_nhds ((isOpen_extChartAt_target x).mem_nhds hmem)
  refine (hasFDerivWithinAt_id (𝕜 := ℂ) (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)
    (Set.range 𝓘(ℂ, Fin n → ℂ))).congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun z hz => ?_) ?_
  · have hright : chartAt (Fin n → ℂ) x ((chartAt (Fin n → ℂ) x).symm z) = z :=
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).right_inv hz
    simpa [writtenInExtChartAt, Opens.chartAt_eq] using hright
  · have hright : chartAt (Fin n → ℂ) x
        ((chartAt (Fin n → ℂ) x).symm (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)) =
        extChartAt 𝓘(ℂ, Fin n → ℂ) x x :=
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).right_inv hmem
    simpa [writtenInExtChartAt, Opens.chartAt_eq] using hright

/-- The inclusion `Subtype.val : U → X` is manifold-differentiable. -/
private theorem mdifferentiable_opensCoe {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (U : Opens X) :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (Subtype.val : U → X) :=
  fun x => (hasMFDerivAt_opensCoe (n := n) U x).mdifferentiableAt

/-- The differential of `Subtype.val : U → X` at any `x : U` is bijective. -/
private theorem bijective_mfderiv_opensCoe {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (U : Opens X) (x : U) :
    Function.Bijective
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (Subtype.val : U → X) x) := by
  rw [(hasMFDerivAt_opensCoe (n := n) U x).mfderiv]
  exact Function.bijective_id

/-- The inclusion `opensIncl hUV : U → V` has identity manifold derivative at every `x : U`. -/
private theorem hasMFDerivAt_opensIncl {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {U V : Opens X} (hUV : (U : Set X) ⊆ V) (x : U) :
    HasMFDerivAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (opensIncl hUV) x
      (ContinuousLinearMap.id ℂ (Fin n → ℂ)) := by
  refine ⟨(continuous_opensIncl hUV).continuousAt, ?_⟩
  have hmem : extChartAt 𝓘(ℂ, Fin n → ℂ) x x ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target :=
    mem_extChartAt_target x
  have hnhds : (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target ∈
      nhdsWithin (extChartAt 𝓘(ℂ, Fin n → ℂ) x x) (Set.range 𝓘(ℂ, Fin n → ℂ)) :=
    nhdsWithin_le_nhds ((isOpen_extChartAt_target x).mem_nhds hmem)
  refine (hasFDerivWithinAt_id (𝕜 := ℂ) (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)
    (Set.range 𝓘(ℂ, Fin n → ℂ))).congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun z hz => ?_) ?_
  · have hright : chartAt (Fin n → ℂ) x ((chartAt (Fin n → ℂ) x).symm z) = z :=
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).right_inv hz
    simpa [writtenInExtChartAt, opensIncl, Opens.chartAt_eq] using hright
  · have hright : chartAt (Fin n → ℂ) x
        ((chartAt (Fin n → ℂ) x).symm (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)) =
        extChartAt 𝓘(ℂ, Fin n → ℂ) x x :=
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).right_inv hmem
    simpa [writtenInExtChartAt, opensIncl, Opens.chartAt_eq] using hright

/-- The inclusion `opensIncl hUV : U → V` is manifold-differentiable. -/
private theorem mdifferentiable_opensIncl {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {U V : Opens X} (hUV : (U : Set X) ⊆ V) :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (opensIncl hUV) :=
  fun x => (hasMFDerivAt_opensIncl (n := n) hUV x).mdifferentiableAt

/-- Restricting a holomorphic function along an open inclusion preserves holomorphicity. -/
private theorem isHolomorphic_comp_opensIncl {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {U V : Opens X} (hUV : (U : Set X) ⊆ V)
    {f : V → ℂ} (hf : IsHolomorphic n f) :
    IsHolomorphic n (f ∘ opensIncl hUV) :=
  hf.comp (mdifferentiable_opensIncl (n := n) hUV)

/-- Restricting holomorphic local coordinates along an open inclusion preserves holomorphicity
and bijectivity of `mfderiv`. -/
private theorem holoCoords_of_opensIncl {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {U V : Opens X} (hUV : (U : Set X) ⊆ V)
    (hcoords : ∀ y : V, ∃ f : Fin n → V → ℂ,
      (∀ i : Fin n, IsHolomorphic n (f i)) ∧
      Function.Bijective
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun z i => f i z) y))
    (x : U) :
    ∃ g : Fin n → U → ℂ,
      (∀ i : Fin n, IsHolomorphic n (g i)) ∧
      Function.Bijective
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun z i => g i z) x) := by
  obtain ⟨f, hf, hbij⟩ := hcoords (opensIncl hUV x)
  refine ⟨fun i => f i ∘ opensIncl hUV, fun i => isHolomorphic_comp_opensIncl hUV (hf i), ?_⟩
  let F : V → Fin n → ℂ := fun z i => f i z
  have hF : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) F (opensIncl hUV x) :=
    mdifferentiableAt_pi hf
  have hinc := hasMFDerivAt_opensIncl (n := n) hUV x
  have hcomp := mfderiv_comp x hF hinc.mdifferentiableAt
  change Function.Bijective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (F ∘ opensIncl hUV) x)
  rw [hcomp, hinc.mfderiv]
  exact hbij.comp Function.bijective_id

/-- The empty subset of any complex `n`-manifold is a Stein open subset. -/
private theorem isSteinOpen_empty {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X) :
    IsSteinOpen n (∅ : Set X) := by
  have := hX.t2
  have := hX.secondCountable
  have := hX.isManifold
  refine ⟨isOpen_empty, ?_⟩
  refine
    { t2 := inferInstance
      secondCountable := inferInstance
      isManifold := inferInstance
      holoConvex := fun L _ => by
        have hL : L = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x _ => x.2
        rw [hL, holoHull_empty]
        exact isCompact_empty
      holoSeparates := fun x => False.elim x.2
      holoCoords := fun x => False.elim x.2 }

/-- The whole Stein manifold `Set.univ : Set X` is a Stein open subset of `X`. -/
private theorem isSteinOpen_univ {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X) :
    IsSteinOpen n (Set.univ : Set X) := by
  have := hX.t2
  have := hX.secondCountable
  have := hX.isManifold
  let T : Opens X := ⟨Set.univ, isOpen_univ⟩
  let toX : T → X := Subtype.val
  let ofX : X → T := fun x => ⟨x, trivial⟩
  have htoX : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) toX :=
    mdifferentiable_opensCoe (n := n) T
  have hofX : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ofX := by
    intro x
    rw [mdifferentiableAt_iff]
    refine ⟨(continuous_id.subtype_mk fun _ => trivial).continuousAt, ?_⟩
    have hid := (mdifferentiable_id (I := 𝓘(ℂ, Fin n → ℂ)) (M := X)) x
    rw [mdifferentiableAt_iff] at hid
    exact hid.2
  refine ⟨isOpen_univ, ?_⟩
  refine
    { t2 := inferInstance
      secondCountable := inferInstance
      isManifold := inferInstance
      holoConvex := fun L hL => by
        have hL' : IsCompact (toX '' L) := hL.image continuous_subtype_val
        have hH' : IsCompact (holoHull n (toX '' L)) := hX.holoConvex _ hL'
        have hEq : holoHull n L = ofX '' holoHull n (toX '' L) := by
          ext y
          constructor
          · intro hy
            refine ⟨toX y, fun f hf => ?_, rfl⟩
            have h := hy (f ∘ toX) (hf.comp htoX)
            rwa [← Set.image_comp]
          · rintro ⟨x, hx, rfl⟩ f hf
            have h := hx (f ∘ ofX) (hf.comp hofX)
            have himg : ((fun z : X => ‖f (ofX z)‖) '' (toX '' L)) =
                ((fun z : T => ‖f z‖) '' L) := by
              rw [← Set.image_comp]
              rfl
            change ‖f (ofX x)‖ ≤ sSup ((fun z : X => ‖f (ofX z)‖) '' (toX '' L)) at h
            rwa [himg] at h
        rw [hEq]
        exact hH'.image (continuous_id.subtype_mk fun _ => trivial)
      holoSeparates := fun x y hxy => by
        have hne : toX x ≠ toX y := fun h => hxy (Subtype.ext h)
        obtain ⟨f, hf, hfx⟩ := hX.holoSeparates hne
        exact ⟨f ∘ toX, hf.comp htoX, hfx⟩
      holoCoords := fun x => by
        obtain ⟨f, hf, hbij⟩ := hX.holoCoords (toX x)
        refine ⟨fun i => f i ∘ toX, fun i => (hf i).comp htoX, ?_⟩
        let F : X → Fin n → ℂ := fun z i => f i z
        have hF : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) F (toX x) :=
          mdifferentiableAt_pi hf
        have hcomp := mfderiv_comp x hF (htoX x)
        change Function.Bijective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (F ∘ toX) x)
        rw [hcomp]
        exact hbij.comp (bijective_mfderiv_opensCoe (n := n) T x) }

/-- The intersection of two Stein open subsets of a Stein manifold `X` is a Stein open subset. -/
private theorem isSteinOpen_inter {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X)
    {U₁ U₂ : Set X} (h₁ : IsSteinOpen n U₁) (h₂ : IsSteinOpen n U₂) :
    IsSteinOpen n (U₁ ∩ U₂) := by
  have := hX.t2
  have := hX.secondCountable
  have := hX.isManifold
  obtain ⟨hU₁, hS₁⟩ := h₁
  obtain ⟨hU₂, hS₂⟩ := h₂
  let O₁ : Opens X := ⟨U₁, hU₁⟩
  let O₂ : Opens X := ⟨U₂, hU₂⟩
  let O : Opens X := ⟨U₁ ∩ U₂, hU₁.inter hU₂⟩
  have hsub₁ : (O : Set X) ⊆ O₁ := Set.inter_subset_left
  have hsub₂ : (O : Set X) ⊆ O₂ := Set.inter_subset_right
  refine ⟨hU₁.inter hU₂, ?_⟩
  refine
    { t2 := inferInstance
      secondCountable := inferInstance
      isManifold := inferInstance
      holoConvex := fun L hL => by
        let i₁ : O → O₁ := opensIncl hsub₁
        let i₂ : O → O₂ := opensIncl hsub₂
        have hL₁ : IsCompact (i₁ '' L) := hL.image (continuous_opensIncl hsub₁)
        have hL₂ : IsCompact (i₂ '' L) := hL.image (continuous_opensIncl hsub₂)
        have hH₁ : IsCompact (Subtype.val '' holoHull n (i₁ '' L) : Set X) :=
          (hS₁.holoConvex _ hL₁).image continuous_subtype_val
        have hH₂ : IsCompact (Subtype.val '' holoHull n (i₂ '' L) : Set X) :=
          (hS₂.holoConvex _ hL₂).image continuous_subtype_val
        let C : Set X :=
          (Subtype.val '' holoHull n (i₁ '' L)) ∩ (Subtype.val '' holoHull n (i₂ '' L))
        have hC : IsCompact C := hH₁.inter hH₂
        have hCsub : C ⊆ U₁ ∩ U₂ := by
          rintro x ⟨⟨y₁, _, rfl⟩, ⟨y₂, _, hEq⟩⟩
          exact ⟨y₁.2, hEq ▸ y₂.2⟩
        let C' : Set O := Subtype.val ⁻¹' C
        have hC' : IsCompact C' := by
          have himg : C' = (fun x : C => (⟨x.1, hCsub x.2⟩ : O)) '' Set.univ := by
            ext y
            constructor
            · intro hy
              exact ⟨⟨y.1, hy⟩, trivial, Subtype.ext rfl⟩
            · rintro ⟨⟨x, hx⟩, _, rfl⟩
              exact hx
          have : CompactSpace C := isCompact_iff_compactSpace.1 hC
          rw [himg]
          exact isCompact_univ.image (continuous_subtype_val.subtype_mk fun x => hCsub x.2)
        have hSub : holoHull n L ⊆ C' := by
          intro y hy
          refine ⟨⟨i₁ y, fun f hf => ?_, rfl⟩, ⟨i₂ y, fun f hf => ?_, rfl⟩⟩
          · have h := hy (f ∘ i₁) (isHolomorphic_comp_opensIncl hsub₁ hf)
            rwa [← Set.image_comp]
          · have h := hy (f ∘ i₂) (isHolomorphic_comp_opensIncl hsub₂ hf)
            rwa [← Set.image_comp]
        exact hC'.of_isClosed_subset (isClosed_holoHull L) hSub
      holoSeparates := fun x y hxy => by
        have hne : opensIncl hsub₁ x ≠ opensIncl hsub₁ y := fun h =>
          hxy (Subtype.ext (congrArg (fun z => z.1) h))
        obtain ⟨f, hf, hfx⟩ := hS₁.holoSeparates hne
        exact ⟨f ∘ opensIncl hsub₁, isHolomorphic_comp_opensIncl hsub₁ hf, hfx⟩
      holoCoords := holoCoords_of_opensIncl hsub₁ hS₁.holoCoords }

/-- Analytic polyhedron construction: inside any Stein open `M` of `X`, the holomorphically convex
hull of any compact subset `K ⊆ M` is compact in `X` and admits a Stein open neighborhood basis
in `X`. -/
private theorem exists_steinCompact_hull {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X)
    {U : Set X} (hU : IsSteinOpen n U) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ H : Set X, IsCompact H ∧ K ⊆ H ∧ H ⊆ U ∧ HasSteinNhdsBasis n H := by
  have := hX.t2
  have := hX.secondCountable
  have := hX.isManifold
  obtain ⟨hUopen, hSM⟩ := hU
  let M : Opens X := ⟨U, hUopen⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℂ) M
  let KM : Set M := Subtype.val ⁻¹' K
  have hKM : IsCompact KM := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have hEq : KM = (fun x : K => (⟨x.1, hKU x.2⟩ : M)) '' Set.univ := by
      ext y
      constructor
      · intro hy
        exact ⟨⟨y.1, hy⟩, trivial, Subtype.ext rfl⟩
      · rintro ⟨⟨x, hx⟩, _, rfl⟩
        exact hx
    rw [hEq]
    exact isCompact_univ.image (continuous_subtype_val.subtype_mk fun x => hKU x.2)
  let HM : Set M := holoHull n KM
  have hHM : IsCompact HM := hSM.holoConvex KM hKM
  let H : Set X := Subtype.val '' HM
  refine ⟨H, hHM.image continuous_subtype_val, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hKU hx⟩, subset_holoHull hKM hx, rfl⟩
  · rintro x ⟨y, _, rfl⟩
    exact y.2
  · intro W hW hHW
    rcases KM.eq_empty_or_nonempty with hKMempty | hKMne
    · have hHempty : H = ∅ := by
        simp only [H, HM, hKMempty, holoHull_empty, image_empty]
      exact ⟨∅, isSteinOpen_empty hX, hHempty.symm ▸ Subset.rfl, Set.empty_subset W⟩
    · let WM : Set M := Subtype.val ⁻¹' W
      have hWMopen : IsOpen WM := hW.preimage continuous_subtype_val
      have hHMWM : HM ⊆ WM := fun y hy => hHW ⟨y, hy, rfl⟩
      obtain ⟨C, hCcomp, hHMC, hCWM⟩ := exists_compact_between hHM hWMopen hHMWM
      let G : Set M := interior C
      have hGopen : IsOpen G := isOpen_interior
      have hclGsub : closure G ⊆ C := closure_minimal interior_subset hCcomp.isClosed
      have hclGcomp : IsCompact (closure G) := hCcomp.of_isClosed_subset isClosed_closure hclGsub
      let D : Set M := closure G \ G
      have hDcomp : IsCompact D := hclGcomp.diff hGopen
      have hexSep : ∀ p : D, ∃ f : M → ℂ,
          IsHolomorphic n f ∧ (∀ z ∈ KM, ‖f z‖ < 1) ∧ 1 < ‖f p.1‖ := by
        rintro ⟨p, _, hpnotG⟩
        have hpnotH : p ∉ HM := fun hpH => hpnotG (hHMC hpH)
        change ¬ ∀ f : M → ℂ, IsHolomorphic n f → ‖f p‖ ≤ sSup ((fun z => ‖f z‖) '' KM) at hpnotH
        push Not at hpnotH
        obtain ⟨g, hg, hlt⟩ := hpnotH
        set S : ℝ := sSup ((fun z => ‖g z‖) '' KM)
        obtain ⟨z₀, hz₀⟩ := hKMne
        have hbdd : BddAbove ((fun z => ‖g z‖) '' KM) :=
          (hKM.image hg.continuous.norm).bddAbove
        have hSnonneg : 0 ≤ S := le_trans (norm_nonneg (g z₀)) (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
        let c : ℝ := (S + ‖g p‖) / 2
        have hcpos : 0 < c := half_pos (add_pos_of_nonneg_of_pos hSnonneg
          (lt_of_le_of_lt hSnonneg hlt))
        have hSc : S < c := left_lt_add_div_two.2 hlt
        have hcg : c < ‖g p‖ := add_div_two_lt_right.2 hlt
        refine ⟨fun y => ((c : ℂ)⁻¹) * g y, isHolomorphic_const_mul hg (c : ℂ)⁻¹, ?_, ?_⟩
        · intro z hz
          have hgz : ‖g z‖ ≤ S := le_csSup hbdd ⟨z, hz, rfl⟩
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
          calc c⁻¹ * ‖g z‖ ≤ c⁻¹ * S :=
                mul_le_mul_of_nonneg_left hgz (inv_nonneg.2 hcpos.le)
            _ < c⁻¹ * c := mul_lt_mul_of_pos_left hSc (inv_pos.2 hcpos)
            _ = 1 := inv_mul_cancel₀ hcpos.ne'
        · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
          calc 1 = c⁻¹ * c := (inv_mul_cancel₀ hcpos.ne').symm
            _ < c⁻¹ * ‖g p‖ := mul_lt_mul_of_pos_left hcg (inv_pos.2 hcpos)
      choose f hfHolo hfKM hfGt using hexSep
      have hopenA : ∀ p : D, IsOpen {y : M | 1 < ‖f p y‖} := fun p =>
        isOpen_lt continuous_const (hfHolo p).continuous.norm
      have hcovD : D ⊆ ⋃ p : D, {y : M | 1 < ‖f p y‖} := fun y hy =>
        mem_iUnion.2 ⟨⟨y, hy⟩, hfGt ⟨y, hy⟩⟩
      obtain ⟨t, htCov⟩ := hDcomp.elim_finite_subcover (fun p : D => {y : M | 1 < ‖f p y‖})
        hopenA hcovD
      let P : Set M := G ∩ ⋂ p ∈ t, {y : M | ‖f p y‖ < 1}
      have hPopen : IsOpen P :=
        hGopen.inter (isOpen_biInter_finset fun p _ =>
          isOpen_lt (hfHolo p).continuous.norm continuous_const)
      have hHMP : HM ⊆ P := by
        intro y hy
        refine ⟨hHMC hy, mem_iInter₂.2 fun p _ => ?_⟩
        have himg : ((fun z => ‖f p z‖) '' KM).Nonempty := hKMne.image _
        obtain ⟨z, hz, hsup⟩ := (hKM.image (hfHolo p).continuous.norm).sSup_mem himg
        exact lt_of_le_of_lt (hy (f p) (hfHolo p)) (hsup ▸ hfKM p z hz)
      have hPWM : P ⊆ WM := fun y hy => hCWM (interior_subset hy.1)
      let V : Set X := Subtype.val '' P
      have hVopen : IsOpen V := hUopen.isOpenMap_subtype_val P hPopen
      have hVU : V ⊆ U := by
        rintro x ⟨y, _, rfl⟩
        exact y.2
      have hHV : H ⊆ V := Set.image_mono hHMP
      have hVW : V ⊆ W := by
        rintro x ⟨y, hy, rfl⟩
        exact hPWM hy
      let OV : Opens X := ⟨V, hVopen⟩
      let inc : OV → M := opensIncl hVU
      have hincInP : ∀ y : OV, inc y ∈ P := by
        intro y
        obtain ⟨z, hz, hEq⟩ := y.2
        have hzy : z = inc y := Subtype.ext hEq
        exact hzy ▸ hz
      have hVStein : IsSteinOpen n V := by
        refine ⟨hVopen, ?_⟩
        refine
          { t2 := inferInstance
            secondCountable := inferInstance
            isManifold := inferInstance
            holoConvex := fun L hL => by
              rcases L.eq_empty_or_nonempty with rfl | hLne
              · rw [holoHull_empty]
                exact isCompact_empty
              · let fp' : D → OV → ℂ := fun p => f p ∘ inc
                have hfp' : ∀ p : D, IsHolomorphic n (fp' p) := fun p =>
                  isHolomorphic_comp_opensIncl hVU (hfHolo p)
                let r : D → ℝ := fun p => sSup ((fun z => ‖fp' p z‖) '' L)
                have hrLt : ∀ p ∈ t, r p < 1 := by
                  intro p hp
                  have hcompImg := hL.image (hfp' p).continuous.norm
                  obtain ⟨z, _, hEq⟩ := hcompImg.sSup_mem (hLne.image _)
                  have hzLt : ‖fp' p z‖ < 1 := (mem_iInter₂.1 (hincInP z).2) p hp
                  exact hEq.symm.trans_lt hzLt
                let Q : Set M := closure G ∩ ⋂ p ∈ t, {y : M | ‖f p y‖ ≤ r p}
                have hQclosed : IsClosed Q :=
                  isClosed_closure.inter (isClosed_biInter fun p _ =>
                    isClosed_le (hfHolo p).continuous.norm continuous_const)
                have hQcomp : IsCompact Q :=
                  hclGcomp.of_isClosed_subset hQclosed Set.inter_subset_left
                have hQsubP : Q ⊆ P := by
                  rintro y ⟨hycl, hyLe⟩
                  have hyG : y ∈ G := by
                    by_contra hnotG
                    have hyD : y ∈ D := ⟨hycl, hnotG⟩
                    have hyU := htCov hyD
                    simp only [mem_iUnion] at hyU
                    obtain ⟨p, hpt, hgt⟩ := hyU
                    change 1 < ‖f p y‖ at hgt
                    have hle : ‖f p y‖ ≤ r p := (mem_iInter₂.1 hyLe) p hpt
                    exact not_lt_of_ge hle (lt_trans (hrLt p hpt) hgt)
                  refine ⟨hyG, mem_iInter₂.2 fun p hpt => ?_⟩
                  exact lt_of_le_of_lt ((mem_iInter₂.1 hyLe) p hpt) (hrLt p hpt)
                let Q' : Set OV := inc ⁻¹' Q
                have hQ'comp : IsCompact Q' := by
                  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQcomp
                  let toOV : Q → OV := fun q => ⟨q.1.1, ⟨q.1, hQsubP q.2, rfl⟩⟩
                  have htoOVcont : Continuous toOV :=
                    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
                  have hEq : Q' = toOV '' Set.univ := by
                    ext y
                    constructor
                    · intro hy
                      exact ⟨⟨inc y, hy⟩, trivial, Subtype.ext rfl⟩
                    · rintro ⟨⟨q, hq⟩, _, rfl⟩
                      exact hq
                  rw [hEq]
                  exact isCompact_univ.image htoOVcont
                have hHullSub : holoHull n L ⊆ Q' := by
                  intro y hy
                  refine ⟨subset_closure (hincInP y).1, mem_iInter₂.2 fun p _ => ?_⟩
                  exact hy (fp' p) (hfp' p)
                exact hQ'comp.of_isClosed_subset (isClosed_holoHull L) hHullSub
            holoSeparates := fun x y hxy => by
              have hne : inc x ≠ inc y := fun h => hxy (Subtype.ext (congrArg (fun z => z.1) h))
              obtain ⟨g, hg, hgx⟩ := hSM.holoSeparates hne
              exact ⟨g ∘ inc, isHolomorphic_comp_opensIncl hVU hg, hgx⟩
            holoCoords := holoCoords_of_opensIncl hVU hSM.holoCoords }
      exact ⟨V, hVStein, hHV, hVW⟩

/-- The intersection of two compact sets with Stein open neighborhood bases again has a Stein open
neighborhood basis. -/
private theorem hasSteinNhdsBasis_inter {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X)
    {H₁ H₂ : Set X} (hC₁ : IsCompact H₁) (hC₂ : IsCompact H₂)
    (hB₁ : HasSteinNhdsBasis n H₁) (hB₂ : HasSteinNhdsBasis n H₂) :
    HasSteinNhdsBasis n (H₁ ∩ H₂) := by
  have := hX.t2
  intro W hW hsub
  have hdisj : Disjoint (H₁ \ W) (H₂ \ W) :=
    Set.disjoint_left.2 fun x ⟨hx₁, hxW⟩ ⟨hx₂, _⟩ => hxW (hsub ⟨hx₁, hx₂⟩)
  obtain ⟨A₁, A₂, hA₁, hA₂, hsub₁, hsub₂, hAdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hC₁.diff hW) (hC₂.diff hW) hdisj
  obtain ⟨O₁, hO₁, hHO₁, hOW₁⟩ := hB₁ (W ∪ A₁) (hW.union hA₁) fun x hx =>
    by_cases (fun hxW : x ∈ W => Or.inl hxW) (fun hxW => Or.inr (hsub₁ ⟨hx, hxW⟩))
  obtain ⟨O₂, hO₂, hHO₂, hOW₂⟩ := hB₂ (W ∪ A₂) (hW.union hA₂) fun x hx =>
    by_cases (fun hxW : x ∈ W => Or.inl hxW) (fun hxW => Or.inr (hsub₂ ⟨hx, hxW⟩))
  refine ⟨O₁ ∩ O₂, isSteinOpen_inter hX hO₁ hO₂, Set.inter_subset_inter hHO₁ hHO₂, ?_⟩
  intro x ⟨hx₁, hx₂⟩
  rcases hOW₁ hx₁ with hxW | hxA₁
  · exact hxW
  · rcases hOW₂ hx₂ with hxW | hxA₂
    · exact hxW
    · exact False.elim (Set.disjoint_left.1 hAdisj hxA₁ hxA₂)

/-- A finite nonempty intersection of compact sets with Stein open neighborhood bases is compact
and has a Stein open neighborhood basis. -/
private theorem hasSteinNhdsBasis_biInter {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsSteinManifold n X)
    {I : Type u} (H : I → Set X) (hC : ∀ i : I, IsCompact (H i))
    (hB : ∀ i : I, HasSteinNhdsBasis n (H i)) :
    ∀ {t : Finset I}, t.Nonempty →
      IsCompact (⋂ i ∈ t, H i) ∧ HasSteinNhdsBasis n (⋂ i ∈ t, H i) := by
  have := hX.t2
  classical
  intro t ht
  refine Finset.Nonempty.cons_induction ?_ ?_ ht
  · intro a
    simp [hC a, hB a]
  · intro a _ _ _ ih
    simp only [Finset.mem_cons, iInter_iInter_eq_or_left]
    exact ⟨(hC a).inter ih.1, hasSteinNhdsBasis_inter hX (hC a) ih.1 (hB a) ih.2⟩

/-- Implication (1) ⇒ (2): a compact subset `K` with a Stein open neighborhood basis is the
intersection of a decreasing sequence of Stein open subsets of `X`. -/
private theorem isDecreasingSteinOpenInter_of_hasSteinNhdsBasis
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (hX : IsSteinManifold n X) {K : Set X} (hK : IsCompact K)
    (hBasis : HasSteinNhdsBasis n K) :
    IsDecreasingSteinOpenInter n K := by
  have := hX.t2
  have := hX.secondCountable
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℂ) X
  obtain ⟨B, hBcount, _, hBbasis⟩ := exists_countable_basis X
  let S : Set (Set X) := {(closure b)ᶜ | b ∈ {b ∈ B | Disjoint K (closure b)}}
  have hScount : S.Countable :=
    (hBcount.mono fun _ hb => hb.1).image fun b => (closure b)ᶜ
  have hSopen : ∀ W ∈ S, IsOpen W ∧ K ⊆ W := by
    rintro _ ⟨b, ⟨_, hdisj⟩, rfl⟩
    exact ⟨isClosed_closure.isOpen_compl, hdisj.subset_compl_right⟩
  have hSinter : ∀ x : X, (∀ W ∈ S, x ∈ W) ↔ x ∈ K := by
    intro x
    constructor
    · intro hx
      by_contra hxK
      obtain ⟨C, hCcomp, hCnhds, hCsub⟩ := exists_compact_subset hK.isClosed.isOpen_compl hxK
      obtain ⟨b, hbB, hxb, hbC⟩ := hBbasis.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hCnhds)
      have hclC : closure b ⊆ C := closure_minimal hbC hCcomp.isClosed
      have hdisj : Disjoint K (closure b) :=
        Set.disjoint_left.2 fun y hyK hycl => (hCsub (hclC hycl)) hyK
      have hWmem : (closure b)ᶜ ∈ S := ⟨b, ⟨hbB, hdisj⟩, rfl⟩
      exact hx _ hWmem (subset_closure hxb)
    · intro hxK W hW
      exact (hSopen W hW).2 hxK
  have hexSeq : ∃ W : ℕ → Set X,
      (∀ j : ℕ, IsOpen (W j) ∧ K ⊆ W j) ∧ K = ⋂ j : ℕ, W j := by
    rcases S.eq_empty_or_nonempty with hSempty | hSne
    · refine ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, Set.subset_univ K⟩, ?_⟩
      ext x
      simp only [mem_iInter, mem_univ, forall_const, iff_true]
      exact (hSinter x).1 fun _ hW => False.elim (Set.notMem_empty _ (hSempty ▸ hW))
    · obtain ⟨W, hWrange⟩ := hScount.exists_eq_range hSne
      refine ⟨W, fun j => hSopen (W j) (hWrange.symm ▸ mem_range_self j), ?_⟩
      ext x
      simp only [mem_iInter]
      refine ⟨fun hxK j => (hSopen (W j) (hWrange.symm ▸ mem_range_self j)).2 hxK,
        fun hx => (hSinter x).1 fun A hA => ?_⟩
      obtain ⟨j, rfl⟩ : A ∈ range W := hWrange ▸ hA
      exact hx j
  obtain ⟨W, hW, hKeq⟩ := hexSeq
  have hStep : ∀ U : {A : Set X // IsOpen A ∧ K ⊆ A},
      ∃ U' : {A : Set X // IsSteinOpen n A ∧ K ⊆ A}, (U' : Set X) ⊆ U := by
    rintro ⟨A, hAopen, hKA⟩
    obtain ⟨U', hU'stein, hKU', hU'A⟩ := hBasis A hAopen hKA
    exact ⟨⟨U', hU'stein, hKU'⟩, hU'A⟩
  choose lift hlift using hStep
  let seq : ℕ → {A : Set X // IsSteinOpen n A ∧ K ⊆ A} :=
    Nat.rec (lift ⟨W 0, (hW 0).1, (hW 0).2⟩) fun j prev =>
      lift ⟨prev.1 ∩ W (j + 1), prev.2.1.1.inter (hW (j + 1)).1,
        Set.subset_inter prev.2.2 (hW (j + 1)).2⟩
  refine ⟨fun j => (seq j).1, ?_, fun j => (seq j).2.1, ?_⟩
  · refine antitone_nat_of_succ_le fun j => ?_
    exact Subset.trans (hlift _) Set.inter_subset_left
  · apply Subset.antisymm
    · exact subset_iInter fun j => (seq j).2.2
    · intro x hx
      rw [hKeq]
      refine mem_iInter.2 fun j => ?_
      have hxj : x ∈ (seq j).1 := mem_iInter.1 hx j
      cases j with
      | zero => exact hlift _ hxj
      | succ k => exact (hlift _ hxj).2

/-- Implication (2) ⇒ (3): a decreasing sequence of Stein opens is a family of Stein opens. -/
private theorem isSteinOpenFamilyInter_of_isDecreasing
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {K : Set X} (h : IsDecreasingSteinOpenInter n K) :
    IsSteinOpenFamilyInter n K := by
  obtain ⟨V, _, hV, hKeq⟩ := h
  refine ⟨ULift.{u} ℕ, fun i => V i.down, fun i => hV i.down, ?_⟩
  rw [hKeq]
  ext x
  simp [ULift.forall]

/-- Implication (3) ⇒ (1): any compact intersection of Stein open subsets of a Stein manifold `X`
admits a Stein open neighborhood basis in `X`. -/
private theorem hasSteinNhdsBasis_of_isSteinOpenFamilyInter
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (hX : IsSteinManifold n X) {K : Set X} (hK : IsCompact K)
    (hFam : IsSteinOpenFamilyInter n K) :
    HasSteinNhdsBasis n K := by
  have := hX.t2
  obtain ⟨I, U, hU, hKeq⟩ := hFam
  intro W hW hKW
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have hKU : ∀ i : I, K ⊆ U i := fun i => hKeq ▸ iInter_subset U i
    choose H hHcomp hKH hHU hHbasis using
      fun i : I => exists_steinCompact_hull hX (hU i) hK (hKU i)
    have hcov : H i₀ \ W ⊆ ⋃ i : I, (H i)ᶜ := by
      rintro x ⟨_, hxW⟩
      by_contra hnot
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnot
      have hxK : x ∈ K := hKeq.symm ▸ mem_iInter.2 fun i => hHU i (hnot i)
      exact hxW (hKW hxK)
    obtain ⟨s, hsCov⟩ := (hHcomp i₀ |>.diff hW).elim_finite_subcover
      (fun i : I => (H i)ᶜ) (fun i => (hHcomp i).isClosed.isOpen_compl) hcov
    classical
    let t : Finset I := insert i₀ s
    have htSub : (⋂ i ∈ t, H i) ⊆ W := by
      intro x hx
      by_contra hxW
      have hx₀ : x ∈ H i₀ := (mem_iInter₂.1 hx) i₀ (Finset.mem_insert_self i₀ s)
      have hxU := hsCov ⟨hx₀, hxW⟩
      simp only [mem_iUnion, mem_compl_iff] at hxU
      obtain ⟨i, his, hnotHi⟩ := hxU
      exact hnotHi ((mem_iInter₂.1 hx) i (Finset.mem_insert_of_mem his))
    have hKt : K ⊆ ⋂ i ∈ t, H i := subset_iInter₂ fun i _ => hKH i
    have htBasis := (hasSteinNhdsBasis_biInter hX H hHcomp hHbasis (Finset.insert_nonempty i₀ s)).2
    obtain ⟨O, hOstein, htO, hOW⟩ := htBasis W hW htSub
    exact ⟨O, hOstein, Subset.trans hKt htO, hOW⟩
  · have : IsEmpty I := not_nonempty_iff.1 hI
    have hKuniv : K = Set.univ := by
      rw [hKeq]
      exact iInter_of_empty U
    have hWuniv : W = Set.univ := Set.eq_univ_of_subset hKW hKuniv
    exact ⟨Set.univ, isSteinOpen_univ hX, Set.subset_univ K, hWuniv ▸ Subset.rfl⟩

end BasicHelpers

end OMA.P_mo_442036

universe u in
theorem OMA.solution : type_of% @OMA.S_mo_442036.main := fun n _ _ _ hX K hK =>
  have h12 : OMA.S_mo_442036.HasSteinNhdsBasis n K →
      OMA.S_mo_442036.IsDecreasingSteinOpenInter n K :=
    OMA.P_mo_442036.isDecreasingSteinOpenInter_of_hasSteinNhdsBasis hX hK
  have h23 : OMA.S_mo_442036.IsDecreasingSteinOpenInter n K →
      OMA.S_mo_442036.IsSteinOpenFamilyInter n K :=
    OMA.P_mo_442036.isSteinOpenFamilyInter_of_isDecreasing
  have h31 : OMA.S_mo_442036.IsSteinOpenFamilyInter n K →
      OMA.S_mo_442036.HasSteinNhdsBasis n K :=
    OMA.P_mo_442036.hasSteinNhdsBasis_of_isSteinOpenFamilyInter hX hK
  ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩
