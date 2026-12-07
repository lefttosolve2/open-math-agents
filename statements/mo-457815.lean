import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Can `Rep(G)` tell us whether `G` is discrete?

Source: https://mathoverflow.net/questions/457815 (André Henriques, 2023-11-05; CC BY-SA 4.0).

Given a locally compact group `G`, let `Rep(G)` be its category of strongly continuous unitary
representations on complex Hilbert spaces, with `G`-equivariant bounded linear maps as morphisms,
the Hilbert space tensor product as symmetric monoidal structure, and the operator adjoint as
`†`-operation. The question asks whether there is a property of the symmetric monoidal
`†`-category `Rep(G)` which is equivalent to `G` being discrete.

Conventions:
* Locally compact groups are locally compact Hausdorff topological groups `G : Type u` in an
  arbitrary universe `u` (without assuming second countability, metrizability, or `σ`-compactness).
* Objects of `UnitaryRep G` are complex Hilbert spaces in `Type u` equipped with a strongly
  continuous unitary action `ρ : G →* (Space ≃ₗᵢ[ℂ] Space)`. Morphisms are `G`-equivariant
  continuous `ℂ`-linear maps, and `†` is `ContinuousLinearMap.adjoint`.
* The tensor product of representations is `UniformSpace.Completion (V.Space ⊗[ℂ] W.Space)`
  (the Hilbert space completion of Mathlib's inner-product tensor product) with the diagonal
  unitary action; the unit object is the one-dimensional complex Hilbert space
  `EuclideanSpace ℂ (ULift (Fin 1))` with the trivial action; the associator, unitors, and
  symmetry braiding are the induced unitary isomorphisms.
* A symmetric monoidal `†`-category (`SymMonoidalDaggerCat`) is a symmetric monoidal category
  equipped with a contravariant involutive identity-on-objects `†` compatible with `⊗` and whose
  associator, unitors, and braiding are unitary. A unitary equivalence (`SymMonoidalDaggerEquiv`)
  is a full, faithful, unitarily essentially surjective braided monoidal `†`-functor with unitary
  monoidal coherence isomorphisms.
* A property of symmetric monoidal `†`-categories is a predicate on `SymMonoidalDaggerCat.{u}`
  invariant under `SymMonoidalDaggerEquiv`. We state the affirmative answer.
-/

namespace OMA.S_mo_457815

open CategoryTheory MonoidalCategory UniformSpace
open scoped TensorProduct

universe u

/-- A symmetric monoidal `†`-category. -/
structure SymMonoidalDaggerCat : Type (u + 2) where
  Obj : Type (u + 1)
  [instCategory : Category.{u} Obj]
  [instMonoidal : MonoidalCategory.{u} Obj]
  [instSymmetric : SymmetricCategory.{u} Obj]
  dagger : ∀ {X Y : Obj}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ X : Obj, dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z),
    dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : Obj} (f : X ⟶ Y), dagger (dagger f) = f
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator : ∀ X Y Z : Obj, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor : ∀ X : Obj, dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor : ∀ X : Obj, dagger (ρ_ X).hom = (ρ_ X).inv
  dagger_braiding : ∀ X Y : Obj, dagger (β_ X Y).hom = (β_ X Y).inv

instance instCatOfSMD (C : SymMonoidalDaggerCat.{u}) : Category.{u} C.Obj := C.instCategory
instance instMonOfSMD (C : SymMonoidalDaggerCat.{u}) : MonoidalCategory.{u} C.Obj := C.instMonoidal
instance instSymOfSMD (C : SymMonoidalDaggerCat.{u}) : SymmetricCategory.{u} C.Obj :=
  C.instSymmetric

/-- A unitary equivalence of symmetric monoidal `†`-categories. -/
structure SymMonoidalDaggerEquiv (C D : SymMonoidalDaggerCat.{u}) where
  functor : C.Obj ⥤ D.Obj
  [instFull : functor.Full]
  [instFaithful : functor.Faithful]
  [instBraided : functor.Braided]
  unitary_essSurj : ∀ Y : D.Obj, ∃ (X : C.Obj) (u : functor.obj X ⟶ Y),
    u ≫ D.dagger u = 𝟙 (functor.obj X) ∧ D.dagger u ≫ u = 𝟙 Y
  map_dagger : ∀ {X Y : C.Obj} (f : X ⟶ Y),
    functor.map (C.dagger f) = D.dagger (functor.map f)
  dagger_ε : D.dagger (Functor.LaxMonoidal.ε functor) = Functor.OplaxMonoidal.η functor
  dagger_μ : ∀ X Y : C.Obj,
    D.dagger (Functor.LaxMonoidal.μ functor X Y) = Functor.OplaxMonoidal.δ functor X Y

/-- A strongly continuous unitary representation of `G` on a complex Hilbert space. -/
structure UnitaryRep (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) where
  Space : Type u
  [instNormed : NormedAddCommGroup Space]
  [instInner : InnerProductSpace ℂ Space]
  [instComplete : CompleteSpace Space]
  ρ : G →* (Space ≃ₗᵢ[ℂ] Space)
  continuous_act : ∀ v : Space, Continuous (fun g : G => ρ g v)

instance instRepNormed {G : Type u} [Group G] [TopologicalSpace G] (V : UnitaryRep.{u} G) :
    NormedAddCommGroup V.Space := V.instNormed
instance instRepInner {G : Type u} [Group G] [TopologicalSpace G] (V : UnitaryRep.{u} G) :
    InnerProductSpace ℂ V.Space := V.instInner
instance instRepComplete {G : Type u} [Group G] [TopologicalSpace G] (V : UnitaryRep.{u} G) :
    CompleteSpace V.Space := V.instComplete

/-- A `G`-equivariant continuous `ℂ`-linear map between unitary representations. -/
structure Intertwiner {G : Type u} [Group G] [TopologicalSpace G]
    (V W : UnitaryRep.{u} G) : Type u where
  hom : V.Space →L[ℂ] W.Space
  equivariant : ∀ (g : G) (v : V.Space), hom (V.ρ g v) = W.ρ g (hom v)

instance unitaryRepCategory (G : Type u) [Group G] [TopologicalSpace G] :
    Category.{u} (UnitaryRep.{u} G) where
  Hom V W := Intertwiner V W
  id V := ⟨ContinuousLinearMap.id ℂ V.Space, fun _ _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x v =>
    (congrArg g.hom (f.equivariant x v)).trans (g.equivariant x (f.hom v))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Continuous `ℂ`-bilinear tensor product map `E →L[ℂ] F →L[ℂ] E ⊗[ℂ] F`. -/
noncomputable def tmulCLM (E F : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    E →L[ℂ] F →L[ℂ] E ⊗[ℂ] F :=
  LinearMap.mkContinuous₂ (TensorProduct.mk ℂ E F) 1 fun x y =>
    (TensorProduct.norm_tmul x y).trans_le
      (le_of_eq (congrArg (· * ‖y‖) (one_mul ‖x‖).symm))

/-- Continuous `ℂ`-linear inclusion of a pre-Hilbert space into its uniform completion. -/
noncomputable def toComplCLM (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →L[ℂ] Completion E :=
  Completion.toComplL (𝕜 := ℂ) (E := E)

/-- Linear isometric inclusion of a pre-Hilbert space into its uniform completion. -/
noncomputable def toComplLI (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →ₗᵢ[ℂ] Completion E :=
  ⟨(toComplCLM E).toLinearMap, Completion.norm_coe⟩

/-- Continuous extension of a continuous `ℂ`-linear map between pre-Hilbert spaces to their
uniform completions. -/
noncomputable def mapComplCLM {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : E →L[ℂ] F) : Completion E →L[ℂ] Completion F :=
  ((toComplCLM F).comp f).extend (toComplCLM E)

/-- Extension of a linear isometry with dense range to a linear isometric equivalence on the
completion. -/
noncomputable def denseIsometryEquiv {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i : E →ₗᵢ[ℂ] F) (hd : DenseRange i) : Completion E ≃ₗᵢ[ℂ] F :=
  let toF : Completion E →L[ℂ] F := i.toContinuousLinearMap.extend (toComplCLM E)
  let hc : ∀ a : E, toF a = i a :=
    ContinuousLinearMap.extend_eq i.toContinuousLinearMap
      (e := toComplCLM E) Completion.denseRange_coe (Completion.isUniformInducing_coe E)
  let iso : Completion E →ₗᵢ[ℂ] F :=
    ⟨toF.toLinearMap, fun x => Completion.induction_on x
      (isClosed_eq (continuous_norm.comp toF.continuous) continuous_norm)
      (fun a => (congrArg norm (hc a)).trans ((i.norm_map a).trans (Completion.norm_coe a).symm))⟩
  LinearIsometryEquiv.ofSurjective iso fun y =>
    let hsub : Set.range i ⊆ Set.range iso := fun _ h =>
      Exists.elim h fun a ha => ⟨a, (hc a).trans ha⟩
    let hmem : y ∈ closure (Set.range iso) := closure_mono hsub (hd y)
    let hcl : closure (Set.range iso) = Set.range iso :=
      iso.isometry.isUniformInducing.isComplete_range.isClosed.closure_eq
    show y ∈ Set.range iso from Eq.mp (congrArg (y ∈ ·) hcl) hmem

/-- Extension of a linear isometry with dense range, packaged with its action on embedded points. -/
noncomputable def mapComplLIE {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) : Completion E ≃ₗᵢ[ℂ] Completion F :=
  denseIsometryEquiv ((toComplLI F).comp e.toLinearIsometry)
    (Completion.denseRange_coe.comp e.surjective.denseRange
      (Completion.uniformContinuous_coe F).continuous)

/-- Unitary isomorphism in `UnitaryRep G` induced by an equivariant linear isometric equivalence. -/
noncomputable def isoOfLIE {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} (e : V.Space ≃ₗᵢ[ℂ] W.Space)
    (heq : ∀ (g : G) (v : V.Space), e (V.ρ g v) = W.ρ g (e v)) : V ≅ W :=
  let ieq {A B : UnitaryRep.{u} G} (f₁ f₂ : A ⟶ B) (h : f₁.hom = f₂.hom) : f₁ = f₂ :=
    match f₁, f₂, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let hom : V ⟶ W := ⟨e.toLinearIsometry.toContinuousLinearMap, heq⟩
  let inv : W ⟶ V := ⟨e.symm.toLinearIsometry.toContinuousLinearMap, fun g w =>
    e.injective ((e.apply_symm_apply (W.ρ g w)).trans
      ((congrArg (W.ρ g) (e.apply_symm_apply w).symm).trans
        (heq g (e.symm w)).symm))⟩
  { hom := hom
    inv := inv
    hom_inv_id := ieq (hom ≫ inv) (𝟙 V) (ContinuousLinearMap.ext e.symm_apply_apply)
    inv_hom_id := ieq (inv ≫ hom) (𝟙 W) (ContinuousLinearMap.ext e.apply_symm_apply) }

/-- Canonical isometric identification `EuclideanSpace ℂ (ULift (Fin 1)) ≃ₗᵢ[ℂ] ℂ`. -/
noncomputable def unitSpaceEquiv : EuclideanSpace ℂ (ULift.{u} (Fin 1)) ≃ₗᵢ[ℂ] ℂ :=
  let u0 : ULift.{u} (Fin 1) := ULift.up 0
  let e0 : EuclideanSpace ℂ (ULift.{u} (Fin 1)) := PiLp.single 2 u0 (1 : ℂ)
  let he0 : ‖e0‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : ULift.{u} (Fin 1) => ℂ) u0 (1 : ℂ)).trans norm_one
  let i : ℂ →ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 1)) :=
    { toFun := fun z => z • e0
      map_add' := fun z w => add_smul z w e0
      map_smul' := fun z w => mul_smul z w e0
      norm_map' := fun z => (norm_smul z e0).trans
        ((congrArg (‖z‖ * ·) he0).trans (mul_one ‖z‖)) }
  (LinearIsometryEquiv.ofSurjective i fun x =>
    ⟨x.ofLp u0, (WithLp.ofLp_injective 2) (funext fun ⟨k⟩ =>
      let hk : ULift.up k = u0 := congrArg ULift.up (Subsingleton.elim k 0)
      let h1 : e0.ofLp u0 = 1 :=
        Pi.single_eq_same (M := fun _ : ULift.{u} (Fin 1) => ℂ) u0 (1 : ℂ)
      hk.symm ▸ ((congrArg (x.ofLp u0 * ·) h1).trans (mul_one (x.ofLp u0))))⟩).symm

/-- Canonical embedded elementary tensor in `Completion (E ⊗ F)`. -/
noncomputable abbrev ctmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E) (f : F) : Completion (E ⊗[ℂ] F) :=
  ((e ⊗ₜ[ℂ] f : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))

/-- Trivial one-dimensional unitary representation of `G`. -/
noncomputable abbrev repUnit (G : Type u) [Group G] [TopologicalSpace G] : UnitaryRep.{u} G where
  Space := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  ρ :=
    { toFun := fun _ => LinearIsometryEquiv.refl ℂ _
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  continuous_act _ := continuous_const

/-- Diagonal unitary action of `G` on `Completion (V.Space ⊗[ℂ] W.Space)`. -/
noncomputable def repTensorAct {G : Type u} [Group G] [TopologicalSpace G]
    (V W : UnitaryRep.{u} G) :
    G →* (Completion (V.Space ⊗[ℂ] W.Space) ≃ₗᵢ[ℂ] Completion (V.Space ⊗[ℂ] W.Space)) :=
  let E := V.Space ⊗[ℂ] W.Space
  let act (g : G) : Completion E ≃ₗᵢ[ℂ] Completion E :=
    mapComplLIE (TensorProduct.congrIsometry (V.ρ g) (W.ρ g))
  let hcoe (g : G) (a : E) :
      act g a = ((TensorProduct.congrIsometry (V.ρ g) (W.ρ g) a : E) : Completion E) :=
    ContinuousLinearMap.extend_eq
      (((toComplLI E).comp
        (TensorProduct.congrIsometry (V.ρ g) (W.ρ g)).toLinearIsometry).toContinuousLinearMap)
      (e := toComplCLM E) Completion.denseRange_coe (Completion.isUniformInducing_coe E) a
  { toFun := act
    map_one' := LinearIsometryEquiv.ext fun x => Completion.induction_on x
      (isClosed_eq (act 1).continuous continuous_id) fun a =>
      (hcoe 1 a).trans (TensorProduct.induction_on a rfl
        (fun v w => congrArg (toComplCLM E) (congrArg₂ (· ⊗ₜ[ℂ] ·)
          (LinearIsometryEquiv.congr_fun V.ρ.map_one v)
          (LinearIsometryEquiv.congr_fun W.ρ.map_one w)))
        (fun u₁ u₂ h₁ h₂ =>
          ((congrArg (toComplCLM E) (map_add _ u₁ u₂)).trans (Completion.coe_add _ _)).trans
            ((congrArg₂ (· + ·) h₁ h₂).trans (Completion.coe_add u₁ u₂).symm)))
    map_mul' := fun g h => LinearIsometryEquiv.ext fun x => Completion.induction_on x
      (isClosed_eq (act (g * h)).continuous ((act g).continuous.comp (act h).continuous))
      fun a =>
        let hmul : TensorProduct.congrIsometry (V.ρ (g * h)) (W.ρ (g * h)) a =
            TensorProduct.congrIsometry (V.ρ g) (W.ρ g)
              (TensorProduct.congrIsometry (V.ρ h) (W.ρ h) a) :=
          TensorProduct.induction_on a rfl
            (fun v w => congrArg₂ (· ⊗ₜ[ℂ] ·)
              (LinearIsometryEquiv.congr_fun (V.ρ.map_mul g h) v)
              (LinearIsometryEquiv.congr_fun (W.ρ.map_mul g h) w))
            (fun u₁ u₂ h₁ h₂ => (map_add _ u₁ u₂).trans
              ((congrArg₂ (· + ·) h₁ h₂).trans
                ((congrArg _ (map_add _ u₁ u₂)).trans (map_add _ _ _)).symm))
        (hcoe (g * h) a).trans
          ((congrArg (toComplCLM E) hmul).trans
            ((hcoe g _).symm.trans (congrArg (act g) (hcoe h a).symm))) }

/-- Completed Hilbert tensor product of two unitary representations. -/
noncomputable abbrev repTensor {G : Type u} [Group G] [TopologicalSpace G]
    (V W : UnitaryRep.{u} G) : UnitaryRep.{u} G where
  Space := Completion (V.Space ⊗[ℂ] W.Space)
  ρ := repTensorAct V W
  continuous_act x :=
    let E := V.Space ⊗[ℂ] W.Space
    let act := repTensorAct V W
    let hcoe (g : G) (a : E) :
        act g a = toComplCLM E (TensorProduct.congrIsometry (V.ρ g) (W.ρ g) a) :=
      ContinuousLinearMap.extend_eq _
        (e := toComplCLM E) Completion.denseRange_coe (Completion.isUniformInducing_coe E) a
    let hclosed : IsClosed {z : Completion E | Continuous (fun g : G => act g z)} :=
      isClosed_of_closure_subset fun z hz => continuous_iff_continuousAt.mpr fun g =>
        Metric.continuousAt_iff'.mpr fun ε hε =>
          let hε3 : 0 < ε / 3 := div_pos hε zero_lt_three
          let ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.mp hz (ε / 3) hε3
          (Metric.continuousAt_iff'.mp hy.continuousAt (ε / 3) hε3).mono fun h hh =>
            lt_of_le_of_lt (dist_triangle4 (act h z) (act h y) (act g y) (act g z))
              (lt_of_lt_of_le
                (add_lt_add (add_lt_add
                  (((act h).isometry.dist_eq z y).trans_lt hyz) hh)
                  (((act g).isometry.dist_eq y z).trans_lt (dist_comm y z ▸ hyz)))
                (le_of_eq (add_thirds ε)))
    let htmul (v : V.Space) (w : W.Space) :
        Continuous (fun g : G => V.ρ g v ⊗ₜ[ℂ] W.ρ g w) :=
      ((tmulCLM V.Space W.Space).continuous.comp (V.continuous_act v)).clm_apply
        (W.continuous_act w)
    let hlin (a : E) : Continuous (fun g : G => TensorProduct.congrIsometry (V.ρ g) (W.ρ g) a) :=
      TensorProduct.induction_on (motive := fun b =>
          Continuous (fun g : G => TensorProduct.congrIsometry (V.ρ g) (W.ρ g) b))
        a continuous_const htmul
        (fun u₁ u₂ h₁ h₂ =>
          (h₁.add h₂).congr fun g =>
            (map_add (TensorProduct.congrIsometry (V.ρ g) (W.ρ g)) u₁ u₂).symm)
    Completion.induction_on x hclosed fun a =>
      ((toComplCLM E).continuous.comp (hlin a)).congr fun g => (hcoe g a).symm

/-- Continuous `ℂ`-linear right slice `a ↦ ctmul a b` into `(repTensor A B).Space`. -/
noncomputable def ctmulRightCLM {G : Type u} [Group G] [TopologicalSpace G]
    (A B : UnitaryRep.{u} G) (b : B.Space) : A.Space →L[ℂ] (repTensor A B).Space :=
  (toComplCLM (A.Space ⊗[ℂ] B.Space)).comp ((tmulCLM A.Space B.Space).flip b)

/-- Continuous `ℂ`-linear left slice `b ↦ ctmul a b` into `(repTensor A B).Space`. -/
noncomputable def ctmulLeftCLM {G : Type u} [Group G] [TopologicalSpace G]
    (A B : UnitaryRep.{u} G) (a : A.Space) : B.Space →L[ℂ] (repTensor A B).Space :=
  (toComplCLM (A.Space ⊗[ℂ] B.Space)).comp (tmulCLM A.Space B.Space a)

/-- Tensor product of morphisms in `UnitaryRep G`, bundled with its action on elementary
tensors. -/
noncomputable def repTensorHomPack {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂) :
    { h : repTensor V₁ V₂ ⟶ repTensor W₁ W₂ //
      ∀ (v₁ : V₁.Space) (v₂ : V₂.Space), h.hom (ctmul v₁ v₂) = ctmul (f₁.hom v₁) (f₂.hom v₂) } :=
  let E₁ := V₁.Space ⊗[ℂ] V₂.Space
  let E₂ := W₁.Space ⊗[ℂ] W₂.Space
  let F : Completion E₁ →L[ℂ] Completion E₂ := mapComplCLM (TensorProduct.mapL f₁.hom f₂.hom)
  let hF (a : E₁) : F a = (TensorProduct.mapL f₁.hom f₂.hom a : Completion E₂) :=
    ContinuousLinearMap.extend_eq ((toComplCLM E₂).comp (TensorProduct.mapL f₁.hom f₂.hom))
      (e := toComplCLM E₁) Completion.denseRange_coe (Completion.isUniformInducing_coe E₁) a
  let heqv (g : G) (x : Completion E₁) :
      F (repTensorAct V₁ V₂ g x) = repTensorAct W₁ W₂ g (F x) :=
    let hV (a : E₁) : repTensorAct V₁ V₂ g a =
        (TensorProduct.congrIsometry (V₁.ρ g) (V₂.ρ g) a : Completion E₁) :=
      ContinuousLinearMap.extend_eq _
        (e := toComplCLM E₁) Completion.denseRange_coe (Completion.isUniformInducing_coe E₁) a
    let hW (b : E₂) : repTensorAct W₁ W₂ g b =
        (TensorProduct.congrIsometry (W₁.ρ g) (W₂.ρ g) b : Completion E₂) :=
      ContinuousLinearMap.extend_eq _
        (e := toComplCLM E₂) Completion.denseRange_coe (Completion.isUniformInducing_coe E₂) b
    Completion.induction_on x
      (isClosed_eq (F.continuous.comp (repTensorAct V₁ V₂ g).continuous)
        ((repTensorAct W₁ W₂ g).continuous.comp F.continuous))
      fun a =>
        let halg : TensorProduct.mapL f₁.hom f₂.hom
              (TensorProduct.congrIsometry (V₁.ρ g) (V₂.ρ g) a) =
            TensorProduct.congrIsometry (W₁.ρ g) (W₂.ρ g) (TensorProduct.mapL f₁.hom f₂.hom a) :=
          TensorProduct.induction_on a rfl
            (fun v₁ v₂ => congrArg₂ (· ⊗ₜ[ℂ] ·) (f₁.equivariant g v₁) (f₂.equivariant g v₂))
            (fun u₁ u₂ h₁ h₂ =>
              ((congrArg _ (map_add _ u₁ u₂)).trans (map_add _ _ _)).trans
                ((congrArg₂ (· + ·) h₁ h₂).trans
                  ((congrArg _ (map_add _ u₁ u₂)).trans (map_add _ _ _)).symm))
        (congrArg F (hV a)).trans
          ((hF _).trans ((congrArg (toComplCLM E₂) halg).trans
            ((hW _).symm.trans (congrArg (repTensorAct W₁ W₂ g) (hF a).symm))))
  ⟨Intertwiner.mk (V := repTensor V₁ V₂) (W := repTensor W₁ W₂) F heqv,
    fun v₁ v₂ => hF (v₁ ⊗ₜ[ℂ] v₂)⟩

/-- Tensor product of morphisms in `UnitaryRep G`. -/
noncomputable def repTensorHom {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂) :
    repTensor V₁ V₂ ⟶ repTensor W₁ W₂ :=
  (repTensorHomPack f₁ f₂).1

/-- Three-fold left completion identification
`Completion ((E ⊗ F) ⊗ K) ≃ₗᵢ Completion (Completion (E ⊗ F) ⊗ K)`. -/
noncomputable def assocLeftLIE (E F K : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Completion ((E ⊗[ℂ] F) ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (Completion (E ⊗[ℂ] F) ⊗[ℂ] K) :=
  let M := Completion (E ⊗[ℂ] F) ⊗[ℂ] K
  let i1 : (E ⊗[ℂ] F) ⊗[ℂ] K →ₗᵢ[ℂ] M := (toComplLI (E ⊗[ℂ] F)).rTensor K
  let hd1 : DenseRange i1 := fun z =>
    TensorProduct.induction_on (motive := fun w => w ∈ closure (Set.range i1)) z
      (subset_closure ⟨0, i1.map_zero⟩)
      (fun x k =>
        let fk : Completion (E ⊗[ℂ] F) →L[ℂ] M :=
          (tmulCLM (Completion (E ⊗[ℂ] F)) K).flip k
        mem_closure_iff.mpr fun U hU hx =>
          let ⟨_, hU', ⟨a, ha⟩⟩ :=
            mem_closure_iff.mp (Completion.denseRange_coe x) (fk ⁻¹' U)
              (hU.preimage fk.continuous) hx
          ⟨fk a, ha.symm ▸ hU', ⟨a ⊗ₜ[ℂ] k, rfl⟩⟩)
      (fun u v hu hv => mem_closure_iff.mpr fun U hU huv =>
        let ⟨W₁, W₂, hW₁, hW₂, huW, hvW, hsub⟩ :=
          isOpen_prod_iff.mp (hU.preimage continuous_add) u v huv
        let ⟨_, hy₁, ⟨a₁, ha₁⟩⟩ := mem_closure_iff.mp hu W₁ hW₁ huW
        let ⟨_, hy₂, ⟨a₂, ha₂⟩⟩ := mem_closure_iff.mp hv W₂ hW₂ hvW
        let hm1 : i1 a₁ ∈ W₁ := ha₁.symm ▸ hy₁
        let hm2 : i1 a₂ ∈ W₂ := ha₂.symm ▸ hy₂
        let hsum : i1 a₁ + i1 a₂ ∈ U := @hsub (i1 a₁, i1 a₂) ⟨hm1, hm2⟩
        ⟨i1 a₁ + i1 a₂, hsum, ⟨a₁ + a₂, i1.map_add a₁ a₂⟩⟩)
  denseIsometryEquiv (F := Completion M) ((toComplLI M).comp i1)
    (Completion.denseRange_coe.comp hd1 (Completion.uniformContinuous_coe M).continuous)

/-- Three-fold right completion identification
`Completion (E ⊗ (F ⊗ K)) ≃ₗᵢ Completion (E ⊗ Completion (F ⊗ K))`. -/
noncomputable def assocRightLIE (E F K : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Completion (E ⊗[ℂ] (F ⊗[ℂ] K)) ≃ₗᵢ[ℂ] Completion (E ⊗[ℂ] Completion (F ⊗[ℂ] K)) :=
  let M := E ⊗[ℂ] Completion (F ⊗[ℂ] K)
  let i1 : E ⊗[ℂ] (F ⊗[ℂ] K) →ₗᵢ[ℂ] M := (toComplLI (F ⊗[ℂ] K)).lTensor E
  let hd1 : DenseRange i1 := fun z =>
    TensorProduct.induction_on (motive := fun w => w ∈ closure (Set.range i1)) z
      (subset_closure ⟨0, i1.map_zero⟩)
      (fun e x =>
        let fe : Completion (F ⊗[ℂ] K) →L[ℂ] M := tmulCLM E (Completion (F ⊗[ℂ] K)) e
        mem_closure_iff.mpr fun U hU hx =>
          let ⟨_, hU', ⟨a, ha⟩⟩ :=
            mem_closure_iff.mp (Completion.denseRange_coe x) (fe ⁻¹' U)
              (hU.preimage fe.continuous) hx
          ⟨fe a, ha.symm ▸ hU', ⟨e ⊗ₜ[ℂ] a, rfl⟩⟩)
      (fun u v hu hv => mem_closure_iff.mpr fun U hU huv =>
        let ⟨W₁, W₂, hW₁, hW₂, huW, hvW, hsub⟩ :=
          isOpen_prod_iff.mp (hU.preimage continuous_add) u v huv
        let ⟨_, hy₁, ⟨a₁, ha₁⟩⟩ := mem_closure_iff.mp hu W₁ hW₁ huW
        let ⟨_, hy₂, ⟨a₂, ha₂⟩⟩ := mem_closure_iff.mp hv W₂ hW₂ hvW
        let hm1 : i1 a₁ ∈ W₁ := ha₁.symm ▸ hy₁
        let hm2 : i1 a₂ ∈ W₂ := ha₂.symm ▸ hy₂
        let hsum : i1 a₁ + i1 a₂ ∈ U := @hsub (i1 a₁, i1 a₂) ⟨hm1, hm2⟩
        ⟨i1 a₁ + i1 a₂, hsum, ⟨a₁ + a₂, i1.map_add a₁ a₂⟩⟩)
  denseIsometryEquiv (F := Completion M) ((toComplLI M).comp i1)
    (Completion.denseRange_coe.comp hd1 (Completion.uniformContinuous_coe M).continuous)

/-- Unitary associator equivalence on completed Hilbert tensor products. -/
noncomputable def assocComplLIE (E F K : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Completion (Completion (E ⊗[ℂ] F) ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (E ⊗[ℂ] Completion (F ⊗[ℂ] K)) :=
  (assocLeftLIE E F K).symm.trans
    ((mapComplLIE (TensorProduct.assocIsometry ℂ E F K)).trans (assocRightLIE E F K))

/-- Left unitor equivalence `Completion (unit ⊗ E) ≃ₗᵢ[ℂ] E`. -/
noncomputable def leftUnitorLIE (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Completion (EuclideanSpace ℂ (ULift.{u} (Fin 1)) ⊗[ℂ] E) ≃ₗᵢ[ℂ] E :=
  let e0 := (TensorProduct.congrIsometry unitSpaceEquiv (.refl ℂ E)).trans
    (TensorProduct.lidIsometry ℂ E)
  denseIsometryEquiv e0.toLinearIsometry e0.surjective.denseRange

/-- Right unitor equivalence `Completion (E ⊗ unit) ≃ₗᵢ[ℂ] E`. -/
noncomputable def rightUnitorLIE (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Completion (E ⊗[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 1))) ≃ₗᵢ[ℂ] E :=
  let e0 := (TensorProduct.congrIsometry (.refl ℂ E) unitSpaceEquiv).trans
    (TensorProduct.ridIsometry ℂ E)
  denseIsometryEquiv e0.toLinearIsometry e0.surjective.denseRange

/-- Unitary associator isomorphism in `UnitaryRep G`, bundled with its action on elementary
tensors. -/
noncomputable def repAssociatorPack {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep.{u} G) :
    { i : repTensor (repTensor X Y) Z ≅ repTensor X (repTensor Y Z) //
      ∀ (x : X.Space) (y : Y.Space) (z : Z.Space),
        i.hom.hom (ctmul (ctmul x y) z) = ctmul x (ctmul y z) } :=
  let cext {A B K : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {φ ψ : Completion (A ⊗[ℂ] B) →L[ℂ] K}
      (h : ∀ (a : A) (b : B), φ (ctmul a b) = ψ (ctmul a b)) : φ = ψ :=
    ContinuousLinearMap.ext fun u => Completion.induction_on u
      (isClosed_eq φ.continuous ψ.continuous) fun t =>
      TensorProduct.induction_on t ((map_zero φ).trans (map_zero ψ).symm) h
        fun p q hp hq =>
          ((congrArg φ (Completion.coe_add p q)).trans (φ.map_add p q)).trans
            ((congrArg₂ (· + ·) hp hq).trans
              ((congrArg ψ (Completion.coe_add p q)).trans (ψ.map_add p q)).symm)
  let A := assocComplLIE X.Space Y.Space Z.Space
  let happ (x : X.Space) (y : Y.Space) (z : Z.Space) :
      A (ctmul (ctmul x y) z) = ctmul x (ctmul y z) :=
    let hl : assocLeftLIE X.Space Y.Space Z.Space
        (((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z : (X.Space ⊗[ℂ] Y.Space) ⊗[ℂ] Z.Space) : Completion _) =
        ctmul (ctmul x y) z :=
      ContinuousLinearMap.extend_eq
        (((toComplLI (Completion (X.Space ⊗[ℂ] Y.Space) ⊗[ℂ] Z.Space)).comp
          ((toComplLI (X.Space ⊗[ℂ] Y.Space)).rTensor Z.Space)).toContinuousLinearMap)
        (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
        ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
    let hls : (assocLeftLIE X.Space Y.Space Z.Space).symm (ctmul (ctmul x y) z) = _ :=
      (congrArg (assocLeftLIE X.Space Y.Space Z.Space).symm hl.symm).trans
        ((assocLeftLIE X.Space Y.Space Z.Space).symm_apply_apply _)
    let hm : mapComplLIE (TensorProduct.assocIsometry ℂ X.Space Y.Space Z.Space)
        (((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z : (X.Space ⊗[ℂ] Y.Space) ⊗[ℂ] Z.Space) : Completion _) =
        ((x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) : X.Space ⊗[ℂ] (Y.Space ⊗[ℂ] Z.Space)) : Completion _) :=
      ContinuousLinearMap.extend_eq
        (((toComplLI (X.Space ⊗[ℂ] (Y.Space ⊗[ℂ] Z.Space))).comp
          (TensorProduct.assocIsometry ℂ X.Space Y.Space Z.Space).toLinearIsometry).toContinuousLinearMap)
        (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
        ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
    let hr : assocRightLIE X.Space Y.Space Z.Space
        ((x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) : X.Space ⊗[ℂ] (Y.Space ⊗[ℂ] Z.Space)) : Completion _) =
        ctmul x (ctmul y z) :=
      ContinuousLinearMap.extend_eq
        (((toComplLI (X.Space ⊗[ℂ] Completion (Y.Space ⊗[ℂ] Z.Space))).comp
          ((toComplLI (Y.Space ⊗[ℂ] Z.Space)).lTensor X.Space)).toContinuousLinearMap)
        (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
        (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
    (congrArg (fun u => assocRightLIE X.Space Y.Space Z.Space
        (mapComplLIE (TensorProduct.assocIsometry ℂ X.Space Y.Space Z.Space) u)) hls).trans
      ((congrArg (assocRightLIE X.Space Y.Space Z.Space) hm).trans hr)
  let heq (g : G) :
      ∀ w : Completion (Completion (X.Space ⊗[ℂ] Y.Space) ⊗[ℂ] Z.Space),
        A (repTensorAct (repTensor X Y) Z g w) = repTensorAct X (repTensor Y Z) g (A w) :=
    let φ := A.toLinearIsometry.toContinuousLinearMap.comp
      (repTensorAct (repTensor X Y) Z g).toLinearIsometry.toContinuousLinearMap
    let ψ := (repTensorAct X (repTensor Y Z) g).toLinearIsometry.toContinuousLinearMap.comp
      A.toLinearIsometry.toContinuousLinearMap
    DFunLike.congr_fun (cext (φ := φ) (ψ := ψ) fun u z =>
      let tz : Completion (X.Space ⊗[ℂ] Y.Space) →L[ℂ]
          Completion (Completion (X.Space ⊗[ℂ] Y.Space) ⊗[ℂ] Z.Space) :=
        (toComplCLM _).comp ((tmulCLM (Completion (X.Space ⊗[ℂ] Y.Space)) Z.Space).flip z)
      DFunLike.congr_fun (cext (φ := φ.comp tz) (ψ := ψ.comp tz) fun x y =>
        let h1 : repTensorAct (repTensor X Y) Z g (ctmul (ctmul x y) z) =
            ctmul (repTensorAct X Y g (ctmul x y)) (Z.ρ g z) :=
          ContinuousLinearMap.extend_eq _
            (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) _
        let h2 : repTensorAct X Y g (ctmul x y) = ctmul (X.ρ g x) (Y.ρ g y) :=
          ContinuousLinearMap.extend_eq _
            (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) _
        let h3 : repTensorAct Y Z g (ctmul y z) = ctmul (Y.ρ g y) (Z.ρ g z) :=
          ContinuousLinearMap.extend_eq _
            (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) _
        let h4 : repTensorAct X (repTensor Y Z) g (ctmul x (ctmul y z)) =
            ctmul (X.ρ g x) (repTensorAct Y Z g (ctmul y z)) :=
          ContinuousLinearMap.extend_eq _
            (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) _
        (congrArg A (h1.trans (congrArg (ctmul · (Z.ρ g z)) h2))).trans
          ((happ (X.ρ g x) (Y.ρ g y) (Z.ρ g z)).trans
            ((congrArg (ctmul (X.ρ g x)) h3.symm).trans
              (h4.symm.trans (congrArg (repTensorAct X (repTensor Y Z) g)
                (happ x y z).symm))))) u)
  ⟨isoOfLIE (V := repTensor (repTensor X Y) Z) (W := repTensor X (repTensor Y Z)) A heq, happ⟩

/-- Unitary associator isomorphism in `UnitaryRep G`. -/
noncomputable def repAssociator {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep.{u} G) : repTensor (repTensor X Y) Z ≅ repTensor X (repTensor Y Z) :=
  (repAssociatorPack X Y Z).1

/-- Unitary braiding isomorphism in `UnitaryRep G`. -/
noncomputable def repBraiding {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep.{u} G) : repTensor X Y ≅ repTensor Y X :=
  let B := mapComplLIE (TensorProduct.commIsometry ℂ X.Space Y.Space)
  let hB (x : X.Space) (y : Y.Space) : B (ctmul x y) = ctmul y x :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] y)
  let heq (g : G) (u : Completion (X.Space ⊗[ℂ] Y.Space)) :
      B (repTensorAct X Y g u) = repTensorAct Y X g (B u) :=
    Completion.induction_on u
      (isClosed_eq (B.continuous.comp (repTensorAct X Y g).continuous)
        ((repTensorAct Y X g).continuous.comp B.continuous))
      fun t => TensorProduct.induction_on t
        (((congrArg B (map_zero (repTensorAct X Y g))).trans (map_zero B)).trans
          ((congrArg (repTensorAct Y X g) (map_zero B)).trans (map_zero (repTensorAct Y X g))).symm)
        (fun x y =>
          let h1 : repTensorAct X Y g (ctmul x y) = ctmul (X.ρ g x) (Y.ρ g y) :=
            ContinuousLinearMap.extend_eq _
              (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] y)
          let h2 : repTensorAct Y X g (ctmul y x) = ctmul (Y.ρ g y) (X.ρ g x) :=
            ContinuousLinearMap.extend_eq _
              (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (y ⊗ₜ[ℂ] x)
          (congrArg B h1).trans ((hB (X.ρ g x) (Y.ρ g y)).trans
            (h2.symm.trans (congrArg (repTensorAct Y X g) (hB x y).symm))))
        (fun p q hp hq =>
          ((congrArg (fun r => B (repTensorAct X Y g r)) (Completion.coe_add p q)).trans
            ((congrArg B (map_add _ _ _)).trans (map_add B _ _))).trans
            ((congrArg₂ (· + ·) hp hq).trans
              ((congrArg (fun r => repTensorAct Y X g (B r)) (Completion.coe_add p q)).trans
                ((congrArg (repTensorAct Y X g) (map_add B _ _)).trans (map_add _ _ _))).symm))
  isoOfLIE (V := repTensor X Y) (W := repTensor Y X) B heq

noncomputable instance unitaryRepMonoidalStruct (G : Type u) [Group G] [TopologicalSpace G] :
    MonoidalCategoryStruct.{u} (UnitaryRep.{u} G) where
  tensorObj := repTensor
  whiskerLeft X _ _ f := repTensorHom (𝟙 X) f
  whiskerRight f Y := repTensorHom f (𝟙 Y)
  tensorHom := repTensorHom
  tensorUnit := repUnit G
  associator := repAssociator
  leftUnitor X :=
    let U := EuclideanSpace ℂ (ULift.{u} (Fin 1))
    let L := leftUnitorLIE X.Space
    let hL (c : U) (x : X.Space) : L (ctmul c x) = unitSpaceEquiv c • x :=
      ContinuousLinearMap.extend_eq _
        (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (c ⊗ₜ[ℂ] x)
    let heq (g : G) (u : Completion (U ⊗[ℂ] X.Space)) :
        L (repTensorAct (repUnit G) X g u) = X.ρ g (L u) :=
      Completion.induction_on u
        (isClosed_eq (L.continuous.comp (repTensorAct (repUnit G) X g).continuous)
          ((X.ρ g).continuous.comp L.continuous))
        fun t => TensorProduct.induction_on t
          (((congrArg L (map_zero (repTensorAct (repUnit G) X g))).trans (map_zero L)).trans
            ((congrArg (X.ρ g) (map_zero L)).trans (map_zero (X.ρ g))).symm)
          (fun c x =>
            let h1 : repTensorAct (repUnit G) X g (ctmul c x) = ctmul c (X.ρ g x) :=
              ContinuousLinearMap.extend_eq _
                (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (c ⊗ₜ[ℂ] x)
            (congrArg L h1).trans ((hL c (X.ρ g x)).trans
              ((map_smul (X.ρ g) (unitSpaceEquiv c) x).symm.trans
                (congrArg (X.ρ g) (hL c x).symm))))
          (fun p q hp hq =>
            ((congrArg (fun r => L (repTensorAct (repUnit G) X g r)) (Completion.coe_add p q)).trans
              ((congrArg L (map_add _ _ _)).trans (map_add L _ _))).trans
              ((congrArg₂ (· + ·) hp hq).trans
                ((congrArg (fun r => X.ρ g (L r)) (Completion.coe_add p q)).trans
                  ((congrArg (X.ρ g) (map_add L _ _)).trans (map_add (X.ρ g) _ _))).symm))
    isoOfLIE (V := repTensor (repUnit G) X) (W := X) L heq
  rightUnitor X :=
    let U := EuclideanSpace ℂ (ULift.{u} (Fin 1))
    let R := rightUnitorLIE X.Space
    let hR (x : X.Space) (c : U) : R (ctmul x c) = unitSpaceEquiv c • x :=
      ContinuousLinearMap.extend_eq _
        (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] c)
    let heq (g : G) (u : Completion (X.Space ⊗[ℂ] U)) :
        R (repTensorAct X (repUnit G) g u) = X.ρ g (R u) :=
      Completion.induction_on u
        (isClosed_eq (R.continuous.comp (repTensorAct X (repUnit G) g).continuous)
          ((X.ρ g).continuous.comp R.continuous))
        fun t => TensorProduct.induction_on t
          (((congrArg R (map_zero (repTensorAct X (repUnit G) g))).trans (map_zero R)).trans
            ((congrArg (X.ρ g) (map_zero R)).trans (map_zero (X.ρ g))).symm)
          (fun x c =>
            let h1 : repTensorAct X (repUnit G) g (ctmul x c) = ctmul (X.ρ g x) c :=
              ContinuousLinearMap.extend_eq _
                (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] c)
            (congrArg R h1).trans ((hR (X.ρ g x) c).trans
              ((map_smul (X.ρ g) (unitSpaceEquiv c) x).symm.trans
                (congrArg (X.ρ g) (hR x c).symm))))
          (fun p q hp hq =>
            ((congrArg (fun r => R (repTensorAct X (repUnit G) g r)) (Completion.coe_add p q)).trans
              ((congrArg R (map_add _ _ _)).trans (map_add R _ _))).trans
              ((congrArg₂ (· + ·) hp hq).trans
                ((congrArg (fun r => X.ρ g (R r)) (Completion.coe_add p q)).trans
                  ((congrArg (X.ρ g) (map_add R _ _)).trans (map_add (X.ρ g) _ _))).symm))
    isoOfLIE (V := repTensor X (repUnit G)) (W := X) R heq

/-- Equality principle for intertwiners from equality of underlying continuous linear maps. -/
def intertwinerExt {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} (f g : V ⟶ W) (h : f.hom = g.hom) : PLift (f = g) :=
  PLift.up (match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)

/-- Elementary tensor in `(repTensor A B).Space` without extra metric typeclass arguments. -/
noncomputable def repTmul {G : Type u} [Group G] [TopologicalSpace G]
    (A B : UnitaryRep.{u} G) (a : A.Space) (b : B.Space) : (repTensor A B).Space :=
  ctmul a b

/-- Pointwise evaluation of an intertwiner without extra metric typeclass arguments. -/
def repApp {G : Type u} [Group G] [TopologicalSpace G]
    {A B : UnitaryRep.{u} G} (f : A ⟶ B) (a : A.Space) : B.Space :=
  f.hom a

/-- Equality principle for intertwiners out of `repTensor A B` from elementary tensors. -/
noncomputable def repTensorHomExt {G : Type u} [Group G] [TopologicalSpace G]
    {A B K : UnitaryRep.{u} G} (f g : repTensor A B ⟶ K)
    (h : ∀ (a : A.Space) (b : B.Space), repApp f (repTmul A B a b) = repApp g (repTmul A B a b)) :
    PLift (f = g) :=
  intertwinerExt f g <| ContinuousLinearMap.ext fun u =>
    Completion.induction_on u (isClosed_eq f.hom.continuous g.hom.continuous) fun t =>
      TensorProduct.induction_on t ((map_zero f.hom).trans (map_zero g.hom).symm) h
        fun p q hp hq =>
          ((congrArg f.hom (Completion.coe_add p q)).trans (f.hom.map_add p q)).trans
            ((congrArg₂ (· + ·) hp hq).trans
              ((congrArg g.hom (Completion.coe_add p q)).trans (g.hom.map_add p q)).symm)

/-- Right slice of a continuous linear map out of `(repTensor A B).Space`. -/
noncomputable def repSliceRight {G : Type u} [Group G] [TopologicalSpace G]
    {A B K : UnitaryRep.{u} G} (φ : (repTensor A B).Space →L[ℂ] K.Space) (b : B.Space) :
    A.Space →L[ℂ] K.Space :=
  φ.comp (ctmulRightCLM A B b)

/-- Left slice of a continuous linear map out of `(repTensor A B).Space`. -/
noncomputable def repSliceLeft {G : Type u} [Group G] [TopologicalSpace G]
    {A B K : UnitaryRep.{u} G} (φ : (repTensor A B).Space →L[ℂ] K.Space) (a : A.Space) :
    B.Space →L[ℂ] K.Space :=
  φ.comp (ctmulLeftCLM A B a)

/-- Equality principle for continuous linear maps out of `(repTensor A B).Space` evaluated at a
point. -/
noncomputable def repTensorCLMApp {G : Type u} [Group G] [TopologicalSpace G]
    {A B K : UnitaryRep.{u} G} (φ ψ : (repTensor A B).Space →L[ℂ] K.Space)
    (h : ∀ (a : A.Space) (b : B.Space), φ (repTmul A B a b) = ψ (repTmul A B a b))
    (u : (repTensor A B).Space) : PLift (φ u = ψ u) :=
  PLift.up <| Completion.induction_on u (isClosed_eq φ.continuous ψ.continuous) fun t =>
    TensorProduct.induction_on t ((map_zero φ).trans (map_zero ψ).symm) h
      fun p q hp hq =>
        ((congrArg φ (Completion.coe_add p q)).trans (φ.map_add p q)).trans
          ((congrArg₂ (· + ·) hp hq).trans
            ((congrArg ψ (Completion.coe_add p q)).trans (ψ.map_add p q)).symm)

/-- Two-step equality principle for intertwiners out of `repTensor (repTensor A B) K`. -/
noncomputable def repTensorHomExt3 {G : Type u} [Group G] [TopologicalSpace G]
    {A B K L : UnitaryRep.{u} G} (f g : repTensor (repTensor A B) K ⟶ L)
    (h : ∀ (a : A.Space) (b : B.Space) (k : K.Space),
      repApp f (repTmul (repTensor A B) K (repTmul A B a b) k) =
        repApp g (repTmul (repTensor A B) K (repTmul A B a b) k)) :
    PLift (f = g) :=
  let sApp {P Q : UnitaryRep.{u} G} (e : repTensor P Q ⟶ L) (p : P.Space) (q : Q.Space) :
      repSliceRight (A := P) (B := Q) (K := L) e.hom q p = repApp e (repTmul P Q p q) := rfl
  repTensorHomExt (A := repTensor A B) (B := K) (K := L) f g fun u k =>
    (repTensorCLMApp (A := A) (B := B) (K := L)
      (repSliceRight (A := repTensor A B) (B := K) (K := L) f.hom k)
      (repSliceRight (A := repTensor A B) (B := K) (K := L) g.hom k)
      (fun a b => (sApp f (repTmul A B a b) k).trans
        ((h a b k).trans (sApp g (repTmul A B a b) k).symm)) u).down

/-- Right-associated two-step equality principle for intertwiners out of
`repTensor A (repTensor B K)`. -/
noncomputable def repTensorHomExt3R {G : Type u} [Group G] [TopologicalSpace G]
    {A B K L : UnitaryRep.{u} G} (f g : repTensor A (repTensor B K) ⟶ L)
    (h : ∀ (a : A.Space) (b : B.Space) (k : K.Space),
      repApp f (repTmul A (repTensor B K) a (repTmul B K b k)) =
        repApp g (repTmul A (repTensor B K) a (repTmul B K b k))) :
    PLift (f = g) :=
  let sApp {P Q : UnitaryRep.{u} G} (e : repTensor P Q ⟶ L) (p : P.Space) (q : Q.Space) :
      repSliceLeft (A := P) (B := Q) (K := L) e.hom p q = repApp e (repTmul P Q p q) := rfl
  repTensorHomExt (A := A) (B := repTensor B K) (K := L) f g fun a u =>
    (repTensorCLMApp (A := B) (B := K) (K := L)
      (repSliceLeft (A := A) (B := repTensor B K) (K := L) f.hom a)
      (repSliceLeft (A := A) (B := repTensor B K) (K := L) g.hom a)
      (fun b k => (sApp f a (repTmul B K b k)).trans
        ((h a b k).trans (sApp g a (repTmul B K b k)).symm)) u).down

/-- Action of `repTensorHom` on `repTmul`. -/
noncomputable def repTensorHomApp {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂)
    (v₁ : V₁.Space) (v₂ : V₂.Space) :
    PLift (repApp (repTensorHom f₁ f₂) (repTmul V₁ V₂ v₁ v₂) =
      repTmul W₁ W₂ (repApp f₁ v₁) (repApp f₂ v₂)) :=
  PLift.up ((repTensorHomPack f₁ f₂).2 v₁ v₂)

/-- Action of `repAssociator` on `repTmul`. -/
noncomputable def repAssociatorApp {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) (z : Z.Space) :
    PLift (repApp (repAssociator X Y Z).hom (repTmul (repTensor X Y) Z (repTmul X Y x y) z) =
      repTmul X (repTensor Y Z) x (repTmul Y Z y z)) :=
  PLift.up ((repAssociatorPack X Y Z).2 x y z)

/-- Composition of intertwiners distributes on `repApp`. -/
def repCompApp {G : Type u} [Group G] [TopologicalSpace G]
    {A B K : UnitaryRep.{u} G} (f : A ⟶ B) (g : B ⟶ K) (a : A.Space) :
    PLift (repApp (f ≫ g) a = repApp g (repApp f a)) :=
  PLift.up rfl

/-- Identity intertwiner evaluates identically under `repApp`. -/
def repIdApp {G : Type u} [Group G] [TopologicalSpace G]
    (A : UnitaryRep.{u} G) (a : A.Space) : PLift (repApp (𝟙 A) a = a) :=
  PLift.up rfl

/-- Three-step equality principle for intertwiners out of
`repTensor (repTensor (repTensor W X) Y) Z`. -/
noncomputable def repTensorHomExt4 {G : Type u} [Group G] [TopologicalSpace G]
    {W X Y Z L : UnitaryRep.{u} G}
    (f g : repTensor (repTensor (repTensor W X) Y) Z ⟶ L)
    (h : ∀ (w : W.Space) (x : X.Space) (y : Y.Space) (z : Z.Space),
      repApp f (repTmul (repTensor (repTensor W X) Y) Z
        (repTmul (repTensor W X) Y (repTmul W X w x) y) z) =
      repApp g (repTmul (repTensor (repTensor W X) Y) Z
        (repTmul (repTensor W X) Y (repTmul W X w x) y) z)) :
    PLift (f = g) :=
  let WX := repTensor W X
  let WXY := repTensor WX Y
  let h1 {P Q : UnitaryRep.{u} G} (φ : (repTensor P Q).Space →L[ℂ] L.Space)
      (p : P.Space) (q : Q.Space) :
      repSliceRight (A := P) (B := Q) (K := L) φ q p = φ (repTmul P Q p q) := rfl
  let sApp (e : repTensor WXY Z ⟶ L) (v : WX.Space) (y : Y.Space) (z : Z.Space) :
      repSliceRight (A := WX) (B := Y) (K := L)
        (repSliceRight (A := WXY) (B := Z) (K := L) e.hom z) y v =
      repApp e (repTmul WXY Z (repTmul WX Y v y) z) :=
    (h1 (repSliceRight (A := WXY) (B := Z) (K := L) e.hom z) v y).trans
      (h1 e.hom (repTmul WX Y v y) z)
  repTensorHomExt3 (A := WX) (B := Y) (K := Z) (L := L) f g fun u y z =>
    let fyz := repSliceRight (A := WX) (B := Y) (K := L)
      (repSliceRight (A := WXY) (B := Z) (K := L) f.hom z) y
    let gyz := repSliceRight (A := WX) (B := Y) (K := L)
      (repSliceRight (A := WXY) (B := Z) (K := L) g.hom z) y
    (sApp f u y z).symm.trans ((repTensorCLMApp (A := W) (B := X) (K := L) fyz gyz
      (fun w x => (sApp f (repTmul W X w x) y z).trans
        ((h w x y z).trans (sApp g (repTmul W X w x) y z).symm)) u).down.trans
      (sApp g u y z))

/-- Left-hand evaluation in the pentagon identity for `repAssociator`. -/
noncomputable def repPentagonL {G : Type u} [Group G] [TopologicalSpace G]
    (W X Y Z : UnitaryRep.{u} G) (w : W.Space) (x : X.Space) (y : Y.Space) (z : Z.Space) :
    PLift (repApp (repTensorHom (repAssociator W X Y).hom (𝟙 Z) ≫
        (repAssociator W (repTensor X Y) Z).hom ≫
        repTensorHom (𝟙 W) (repAssociator X Y Z).hom)
      (repTmul (repTensor (repTensor W X) Y) Z (repTmul (repTensor W X) Y (repTmul W X w x) y) z) =
      repTmul W (repTensor X (repTensor Y Z)) w (repTmul X (repTensor Y Z) x (repTmul Y Z y z))) :=
  let WX := repTensor W X
  let XY := repTensor X Y
  let YZ := repTensor Y Z
  let f1 := repTensorHom (repAssociator W X Y).hom (𝟙 Z)
  let f2 := (repAssociator W XY Z).hom
  let f3 := repTensorHom (𝟙 W) (repAssociator X Y Z).hom
  let xy := repTmul X Y x y
  let wxy := repTmul WX Y (repTmul W X w x) y
  let xyz := repTmul XY Z xy z
  let t0 := repTmul (repTensor WX Y) Z wxy z
  let hL1 := (repTensorHomApp (repAssociator W X Y).hom (𝟙 Z) wxy z).down.trans
    (congrArg₂ (repTmul (repTensor W XY) Z)
      (repAssociatorApp W X Y w x y).down (repIdApp Z z).down)
  let hL2 := (repAssociatorApp W XY Z w xy z).down
  let hL3 := (repTensorHomApp (𝟙 W) (repAssociator X Y Z).hom w xyz).down.trans
    (congrArg₂ (repTmul W (repTensor X YZ)) (repIdApp W w).down (repAssociatorApp X Y Z x y z).down)
  PLift.up <| (repCompApp f1 (f2 ≫ f3) t0).down.trans
    ((repCompApp f2 f3 (repApp f1 t0)).down.trans
      ((congrArg (repApp f3) ((congrArg (repApp f2) hL1).trans hL2)).trans hL3))

/-- Right-hand evaluation in the pentagon identity for `repAssociator`. -/
noncomputable def repPentagonR {G : Type u} [Group G] [TopologicalSpace G]
    (W X Y Z : UnitaryRep.{u} G) (w : W.Space) (x : X.Space) (y : Y.Space) (z : Z.Space) :
    PLift (repApp ((repAssociator (repTensor W X) Y Z).hom ≫
        (repAssociator W X (repTensor Y Z)).hom)
      (repTmul (repTensor (repTensor W X) Y) Z (repTmul (repTensor W X) Y (repTmul W X w x) y) z) =
      repTmul W (repTensor X (repTensor Y Z)) w (repTmul X (repTensor Y Z) x (repTmul Y Z y z))) :=
  let WX := repTensor W X
  let YZ := repTensor Y Z
  let g1 := (repAssociator WX Y Z).hom
  let g2 := (repAssociator W X YZ).hom
  let wx := repTmul W X w x
  let t0 := repTmul (repTensor WX Y) Z (repTmul WX Y wx y) z
  PLift.up <| (repCompApp g1 g2 t0).down.trans
    ((congrArg (repApp g2) (repAssociatorApp WX Y Z wx y z).down).trans
      (repAssociatorApp W X YZ w x (repTmul Y Z y z)).down)

/-- Pentagon coherence witness for `repAssociator`. -/
noncomputable def repPentagon {G : Type u} [Group G] [TopologicalSpace G]
    (W X Y Z : UnitaryRep.{u} G) :
    PLift (repTensorHom (repAssociator W X Y).hom (𝟙 Z) ≫
        (repAssociator W (repTensor X Y) Z).hom ≫
        repTensorHom (𝟙 W) (repAssociator X Y Z).hom =
      (repAssociator (repTensor W X) Y Z).hom ≫
        (repAssociator W X (repTensor Y Z)).hom) :=
  repTensorHomExt4
    (repTensorHom (repAssociator W X Y).hom (𝟙 Z) ≫
      (repAssociator W (repTensor X Y) Z).hom ≫
      repTensorHom (𝟙 W) (repAssociator X Y Z).hom)
    ((repAssociator (repTensor W X) Y Z).hom ≫ (repAssociator W X (repTensor Y Z)).hom)
    fun w x y z => (repPentagonL W X Y Z w x y z).down.trans
      (repPentagonR W X Y Z w x y z).down.symm

/-- Triangle coherence witness for `repAssociator` and unitors. -/
noncomputable def repTriangle {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep.{u} G) :
    PLift ((repAssociator X (repUnit G) Y).hom ≫ repTensorHom (𝟙 X) (λ_ Y).hom =
      repTensorHom (ρ_ X).hom (𝟙 Y)) :=
  let U := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let lApp (c : U) (y : Y.Space) :
      repApp (λ_ Y).hom (repTmul (repUnit G) Y c y) = unitSpaceEquiv c • y :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (c ⊗ₜ[ℂ] y)
  let rApp (x : X.Space) (c : U) :
      repApp (ρ_ X).hom (repTmul X (repUnit G) x c) = unitSpaceEquiv c • x :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] c)
  let f1 := (repAssociator X (repUnit G) Y).hom
  let f2 := repTensorHom (𝟙 X) (λ_ Y).hom
  let g := repTensorHom (ρ_ X).hom (𝟙 Y)
  repTensorHomExt3 (f1 ≫ f2) g fun x c y =>
    let t0 := repTmul (repTensor X (repUnit G)) Y (repTmul X (repUnit G) x c) y
    let hL0 := (repCompApp f1 f2 t0).down
    let hL1 := (repAssociatorApp X (repUnit G) Y x c y).down
    let hL2 := (repTensorHomApp (𝟙 X) (λ_ Y).hom x (repTmul (repUnit G) Y c y)).down.trans
      (congrArg₂ (repTmul X Y) (repIdApp X x).down (lApp c y))
    let hmid : repTmul X Y x (unitSpaceEquiv c • y) = repTmul X Y (unitSpaceEquiv c • x) y :=
      congrArg (toComplCLM (X.Space ⊗[ℂ] Y.Space))
        ((TensorProduct.tmul_smul (unitSpaceEquiv c) x y).trans
          (TensorProduct.smul_tmul' (unitSpaceEquiv c) x y).symm)
    let hR := (repTensorHomApp (ρ_ X).hom (𝟙 Y) (repTmul X (repUnit G) x c) y).down.trans
      (congrArg₂ (repTmul X Y) (rApp x c) (repIdApp Y y).down)
    (hL0.trans ((congrArg (repApp f2) hL1).trans hL2)).trans (hmid.trans hR.symm)

/-- Naturality of `repAssociator`. -/
noncomputable def repAssociatorNat {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : UnitaryRep.{u} G}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    PLift (repTensorHom (repTensorHom f₁ f₂) f₃ ≫ (repAssociator Y₁ Y₂ Y₃).hom =
      (repAssociator X₁ X₂ X₃).hom ≫ repTensorHom f₁ (repTensorHom f₂ f₃)) :=
  let mApp {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (h₁ : V₁ ⟶ W₁) (h₂ : V₂ ⟶ W₂)
      (v₁ : V₁.Space) (v₂ : V₂.Space) := (repTensorHomApp h₁ h₂ v₁ v₂).down
  let l1 := repTensorHom (repTensorHom f₁ f₂) f₃
  let l2 := (repAssociator Y₁ Y₂ Y₃).hom
  let r1 := (repAssociator X₁ X₂ X₃).hom
  let r2 := repTensorHom f₁ (repTensorHom f₂ f₃)
  repTensorHomExt3 (l1 ≫ l2) (r1 ≫ r2) fun x y z =>
    let t0 := repTmul (repTensor X₁ X₂) X₃ (repTmul X₁ X₂ x y) z
    ((repCompApp l1 l2 t0).down.trans
      ((congrArg (repApp l2) ((mApp (repTensorHom f₁ f₂) f₃ (repTmul X₁ X₂ x y) z).trans
        (congrArg (repTmul (repTensor Y₁ Y₂) Y₃ · (repApp f₃ z)) (mApp f₁ f₂ x y)))).trans
        (repAssociatorApp Y₁ Y₂ Y₃ (repApp f₁ x) (repApp f₂ y) (repApp f₃ z)).down)).trans
      ((repCompApp r1 r2 t0).down.trans
        ((congrArg (repApp r2) (repAssociatorApp X₁ X₂ X₃ x y z).down).trans
          ((mApp f₁ (repTensorHom f₂ f₃) x (repTmul X₂ X₃ y z)).trans
            (congrArg (repTmul Y₁ (repTensor Y₂ Y₃) (repApp f₁ x)) (mApp f₂ f₃ y z))))).symm

/-- Pentagon coherence in `MonoidalCategoryStruct` notation. -/
noncomputable def repPentagonMon {G : Type u} [Group G] [TopologicalSpace G]
    (W X Y Z : UnitaryRep.{u} G) :
    PLift ((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) :=
  repPentagon W X Y Z

/-- Triangle coherence in `MonoidalCategoryStruct` notation. -/
noncomputable def repTriangleMon {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep.{u} G) :
    PLift ((α_ X (𝟙_ (UnitaryRep.{u} G)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y) :=
  repTriangle X Y

/-- Associator naturality in `MonoidalCategoryStruct` notation. -/
noncomputable def repAssociatorNatMon {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : UnitaryRep.{u} G}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    PLift (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))) :=
  repAssociatorNat f₁ f₂ f₃

/-- Naturality of `λ_` and `ρ_` on `UnitaryRep G`. -/
noncomputable def repUnitorNat {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep.{u} G} (f : X ⟶ Y) :
    PLift ((𝟙_ (UnitaryRep.{u} G) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f) ∧
      (f ▷ 𝟙_ (UnitaryRep.{u} G) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f)) :=
  let U := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let lApp (V : UnitaryRep.{u} G) (c : U) (v : V.Space) :
      repApp (λ_ V).hom (repTmul (repUnit G) V c v) = unitSpaceEquiv c • v :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (c ⊗ₜ[ℂ] v)
  let rApp (V : UnitaryRep.{u} G) (v : V.Space) (c : U) :
      repApp (ρ_ V).hom (repTmul V (repUnit G) v c) = unitSpaceEquiv c • v :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (v ⊗ₜ[ℂ] c)
  PLift.up
    ⟨(repTensorHomExt _ _ fun c x =>
        (congrArg (repApp (λ_ Y).hom) (repTensorHomApp (𝟙 (repUnit G)) f c x).down).trans
          ((lApp Y c (repApp f x)).trans
            ((map_smul f.hom (unitSpaceEquiv c) x).symm.trans
              (congrArg (repApp f) (lApp X c x).symm)))).down,
      (repTensorHomExt _ _ fun x c =>
        (congrArg (repApp (ρ_ Y).hom) (repTensorHomApp f (𝟙 (repUnit G)) x c).down).trans
          ((rApp Y (repApp f x) c).trans
            ((map_smul f.hom (unitSpaceEquiv c) x).symm.trans
              (congrArg (repApp f) (rApp X x c).symm)))).down⟩

/-- Tensor-hom functoriality laws on `UnitaryRep G`. -/
noncomputable def repTensorHomComp {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : UnitaryRep.{u} G}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    PLift ((f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂)) :=
  repTensorHomExt _ _ fun v w =>
    ((repTensorHomApp (f₁ ≫ g₁) (f₂ ≫ g₂) v w).down.trans
      ((repTensorHomApp g₁ g₂ (repApp f₁ v) (repApp f₂ w)).down.symm.trans
        (congrArg (repApp (repTensorHom g₁ g₂)) (repTensorHomApp f₁ f₂ v w).down.symm))).symm

noncomputable instance unitaryRepMonoidal (G : Type u) [Group G] [TopologicalSpace G] :
    MonoidalCategory.{u} (UnitaryRep.{u} G) :=
  let cext {A B K : UnitaryRep.{u} G} {f g : repTensor A B ⟶ K}
      (h : ∀ (a : A.Space) (b : B.Space),
        repApp f (repTmul A B a b) = repApp g (repTmul A B a b)) : f = g :=
    (repTensorHomExt f g h).down
  let mApp {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂)
      (v₁ : V₁.Space) (v₂ : V₂.Space) := (repTensorHomApp f₁ f₂ v₁ v₂).down
  { toMonoidalCategoryStruct := unitaryRepMonoidalStruct G
    tensorHom_def := fun f g => cext fun v w =>
      (mApp f g v w).trans ((mApp (𝟙 _) g (repApp f v) w).symm.trans
        (congrArg (repApp (repTensorHom (𝟙 _) g)) (mApp f (𝟙 _) v w).symm))
    id_tensorHom_id := fun X Y => cext fun v w => mApp (𝟙 X) (𝟙 Y) v w
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (repTensorHomComp f₁ f₂ g₁ g₂).down
    whiskerLeft_id := fun X Y => cext fun v w => mApp (𝟙 X) (𝟙 Y) v w
    id_whiskerRight := fun X Y => cext fun v w => mApp (𝟙 X) (𝟙 Y) v w
    associator_naturality := fun f₁ f₂ f₃ => (repAssociatorNatMon f₁ f₂ f₃).down
    leftUnitor_naturality := fun f => (repUnitorNat f).down.1
    rightUnitor_naturality := fun f => (repUnitorNat f).down.2
    pentagon := fun W X Y Z => (repPentagonMon W X Y Z).down
    triangle := fun X Y => (repTriangleMon X Y).down }

noncomputable instance unitaryRepBraided (G : Type u) [Group G] [TopologicalSpace G] :
    BraidedCategory.{u} (UnitaryRep.{u} G) :=
  let bApp (X Y : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) :
      repApp (repBraiding X Y).hom (repTmul X Y x y) = repTmul Y X y x :=
    ContinuousLinearMap.extend_eq _
      (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] y)
  let mApp {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂)
      (v₁ : V₁.Space) (v₂ : V₂.Space) := (repTensorHomApp f₁ f₂ v₁ v₂).down
  let aApp (X Y Z : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) (z : Z.Space) :=
    (repAssociatorApp X Y Z x y z).down
  let aInv (X Y Z : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) (z : Z.Space) :
      repApp (repAssociator X Y Z).inv (repTmul X (repTensor Y Z) x (repTmul Y Z y z)) =
        repTmul (repTensor X Y) Z (repTmul X Y x y) z :=
    let i := repAssociator X Y Z
    let t := repTmul (repTensor X Y) Z (repTmul X Y x y) z
    (congrArg (repApp i.inv) (aApp X Y Z x y z).symm).trans
      ((repCompApp i.hom i.inv t).down.symm.trans
        ((congrArg (repApp · t) i.hom_inv_id).trans (repIdApp (repTensor (repTensor X Y) Z) t).down))
  { braiding := repBraiding
    braiding_naturality_left := fun {X Y} f Z => (repTensorHomExt _ _ fun x z =>
      (congrArg (repApp (repBraiding Y Z).hom) (mApp f (𝟙 Z) x z)).trans
        ((bApp Y Z (repApp f x) z).trans
          ((mApp (𝟙 Z) f z x).symm.trans
            (congrArg (repApp (repTensorHom (𝟙 Z) f)) (bApp X Z x z).symm)))).down
    braiding_naturality_right := fun X {Y Z} f => (repTensorHomExt _ _ fun x y =>
      (congrArg (repApp (repBraiding X Z).hom) (mApp (𝟙 X) f x y)).trans
        ((bApp X Z x (repApp f y)).trans
          ((mApp f (𝟙 X) y x).symm.trans
            (congrArg (repApp (repTensorHom f (𝟙 X))) (bApp X Y x y).symm)))).down
    hexagon_forward := fun X Y Z =>
      let l1 := (repAssociator X Y Z).hom
      let l2 := (repBraiding X (repTensor Y Z)).hom
      let l3 := (repAssociator Y Z X).hom
      let r1 := repTensorHom (repBraiding X Y).hom (𝟙 Z)
      let r2 := (repAssociator Y X Z).hom
      let r3 := repTensorHom (𝟙 Y) (repBraiding X Z).hom
      (repTensorHomExt3 (l1 ≫ l2 ≫ l3) (r1 ≫ r2 ≫ r3) fun x y z =>
        let t0 := repTmul (repTensor X Y) Z (repTmul X Y x y) z
        let hL0 := (repCompApp l1 (l2 ≫ l3) t0).down.trans (repCompApp l2 l3 (repApp l1 t0)).down
        let hL := hL0.trans ((congrArg (repApp l3)
          ((congrArg (repApp l2) (aApp X Y Z x y z)).trans
            (bApp X (repTensor Y Z) x (repTmul Y Z y z)))).trans (aApp Y Z X y z x))
        let hR0 := (repCompApp r1 (r2 ≫ r3) t0).down.trans (repCompApp r2 r3 (repApp r1 t0)).down
        let hR1 := (mApp (repBraiding X Y).hom (𝟙 Z) (repTmul X Y x y) z).trans
          (congrArg₂ (repTmul (repTensor Y X) Z) (bApp X Y x y) (repIdApp Z z).down)
        let hR3 := (mApp (𝟙 Y) (repBraiding X Z).hom y (repTmul X Z x z)).trans
          (congrArg₂ (repTmul Y (repTensor Z X)) (repIdApp Y y).down (bApp X Z x z))
        let hR := hR0.trans
          ((congrArg (repApp r3) ((congrArg (repApp r2) hR1).trans (aApp Y X Z y x z))).trans hR3)
        hL.trans hR.symm).down
    hexagon_reverse := fun X Y Z =>
      let l1 := (repAssociator X Y Z).inv
      let l2 := (repBraiding (repTensor X Y) Z).hom
      let l3 := (repAssociator Z X Y).inv
      let r1 := repTensorHom (𝟙 X) (repBraiding Y Z).hom
      let r2 := (repAssociator X Z Y).inv
      let r3 := repTensorHom (repBraiding X Z).hom (𝟙 Y)
      (repTensorHomExt3R (l1 ≫ l2 ≫ l3) (r1 ≫ r2 ≫ r3) fun x y z =>
        let t0 := repTmul X (repTensor Y Z) x (repTmul Y Z y z)
        let hL0 := (repCompApp l1 (l2 ≫ l3) t0).down.trans (repCompApp l2 l3 (repApp l1 t0)).down
        let hL := hL0.trans ((congrArg (repApp l3)
          ((congrArg (repApp l2) (aInv X Y Z x y z)).trans
            (bApp (repTensor X Y) Z (repTmul X Y x y) z))).trans (aInv Z X Y z x y))
        let hR0 := (repCompApp r1 (r2 ≫ r3) t0).down.trans (repCompApp r2 r3 (repApp r1 t0)).down
        let hR1 := (mApp (𝟙 X) (repBraiding Y Z).hom x (repTmul Y Z y z)).trans
          (congrArg₂ (repTmul X (repTensor Z Y)) (repIdApp X x).down (bApp Y Z y z))
        let hR3 := (mApp (repBraiding X Z).hom (𝟙 Y) (repTmul X Z x z) y).trans
          (congrArg₂ (repTmul (repTensor Z X) Y) (bApp X Z x z) (repIdApp Y y).down)
        let hR := hR0.trans
          ((congrArg (repApp r3) ((congrArg (repApp r2) hR1).trans (aInv X Z Y x z y))).trans hR3)
        hL.trans hR.symm).down }

noncomputable instance unitaryRepSymmetric (G : Type u) [Group G] [TopologicalSpace G] :
    SymmetricCategory.{u} (UnitaryRep.{u} G) where
  toBraidedCategory := unitaryRepBraided G
  symmetry X Y := (repTensorHomExt ((repBraiding X Y).hom ≫ (repBraiding Y X).hom)
    (𝟙 (repTensor X Y)) fun x y =>
      let h1 : repApp (repBraiding X Y).hom (repTmul X Y x y) = repTmul Y X y x :=
        ContinuousLinearMap.extend_eq _
          (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
          (x ⊗ₜ[ℂ] y)
      let h2 : repApp (repBraiding Y X).hom (repTmul Y X y x) = repTmul X Y x y :=
        ContinuousLinearMap.extend_eq _
          (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
          (y ⊗ₜ[ℂ] x)
      (congrArg (repApp (repBraiding Y X).hom) h1).trans h2).down

/-- The operator adjoint on morphisms in `UnitaryRep G`. -/
noncomputable def repDagger {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} (f : V ⟶ W) : W ⟶ V where
  hom := ContinuousLinearMap.adjoint f.hom
  equivariant g w := ext_inner_left ℂ fun v =>
    let hv : f.hom ((V.ρ g).symm v) = (W.ρ g).symm (f.hom v) :=
      (W.ρ g).injective ((f.equivariant g ((V.ρ g).symm v)).symm.trans
        ((congrArg f.hom ((V.ρ g).apply_symm_apply v)).trans
          ((W.ρ g).apply_symm_apply (f.hom v)).symm))
    (ContinuousLinearMap.adjoint_inner_right f.hom v (W.ρ g w)).trans
      ((((W.ρ g).symm.inner_map_map (f.hom v) (W.ρ g w)).symm.trans
        (congrArg₂ (inner ℂ) hv.symm ((W.ρ g).symm_apply_apply w))).trans
        ((ContinuousLinearMap.adjoint_inner_right f.hom ((V.ρ g).symm v) w).symm.trans
          (((V.ρ g).inner_map_map ((V.ρ g).symm v) (ContinuousLinearMap.adjoint f.hom w)).symm.trans
            (congrArg (fun u => inner ℂ u (V.ρ g (ContinuousLinearMap.adjoint f.hom w)))
              ((V.ρ g).apply_symm_apply v)))))

/-- Compatibility of `repDagger` with `repTensorHom`. -/
noncomputable def repDaggerTensor {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ Y₁ X₂ Y₂ : UnitaryRep.{u} G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    PLift (repDagger (repTensorHom f g) = repTensorHom (repDagger f) (repDagger g)) :=
  let L := repDagger (repTensorHom f g)
  let R := repTensorHom (repDagger f) (repDagger g)
  repTensorHomExt L R fun y₁ y₂ => ext_inner_left ℂ fun z =>
    Completion.induction_on z
      (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))
      fun a => TensorProduct.induction_on a
        ((inner_zero_left _).trans (inner_zero_left _).symm)
        (fun x₁ x₂ =>
          (ContinuousLinearMap.adjoint_inner_right (repTensorHom f g).hom
            (repTmul X₁ X₂ x₁ x₂) (repTmul Y₁ Y₂ y₁ y₂)).trans
            ((congrArg (inner ℂ · (repTmul Y₁ Y₂ y₁ y₂))
              (repTensorHomApp f g x₁ x₂).down).trans
              ((Completion.inner_coe (f.hom x₁ ⊗ₜ[ℂ] g.hom x₂) (y₁ ⊗ₜ[ℂ] y₂)).trans
                ((congrArg₂ (· * ·)
                  (ContinuousLinearMap.adjoint_inner_right f.hom x₁ y₁).symm
                  (ContinuousLinearMap.adjoint_inner_right g.hom x₂ y₂).symm).trans
                  ((Completion.inner_coe (x₁ ⊗ₜ[ℂ] x₂)
                    ((repDagger f).hom y₁ ⊗ₜ[ℂ] (repDagger g).hom y₂)).symm.trans
                    (congrArg (inner ℂ (repTmul X₁ X₂ x₁ x₂))
                      (repTensorHomApp (repDagger f) (repDagger g) y₁ y₂).down.symm))))))
        (fun p q hp hq =>
          ((congrArg (inner ℂ · (repApp L (repTmul Y₁ Y₂ y₁ y₂)))
            (Completion.coe_add p q)).trans (inner_add_left _ _ _)).trans
            ((congrArg₂ (· + ·) hp hq).trans
              ((congrArg (inner ℂ · (repApp R (repTmul Y₁ Y₂ y₁ y₂)))
                (Completion.coe_add p q)).trans (inner_add_left _ _ _)).symm))

/-- Compatibility of `repDagger` with an isomorphism backed by a linear isometric equivalence. -/
noncomputable def repDaggerIso {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} (i : V ≅ W) (e : V.Space ≃ₗᵢ[ℂ] W.Space)
    (hhom : ∀ x : V.Space, repApp i.hom x = e x)
    (hinv : ∀ y : W.Space, repApp i.inv y = e.symm y) :
    PLift (repDagger i.hom = i.inv) :=
  intertwinerExt (repDagger i.hom) i.inv <| ContinuousLinearMap.ext fun y =>
    ext_inner_left ℂ fun x =>
      (ContinuousLinearMap.adjoint_inner_right i.hom.hom x y).trans
        ((congrArg (inner ℂ · y) (hhom x)).trans
          ((congrArg (inner ℂ (e x)) (e.apply_symm_apply y).symm).trans
            ((e.inner_map_map x (e.symm y)).trans
              (congrArg (inner ℂ x) (hinv y).symm))))

/-- Compatibility of `repDagger` with `repAssociator`. -/
noncomputable def repDaggerAssociator {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep.{u} G) :
    PLift (repDagger (repAssociator X Y Z).hom = (repAssociator X Y Z).inv) :=
  repDaggerIso (repAssociator X Y Z) (assocComplLIE X.Space Y.Space Z.Space)
    (fun _ => rfl) (fun _ => rfl)

/-- Compatibility of `repDagger` with `λ_`. -/
noncomputable def repDaggerLeftUnitor {G : Type u} [Group G] [TopologicalSpace G]
    (X : UnitaryRep.{u} G) : PLift (repDagger (λ_ X).hom = (λ_ X).inv) :=
  repDaggerIso (λ_ X) (leftUnitorLIE X.Space) (fun _ => rfl) (fun _ => rfl)

/-- Compatibility of `repDagger` with `ρ_`. -/
noncomputable def repDaggerRightUnitor {G : Type u} [Group G] [TopologicalSpace G]
    (X : UnitaryRep.{u} G) : PLift (repDagger (ρ_ X).hom = (ρ_ X).inv) :=
  repDaggerIso (ρ_ X) (rightUnitorLIE X.Space) (fun _ => rfl) (fun _ => rfl)

/-- Compatibility of `repDagger` with `repBraiding`. -/
noncomputable def repDaggerBraiding {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep.{u} G) :
    PLift (repDagger (repBraiding X Y).hom = (repBraiding X Y).inv) :=
  repDaggerIso (repBraiding X Y) (mapComplLIE (TensorProduct.commIsometry ℂ X.Space Y.Space))
    (fun _ => rfl) (fun _ => rfl)

/-- The symmetric monoidal `†`-category `Rep(G)` of strongly continuous unitary representations of
a topological group `G` on complex Hilbert spaces. -/
noncomputable def repCat (G : Type u) [Group G] [TopologicalSpace G] :
    SymMonoidalDaggerCat.{u} :=
  { Obj := UnitaryRep.{u} G
    instMonoidal := unitaryRepMonoidal G
    instSymmetric := unitaryRepSymmetric G
    dagger := repDagger
    dagger_id := fun X =>
      (intertwinerExt (repDagger (𝟙 X)) (𝟙 X) ContinuousLinearMap.adjoint_id).down
    dagger_comp := fun f g =>
      (intertwinerExt (repDagger (f ≫ g)) (repDagger g ≫ repDagger f)
        (ContinuousLinearMap.adjoint_comp g.hom f.hom)).down
    dagger_dagger := fun f =>
      (intertwinerExt (repDagger (repDagger f)) f (ContinuousLinearMap.adjoint_adjoint f.hom)).down
    dagger_tensorHom := fun f g => (repDaggerTensor f g).down
    dagger_associator := fun X Y Z => (repDaggerAssociator X Y Z).down
    dagger_leftUnitor := fun X => (repDaggerLeftUnitor X).down
    dagger_rightUnitor := fun X => (repDaggerRightUnitor X).down
    dagger_braiding := fun X Y => (repDaggerBraiding X Y).down }

/-- There is a property of symmetric monoidal `†`-categories (invariant under unitary symmetric
monoidal `†`-equivalence) which holds for `Rep(G)` if and only if the locally compact Hausdorff
group `G` is discrete. -/
theorem main :
    ∃ P : SymMonoidalDaggerCat.{u} → Prop,
      (∀ C D : SymMonoidalDaggerCat.{u},
        Nonempty (SymMonoidalDaggerEquiv C D) → (P C ↔ P D)) ∧
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G],
        P (repCat G) ↔ DiscreteTopology G := by
  sorry

end OMA.S_mo_457815
