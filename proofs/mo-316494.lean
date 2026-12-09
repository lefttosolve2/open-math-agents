import OMAStatements.S_mo_316494
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disproof of MathOverflow 316494

We refute the statement of MathOverflow 316494 by exhibiting a concrete counterexample of stacks
in groupoids over the category `Man` of smooth real manifolds (for the open-cover Grothendieck
topology):

- `D := representable pt`, where `pt = ℝ⁰` is the terminal 0-dimensional smooth manifold.
- `C` is the strict discrete stack sending a smooth manifold `U` to the discrete groupoid
  `Discrete (Set U)` with pullback along a smooth map `f : V → U` given by preimage `f ⁻¹' ·`.
  This satisfies effective descent for all open covers (in fact, for every jointly surjective
  sieve on `Man`).
- `F : D ⟶ C` picks out the full subset `Set.univ : Set U` on every manifold `U`.
- Because `D` is terminal and `C` is discrete, the 2-fiber product `D ×_C D` is represented by
  `Q := D` itself (`p1 = p2 = 𝟙 D`, `α = Iso.refl _`), and the relative diagonal `δ := 𝟙 D`
  is an equivalence, hence representable (every pullback along a manifold `N` is `N` itself).
- Taking `M := pt` and `p := 𝟙 D`, `p` is likewise representable.
- However, `p ≫ F : representable pt ⟶ C` is NOT representable by any smooth manifold.
  Pulling back along `q : representable ℝ² ⟶ C`, which sends `g : U → ℝ²` to the subset
  `{u ∈ U | g(u)₀ · g(u)₁ = 0}`, yields the functor of smooth maps into the union of the two
  coordinate axes `S = {(x, y) ∈ ℝ² | x y = 0}`. If this functor were represented by a smooth
  manifold `P` of dimension `d`, the projection `h : P → ℝ²` would be a continuous injection
  onto `S` admitting continuous lifts of the coordinate axes `t ↦ (t, 0)` and `t ↦ (0, t)`.
  This is impossible for every dimension `d ∈ ℕ`:
  * `d = 0`: `p₀ = h⁻¹(0, 0)` would be isolated, contradicting continuity of the lift of `(t, 0)`.
  * `d = 1`: in a chart around `p₀`, the lifted `x`-axis covers an open interval around `p₀` by
    the intermediate value theorem, forcing it to intersect the lifted `y`-axis off `p₀`.
  * `d ≥ 2`: a small circle inside a chart ball around `p₀` maps continuously and injectively
    into `S \ {(0, 0)}`; by connectedness of `[0, 2π]` it lies in a single coordinate axis,
    contradicting the intermediate value theorem on `[0, π]` and `[π, 2π]`.
-/

namespace Mo316494Disproof

open CategoryTheory Bicategory Opposite OMA.S_mo_316494
open scoped ContDiff Pseudofunctor.StrongTrans

/-! ### Part 1: Model Euclidean manifolds and basic smooth maps -/

private noncomputable abbrev euclidMan (n : ℕ) : SmoothMan where
  dim := n
  carrier := EuclideanSpace ℝ (Fin n)
  top := inferInstance
  t2 := inferInstance
  secondCountable := inferInstance
  charted := inferInstance
  smooth := inferInstance

private noncomputable abbrev ptMan : SmoothMan := euclidMan 0
private noncomputable abbrev realMan : SmoothMan := euclidMan 1
private noncomputable abbrev planeMan : SmoothMan := euclidMan 2

private lemma smoothMap_ext {M N : SmoothMan} {f g : M ⟶ N} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def constSmooth (M N : SmoothMan) (y : N.carrier) : M ⟶ N where
  toFun := fun _ => y
  contMDiff := contMDiff_const

private lemma pt_carrier_subsingleton : Subsingleton ptMan.carrier := by
  refine ⟨fun x y => ?_⟩
  ext i
  exact Fin.elim0 i

private lemma hom_pt_subsingleton (U : SmoothMan) : Subsingleton (U ⟶ ptMan) := by
  refine ⟨fun f g => smoothMap_ext (funext fun x => ?_)⟩
  exact pt_carrier_subsingleton.elim _ _

private noncomputable def toPt (U : SmoothMan) : U ⟶ ptMan :=
  constSmooth U ptMan 0

private lemma hom_pt_eq (U : SmoothMan) (f : U ⟶ ptMan) : f = toPt U :=
  (hom_pt_subsingleton U).elim f (toPt U)

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma mkVec2_apply_zero (a b : ℝ) : mkVec2 a b 0 = a := rfl
private lemma mkVec2_apply_one (a b : ℝ) : mkVec2 a b 1 = b := rfl

private lemma contMDiff_mkVec2 {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContMDiff (euclidModel 1) (euclidModel 2) (⊤ : ℕ∞) (fun t => mkVec2 (f t) (g t)) := by
  rw [contMDiff_iff_contDiff]
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun t => ![f t, g t]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private noncomputable def xAxisMap : realMan ⟶ planeMan where
  toFun := fun t => mkVec2 (t 0) 0
  contMDiff :=
    contMDiff_mkVec2
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
      contDiff_const

private noncomputable def yAxisMap : realMan ⟶ planeMan where
  toFun := fun t => mkVec2 0 (t 0)
  contMDiff :=
    contMDiff_mkVec2
      contDiff_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)

private noncomputable def realToMan (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![t]

private lemma continuous_realToMan : Continuous realToMan :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact continuous_id)

private lemma realToMan_apply_zero (t : ℝ) : realToMan t 0 = t := rfl

/-! ### Part 2: Discrete prestacks, strong transformations, and stack verification -/

private lemma discrete_hom_subsingleton {α : Type 0} (x y : Discrete α) :
    Subsingleton (x ⟶ y) :=
  ⟨fun f g => by
    cases f with | up f' =>
    cases g with | up g' =>
    cases f'
    cases g'
    rfl⟩

private lemma discrete_eq_of_hom {α : Type 0} {x y : Discrete α} (f : x ⟶ y) : x = y := by
  cases x
  cases y
  cases f with
  | up h => cases h with
    | up heq => cases heq; rfl

private lemma discrete_isGroupoid {α : Type 0} {x y : Discrete α} (f : x ⟶ y) : IsIso f := by
  obtain rfl := discrete_eq_of_hom f
  have hf : f = 𝟙 x := (discrete_hom_subsingleton x x).elim f (𝟙 x)
  rw [hf]
  exact inferInstance

private def ofPresheaf (P : SmoothManᵒᵖ ⥤ Type 0) : Prestack :=
  (P ⋙ typeToCat.{0}).toPseudofunctor'

private lemma ofPresheaf_isGroupoid (P : SmoothManᵒᵖ ⥤ Type 0)
    (U : LocallyDiscrete SmoothManᵒᵖ) {x y : (ofPresheaf P).obj U} (f : x ⟶ y) : IsIso f :=
  discrete_isGroupoid f

private lemma cat_hom2_eq_discrete {X : Type 0} [Category.{0} X] {α : Type 0}
    {F G : Cat.of X ⟶ Cat.of (Discrete α)} (η θ : F ⟶ G) : η = θ := by
  ext x
  exact (discrete_hom_subsingleton _ _).elim _ _

private def ofNatTrans {P Q : SmoothManᵒᵖ ⥤ Type 0} (η : P ⟶ Q) :
    ofPresheaf P ⟶ ofPresheaf Q where
  app U := (typeToCat.{0}.map (η.app U.as))
  naturality {U V} f :=
    eqToIso (by
      show (typeToCat.{0}.map (P.map f.as) ≫ typeToCat.{0}.map (η.app V.as)) =
        (typeToCat.{0}.map (η.app U.as) ≫ typeToCat.{0}.map (Q.map f.as))
      rw [← typeToCat.map_comp, ← typeToCat.map_comp]
      exact congrArg typeToCat.{0}.map (η.naturality f.as))
  naturality_naturality _ := cat_hom2_eq_discrete _ _
  naturality_id _ := cat_hom2_eq_discrete _ _
  naturality_comp _ _ := cat_hom2_eq_discrete _ _

private lemma ofPresheaf_obj_eq {P : SmoothManᵒᵖ ⥤ Type 0} {U V : SmoothMan}
    (f : U ⟶ V) (x : P.obj (op V)) :
    ((ofPresheaf P).map (Quiver.Hom.toLoc f.op)).toFunctor.obj (Discrete.mk x) =
      Discrete.mk (P.map f.op x) := rfl

private lemma ofPresheaf_isStack_of_sheaf (P : SmoothManᵒᵖ ⥤ Type 0)
    (hsep : ∀ {S : SmoothMan} (R : Sieve S), R ∈ openCoverTopology S →
      ∀ (x y : P.obj (op S)), (∀ (U : SmoothMan) (f : U ⟶ S), R f → P.map f.op x = P.map f.op y) →
        x = y)
    (hglue : ∀ {S : SmoothMan} (R : Sieve S), R ∈ openCoverTopology S →
      ∀ (s : ∀ (a : R.arrows.category), P.obj (op a.obj.left)),
        (∀ (Z : SmoothMan) (q : Z ⟶ S) (a b : R.arrows.category)
          (g1 : Z ⟶ a.obj.left) (g2 : Z ⟶ b.obj.left),
          g1 ≫ a.obj.hom = q → g2 ≫ b.obj.hom = q →
            P.map g1.op (s a) = P.map g2.op (s b)) →
        ∃ (x : P.obj (op S)), ∀ (a : R.arrows.category), P.map a.obj.hom.op x = s a) :
    (ofPresheaf P).IsStack openCoverTopology := by
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  rw [Pseudofunctor.isStackFor_iff]
  let F := (ofPresheaf P).toDescentData (fun (a : R.arrows.category) => a.obj.hom)
  have hfull : F.Full := {
    map_surjective := fun {x y} φ => by
      cases x with | mk x0 =>
      cases y with | mk y0 =>
      have heq : x0 = y0 := hsep R hR x0 y0 fun U f hf => by
        let a : R.arrows.category := ⟨Over.mk f, hf⟩
        have hcomp := φ.hom a
        have hd := discrete_eq_of_hom hcomp
        exact congrArg Discrete.as hd
      subst heq
      refine ⟨𝟙 _, ?_⟩
      ext a
      exact (discrete_hom_subsingleton _ _).elim _ _ }
  have hfaith : F.Faithful := {
    map_injective := fun {_ _ _ _} _ => (discrete_hom_subsingleton _ _).elim _ _ }
  have hess : F.EssSurj := {
    mem_essImage := fun dd => by
      have hcompat : ∀ (Z : SmoothMan) (q : Z ⟶ S) (a b : R.arrows.category)
          (g1 : Z ⟶ a.obj.left) (g2 : Z ⟶ b.obj.left),
          g1 ≫ a.obj.hom = q → g2 ≫ b.obj.hom = q →
            P.map g1.op (dd.obj a).as = P.map g2.op (dd.obj b).as := by
        intro Z q a b g1 g2 hg1 hg2
        have hiso := dd.iso q g1 g2 hg1 hg2
        have hd := discrete_eq_of_hom hiso.hom
        exact congrArg Discrete.as hd
      obtain ⟨x, hx⟩ := hglue R hR (fun a => (dd.obj a).as) hcompat
      refine ⟨Discrete.mk x, ⟨Pseudofunctor.DescentData.isoMk (fun a => Discrete.eqToIso ?_) ?_⟩⟩
      · exact (hx a)
      · intro Z q a b g1 g2 hg1 hg2
        exact (discrete_hom_subsingleton _ _).elim _ _ }
  exact { }

/-! ### Part 3: The counterexample stacks `D`, `C` and morphisms `F`, `q` -/

private noncomputable def D_stack : StackOverMan where
  obj := representable ptMan
  isStack := by
    refine ofPresheaf_isStack_of_sheaf (yoneda.obj ptMan) ?_ ?_
    · intro S _ _ x y _
      exact (hom_pt_subsingleton S).elim x y
    · intro S _ _ _ _
      exact ⟨toPt S, fun a => (hom_pt_subsingleton a.obj.left).elim _ _⟩
  isGroupoid := fun U {_ _} f => ofPresheaf_isGroupoid (yoneda.obj ptMan) U f

private abbrev setPresheaf : SmoothManᵒᵖ ⥤ Type 0 where
  obj M := Set M.unop.carrier
  map f := TypeCat.ofHom (fun s => f.unop.toFun ⁻¹' s)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma openCover_jointly_surj {S : SmoothMan} {R : Sieve S}
    (hR : R ∈ openCoverTopology S) (x : S.carrier) :
    ∃ (a : R.arrows.category) (y : a.obj.left.carrier), a.obj.hom.toFun y = x := by
  obtain ⟨U, hxU, hRU⟩ := hR x
  exact ⟨⟨Over.mk (openIncl S U), hRU⟩, ⟨x, hxU⟩, rfl⟩

private noncomputable def C_stack : StackOverMan where
  obj := ofPresheaf setPresheaf
  isStack := by
    refine ofPresheaf_isStack_of_sheaf setPresheaf ?_ ?_
    · intro S R hR A B hAB
      ext x
      obtain ⟨a, y, hy⟩ := openCover_jointly_surj hR x
      have hset := hAB a.obj.left a.obj.hom a.property
      change a.obj.hom.toFun ⁻¹' A = a.obj.hom.toFun ⁻¹' B at hset
      have hmem : y ∈ a.obj.hom.toFun ⁻¹' A ↔ y ∈ a.obj.hom.toFun ⁻¹' B := by
        rw [hset]
      simpa [Set.mem_preimage, hy] using hmem
    · intro S R hR s hcompat
      let A : Set S.carrier :=
        { x | ∃ (a : R.arrows.category) (y : a.obj.left.carrier),
            a.obj.hom.toFun y = x ∧ y ∈ s a }
      refine ⟨A, fun b => ?_⟩
      ext y
      constructor
      · rintro ⟨a, z, haz, hz⟩
        let gz : ptMan ⟶ a.obj.left := constSmooth ptMan a.obj.left z
        let gy : ptMan ⟶ b.obj.left := constSmooth ptMan b.obj.left y
        let q : ptMan ⟶ S := constSmooth ptMan S (b.obj.hom.toFun y)
        have hgz : gz ≫ a.obj.hom = q := smoothMap_ext (funext fun _ => haz)
        have hgy : gy ≫ b.obj.hom = q := smoothMap_ext (funext fun _ => rfl)
        have heq := hcompat ptMan q a b gz gy hgz hgy
        change gz.toFun ⁻¹' s a = gy.toFun ⁻¹' s b at heq
        have h0 : (0 : ptMan.carrier) ∈ gz.toFun ⁻¹' s a ↔
            (0 : ptMan.carrier) ∈ gy.toFun ⁻¹' s b := by
          rw [heq]
        exact h0.mp hz
      · intro hy
        exact ⟨b, y, rfl, hy⟩
  isGroupoid := fun U {_ _} f => ofPresheaf_isGroupoid setPresheaf U f

private def etaF : yoneda.obj ptMan ⟶ setPresheaf where
  app _ := TypeCat.ofHom (fun _ => Set.univ)
  naturality _ _ _ := rfl

private noncomputable def F_hom : D_stack.obj ⟶ C_stack.obj :=
  ofNatTrans etaF

private def etaQ : yoneda.obj planeMan ⟶ setPresheaf where
  app _ := TypeCat.ofHom (fun g => { u | g.toFun u 0 * g.toFun u 1 = 0 })
  naturality _ _ _ := rfl

private noncomputable def q_hom : representable planeMan ⟶ C_stack.obj :=
  ofNatTrans etaQ

/-! ### Part 4: Verification of the hypotheses `IsDiagonal` and `IsRepresentable` -/

private lemma isTwoPullback_id_F :
    IsTwoPullback F_hom F_hom (𝟙 D_stack.obj) (𝟙 D_stack.obj)
      (Iso.refl (𝟙 D_stack.obj ≫ F_hom)) := by
  intro U
  let G := toFiberProdCat (𝟙 D_stack.obj) (𝟙 D_stack.obj) (Iso.refl (𝟙 D_stack.obj ≫ F_hom)) U
  have hhom_sub : ∀ (a b : FiberProdCat (F_hom.app U).toFunctor (F_hom.app U).toFunctor),
      Subsingleton (a ⟶ b) := fun a b => ⟨fun f g => by
    cases f with | mk fl fr fw =>
    cases g with | mk gl gr gw =>
    have h1 : fl = gl := (discrete_hom_subsingleton _ _).elim fl gl
    have h2 : fr = gr := (discrete_hom_subsingleton _ _).elim fr gr
    subst h1; subst h2; rfl⟩
  have hobj_sub : ∀ (a b : FiberProdCat (F_hom.app U).toFunctor (F_hom.app U).toFunctor),
      Nonempty (a ≅ b) := fun a b => by
    have hl : a.left = b.left := by
      cases a.left; cases b.left
      exact congrArg Discrete.mk ((hom_pt_subsingleton U.as.unop).elim _ _)
    have hr : a.right = b.right := by
      cases a.right; cases b.right
      exact congrArg Discrete.mk ((hom_pt_subsingleton U.as.unop).elim _ _)
    refine ⟨{
      hom := ⟨eqToHom hl, eqToHom hr, (discrete_hom_subsingleton _ _).elim _ _⟩
      inv := ⟨eqToHom hl.symm, eqToHom hr.symm, (discrete_hom_subsingleton _ _).elim _ _⟩
      hom_inv_id := (hhom_sub _ _).elim _ _
      inv_hom_id := (hhom_sub _ _).elim _ _ }⟩
  have hfull : G.Full := {
    map_surjective := fun {x y} φ => by
      have hxy : x = y := by
        cases x; cases y
        exact congrArg Discrete.mk ((hom_pt_subsingleton U.as.unop).elim _ _)
      subst hxy
      exact ⟨𝟙 x, (hhom_sub _ _).elim _ _⟩ }
  have hfaith : G.Faithful := {
    map_injective := fun _ => (discrete_hom_subsingleton _ _).elim _ _ }
  have hess : G.EssSurj := {
    mem_essImage := fun b => ⟨Discrete.mk (toPt U.as.unop), hobj_sub _ b⟩ }
  exact { }

private lemma isDiagonal_counterexample :
    IsDiagonal F_hom (𝟙 D_stack.obj) (𝟙 D_stack.obj) (Iso.refl (𝟙 D_stack.obj ≫ F_hom))
      (𝟙 D_stack.obj) := by
  refine ⟨isTwoPullback_id_F, λ_ (𝟙 D_stack.obj), λ_ (𝟙 D_stack.obj), ?_⟩
  simp

private lemma isRepresentable_id_D : IsRepresentable (𝟙 D_stack.obj) := by
  intro N r
  let γ : r ≫ 𝟙 D_stack.obj ≅ 𝟙 (representable N) ≫ r := ρ_ r ≪≫ (λ_ r).symm
  refine ⟨N, r, 𝟙 (representable N), γ, fun U => ?_⟩
  let idD0 : D_stack.obj ⟶ D_stack.obj := 𝟙 D_stack.obj
  let G := toFiberProdCat r (𝟙 (representable N)) γ U
  have hhom_sub : ∀ (a b : FiberProdCat (idD0.app U).toFunctor (r.app U).toFunctor),
      Subsingleton (a ⟶ b) := fun a b => ⟨fun f g => by
    cases f with | mk fl fr fw =>
    cases g with | mk gl gr gw =>
    have h1 : fl = gl := (discrete_hom_subsingleton _ _).elim fl gl
    have h2 : fr = gr := (discrete_hom_subsingleton _ _).elim fr gr
    subst h1; subst h2; rfl⟩
  have hfull : G.Full := {
    map_surjective := fun {x y} φ => by
      have hxy : x = y := discrete_eq_of_hom φ.right
      subst hxy
      exact ⟨𝟙 x, (hhom_sub _ _).elim _ _⟩ }
  have hfaith : G.Faithful := {
    map_injective := fun _ => (discrete_hom_subsingleton _ _).elim _ _ }
  have hess : G.EssSurj := {
    mem_essImage := fun b => by
      refine ⟨b.right, ⟨?_⟩⟩
      have hl : (G.obj b.right).left = b.left := by
        cases (G.obj b.right).left
        cases b.left
        exact congrArg Discrete.mk ((hom_pt_subsingleton U.as.unop).elim _ _)
      exact {
        hom := ⟨eqToHom hl, 𝟙 b.right, (discrete_hom_subsingleton _ _).elim _ _⟩
        inv := ⟨eqToHom hl.symm, 𝟙 b.right, (discrete_hom_subsingleton _ _).elim _ _⟩
        hom_inv_id := (hhom_sub _ _).elim _ _
        inv_hom_id := (hhom_sub _ _).elim _ _ } }
  exact { }

/-! ### Part 5: Extracting Yoneda data from a hypothetical representing manifold `P` -/

private lemma representable_naturality {P N U : SmoothMan}
    (π : representable P ⟶ representable N) (k : U ⟶ P) :
    ((π.app (.mk (op U))).toFunctor.obj (Discrete.mk k)).as =
      k ≫ ((π.app (.mk (op P))).toFunctor.obj (Discrete.mk (𝟙 P))).as := by
  have hnat := (π.naturality (Quiver.Hom.toLoc k.op)).hom.toNatTrans.app (Discrete.mk (𝟙 P))
  have hd := discrete_eq_of_hom hnat
  have has := congrArg Discrete.as hd
  change ((π.app (.mk (op U))).toFunctor.obj (Discrete.mk (k ≫ 𝟙 P))).as =
    k ≫ ((π.app (.mk (op P))).toFunctor.obj (Discrete.mk (𝟙 P))).as at has
  rwa [Category.comp_id] at has

private lemma pullback_yields_cross_bijection {P : SmoothMan}
    (p1 : representable P ⟶ D_stack.obj) (p2 : representable P ⟶ representable planeMan)
    (γ : p1 ≫ (𝟙 D_stack.obj ≫ F_hom) ≅ p2 ≫ q_hom)
    (hpb : IsTwoPullback (𝟙 D_stack.obj ≫ F_hom) q_hom p1 p2 γ) :
    ∃ h : P ⟶ planeMan,
      Function.Injective h.toFun ∧
      (∀ x : P.carrier, h.toFun x 0 * h.toFun x 1 = 0) ∧
      (∃ k1 : realMan ⟶ P, k1 ≫ h = xAxisMap) ∧
      (∃ k2 : realMan ⟶ P, k2 ≫ h = yAxisMap) := by
  let h : P ⟶ planeMan := ((p2.app (.mk (op P))).toFunctor.obj (Discrete.mk (𝟙 P))).as
  have hp2_eq : ∀ {U : SmoothMan} (k : U ⟶ P),
      ((p2.app (.mk (op U))).toFunctor.obj (Discrete.mk k)).as = k ≫ h :=
    fun k => representable_naturality p2 k
  have hmem : ∀ x : P.carrier, h.toFun x 0 * h.toFun x 1 = 0 := by
    have hiso := (strongTransIsoApp γ (.mk (op P))).app (Discrete.mk (𝟙 P))
    have hd := congrArg Discrete.as (discrete_eq_of_hom hiso.hom)
    change (Set.univ : Set P.carrier) = { x | h.toFun x 0 * h.toFun x 1 = 0 } at hd
    intro x
    have hx : x ∈ (Set.univ : Set P.carrier) := trivial
    rw [hd] at hx
    exact hx
  have hinj : Function.Injective h.toFun := by
    intro x1 x2 hx
    let k1 : ptMan ⟶ P := constSmooth ptMan P x1
    let k2 : ptMan ⟶ P := constSmooth ptMan P x2
    have hk_eq : k1 ≫ h = k2 ≫ h := smoothMap_ext (funext fun _ => hx)
    let U : LocallyDiscrete SmoothManᵒᵖ := .mk (op ptMan)
    let G := toFiberProdCat p1 p2 γ U
    have heqG := hpb U
    have hl : (G.obj (Discrete.mk k1)).left = (G.obj (Discrete.mk k2)).left := by
      cases (G.obj (Discrete.mk k1)).left
      cases (G.obj (Discrete.mk k2)).left
      exact congrArg Discrete.mk ((hom_pt_subsingleton ptMan).elim _ _)
    have hr : (G.obj (Discrete.mk k1)).right = (G.obj (Discrete.mk k2)).right := by
      apply Discrete.ext
      change ((p2.app U).toFunctor.obj (Discrete.mk k1)).as =
        ((p2.app U).toFunctor.obj (Discrete.mk k2)).as
      rw [hp2_eq k1, hp2_eq k2, hk_eq]
    let φ : G.obj (Discrete.mk k1) ⟶ G.obj (Discrete.mk k2) :=
      ⟨eqToHom hl, eqToHom hr, (discrete_hom_subsingleton _ _).elim _ _⟩
    obtain ⟨ψ, _⟩ := G.map_surjective φ
    have hk12 : k1 = k2 := congrArg Discrete.as (discrete_eq_of_hom ψ)
    exact congrArg (fun f : ptMan ⟶ P => f.toFun 0) hk12
  have hlift : ∀ (g : realMan ⟶ planeMan),
      (∀ t : realMan.carrier, g.toFun t 0 * g.toFun t 1 = 0) →
      ∃ k : realMan ⟶ P, k ≫ h = g := by
    intro g hg
    let U : LocallyDiscrete SmoothManᵒᵖ := .mk (op realMan)
    let G := toFiberProdCat p1 p2 γ U
    have heqG := hpb U
    have hset : (Set.univ : Set realMan.carrier) = { t | g.toFun t 0 * g.toFun t 1 = 0 } := by
      ext t
      exact ⟨fun _ => hg t, fun _ => trivial⟩
    let b : FiberProdCat (((𝟙 D_stack.obj ≫ F_hom).app U).toFunctor) ((q_hom.app U).toFunctor) :=
      ⟨Discrete.mk (toPt realMan), Discrete.mk g, Discrete.eqToIso hset⟩
    obtain ⟨k, ⟨hkiso⟩⟩ := heqG.essSurj.mem_essImage b
    refine ⟨k.as, ?_⟩
    have hr := congrArg Discrete.as (discrete_eq_of_hom hkiso.hom.right)
    have hpk : ((p2.app U).toFunctor.obj k).as = k.as ≫ h := by
      cases k with | mk km => exact hp2_eq km
    exact hpk.symm.trans hr
  refine ⟨h, hinj, hmem, ?_, ?_⟩
  · exact hlift xAxisMap (fun t => by simp [xAxisMap, mkVec2_apply_zero, mkVec2_apply_one])
  · exact hlift yAxisMap (fun t => by simp [yAxisMap, mkVec2_apply_zero, mkVec2_apply_one])

/-! ### Part 6: Elementary topological impossibility (dimensions `0`, `1`, and `d + 2`) -/

private lemma opposite_signs_of_inj {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc (-δ) δ))
    (hinj : Set.InjOn f (Set.Icc (-δ) δ)) :
    (f (-δ) < f 0 ∧ f 0 < f δ) ∨ (f δ < f 0 ∧ f 0 < f (-δ)) := by
  have hneg : f (-δ) ≠ f 0 := fun heq => by
    have := hinj ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ heq
    linarith
  have hpos : f δ ≠ f 0 := fun heq => by
    have := hinj ⟨by linarith, le_refl _⟩ ⟨by linarith, by linarith⟩ heq
    linarith
  rcases lt_or_gt_of_ne hneg with hlt | hgt <;> rcases lt_or_gt_of_ne hpos with hlt' | hgt'
  · exfalso
    set m := f 0 - min (f 0 - f (-δ)) (f 0 - f δ) / 2 with hm
    have hmin_pos : 0 < min (f 0 - f (-δ)) (f 0 - f δ) := lt_min (by linarith) (by linarith)
    have hm_lt : m < f 0 := by linarith [hm]
    have hm_gt1 : f (-δ) < m := by
      have : min (f 0 - f (-δ)) (f 0 - f δ) ≤ f 0 - f (-δ) := min_le_left _ _
      linarith [hm]
    have hm_gt2 : f δ < m := by
      have : min (f 0 - f (-δ)) (f 0 - f δ) ≤ f 0 - f δ := min_le_right _ _
      linarith [hm]
    have h1 : m ∈ Set.Icc (f (-δ)) (f 0) := ⟨le_of_lt hm_gt1, le_of_lt hm_lt⟩
    obtain ⟨t1, ht1, hft1⟩ := intermediate_value_Icc (by linarith : -δ ≤ 0)
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) h1
    have h2 : m ∈ Set.Icc (f δ) (f 0) := ⟨le_of_lt hm_gt2, le_of_lt hm_lt⟩
    obtain ⟨t2, ht2, hft2⟩ := intermediate_value_Icc' (by linarith : 0 ≤ δ)
      (hcont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) h2
    have ht1_lt : t1 < 0 := lt_of_le_of_ne ht1.2 fun h => by rw [h] at hft1; linarith
    have ht2_gt : 0 < t2 := lt_of_le_of_ne ht2.1 fun h => by rw [← h] at hft2; linarith
    have heq := hinj ⟨ht1.1, by linarith [ht1.2]⟩ ⟨by linarith [ht2.1], ht2.2⟩
      (hft1.trans hft2.symm)
    linarith
  · exact Or.inl ⟨hlt, hgt'⟩
  · exact Or.inr ⟨hlt', hgt⟩
  · exfalso
    set m := f 0 + min (f (-δ) - f 0) (f δ - f 0) / 2 with hm
    have hmin_pos : 0 < min (f (-δ) - f 0) (f δ - f 0) := lt_min (by linarith) (by linarith)
    have hm_gt : f 0 < m := by linarith [hm]
    have hm_lt1 : m < f (-δ) := by
      have : min (f (-δ) - f 0) (f δ - f 0) ≤ f (-δ) - f 0 := min_le_left _ _
      linarith [hm]
    have hm_lt2 : m < f δ := by
      have : min (f (-δ) - f 0) (f δ - f 0) ≤ f δ - f 0 := min_le_right _ _
      linarith [hm]
    have h1 : m ∈ Set.Icc (f 0) (f (-δ)) := ⟨le_of_lt hm_gt, le_of_lt hm_lt1⟩
    obtain ⟨t1, ht1, hft1⟩ := intermediate_value_Icc' (by linarith : -δ ≤ 0)
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) h1
    have h2 : m ∈ Set.Icc (f 0) (f δ) := ⟨le_of_lt hm_gt, le_of_lt hm_lt2⟩
    obtain ⟨t2, ht2, hft2⟩ := intermediate_value_Icc (by linarith : 0 ≤ δ)
      (hcont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) h2
    have ht1_lt : t1 < 0 := lt_of_le_of_ne ht1.2 fun h => by rw [h] at hft1; linarith
    have ht2_gt : 0 < t2 := lt_of_le_of_ne ht2.1 fun h => by rw [← h] at hft2; linarith
    have heq := hinj ⟨ht1.1, by linarith [ht1.2]⟩ ⟨by linarith [ht2.1], ht2.2⟩
      (hft1.trans hft2.symm)
    linarith

private lemma no_inj_circle_to_real {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 (2 * Real.pi)))
    (hper : f (2 * Real.pi) = f 0)
    (hinj : Set.InjOn f (Set.Ico 0 (2 * Real.pi))) : False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0pi : f 0 ≠ f Real.pi := fun heq => by
    have := hinj ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ heq
    linarith
  set m := (f 0 + f Real.pi) / 2 with hm
  rcases lt_or_gt_of_ne h0pi with hlt | hgt
  · have hm1 : m ∈ Set.Icc (f 0) (f Real.pi) := ⟨by linarith [hm], by linarith [hm]⟩
    obtain ⟨t1, ht1, hft1⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ Real.pi)
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hm1
    have hm2 : m ∈ Set.Icc (f (2 * Real.pi)) (f Real.pi) := by rw [hper]; exact hm1
    obtain ⟨t2, ht2, hft2⟩ := intermediate_value_Icc' (by linarith : Real.pi ≤ 2 * Real.pi)
      (hcont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) hm2
    have ht1_lt : t1 < Real.pi := lt_of_le_of_ne ht1.2 fun h => by rw [h] at hft1; linarith [hm]
    have ht2_gt : Real.pi < t2 := lt_of_le_of_ne ht2.1 fun h => by rw [← h] at hft2; linarith [hm]
    have ht2_lt : t2 < 2 * Real.pi := lt_of_le_of_ne ht2.2 fun h => by
      rw [h, hper] at hft2; linarith [hm]
    have heq := hinj ⟨ht1.1, by linarith⟩ ⟨by linarith, ht2_lt⟩ (hft1.trans hft2.symm)
    linarith
  · have hm1 : m ∈ Set.Icc (f Real.pi) (f 0) := ⟨by linarith [hm], by linarith [hm]⟩
    obtain ⟨t1, ht1, hft1⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ Real.pi)
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hm1
    have hm2 : m ∈ Set.Icc (f Real.pi) (f (2 * Real.pi)) := by rw [hper]; exact hm1
    obtain ⟨t2, ht2, hft2⟩ := intermediate_value_Icc (by linarith : Real.pi ≤ 2 * Real.pi)
      (hcont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) hm2
    have ht1_lt : t1 < Real.pi := lt_of_le_of_ne ht1.2 fun h => by rw [h] at hft1; linarith [hm]
    have ht2_gt : Real.pi < t2 := lt_of_le_of_ne ht2.1 fun h => by rw [← h] at hft2; linarith [hm]
    have ht2_lt : t2 < 2 * Real.pi := lt_of_le_of_ne ht2.2 fun h => by
      rw [h, hper] at hft2; linarith [hm]
    have heq := hinj ⟨ht1.1, by linarith⟩ ⟨by linarith, ht2_lt⟩ (hft1.trans hft2.symm)
    linarith

private lemma cos_sin_injOn_Ico :
    Set.InjOn (fun θ : ℝ => (Real.cos θ, Real.sin θ)) (Set.Ico 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  have hcos : Real.cos a = Real.cos b := congrArg Prod.fst hab
  have hsin : Real.sin a = Real.sin b := congrArg Prod.snd hab
  have hsub : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.cos_sq_add_sin_sq b]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hlt1 : a - b < 2 * Real.pi := by linarith [ha.2, hb.1]
  have hlt2 : -(2 * Real.pi) < a - b := by linarith [ha.1, hb.2]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have hk_lt : (k : ℝ) < (1 : ℤ) := by push_cast; nlinarith
    have hk_gt : (-1 : ℤ) < (k : ℝ) := by push_cast; nlinarith
    have h1 : k < 1 := Int.cast_lt.mp hk_lt
    have h2 : -1 < k := Int.cast_lt.mp hk_gt
    omega
  rw [hk0] at hk
  simp at hk
  linarith

private lemma no_manifold_cross {P : SmoothMan} (h : P ⟶ planeMan)
    (hinj : Function.Injective h.toFun)
    (hmem : ∀ x : P.carrier, h.toFun x 0 * h.toFun x 1 = 0)
    (k1 : realMan ⟶ P) (hk1 : k1 ≫ h = xAxisMap)
    (k2 : realMan ⟶ P) (hk2 : k2 ≫ h = yAxisMap) : False := by
  let c1 : ℝ → P.carrier := fun t => k1.toFun (realToMan t)
  let c2 : ℝ → P.carrier := fun t => k2.toFun (realToMan t)
  have hc1_cont : Continuous c1 := k1.contMDiff.continuous.comp continuous_realToMan
  have hc2_cont : Continuous c2 := k2.contMDiff.continuous.comp continuous_realToMan
  have hc1_h : ∀ t : ℝ, h.toFun (c1 t) = mkVec2 t 0 := fun t =>
    congrArg (fun f : realMan ⟶ planeMan => f.toFun (realToMan t)) hk1
  have hc2_h : ∀ t : ℝ, h.toFun (c2 t) = mkVec2 0 t := fun t =>
    congrArg (fun f : realMan ⟶ planeMan => f.toFun (realToMan t)) hk2
  let p0 : P.carrier := c1 0
  have hp0_h : h.toFun p0 = mkVec2 0 0 := hc1_h 0
  have hc2_0 : c2 0 = p0 := hinj ((hc2_h 0).trans hp0_h.symm)
  cases hdim : P.dim with
  | zero =>
    let φ := chartAt (EuclideanSpace ℝ (Fin P.dim)) p0
    have hsrc_open : IsOpen φ.source := φ.open_source
    have hp0_mem : p0 ∈ φ.source := mem_chart_source _ p0
    have hpre_open : IsOpen (c1 ⁻¹' φ.source) := hsrc_open.preimage hc1_cont
    have h0_mem : (0 : ℝ) ∈ c1 ⁻¹' φ.source := hp0_mem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have ht_mem : δ / 2 ∈ c1 ⁻¹' φ.source := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith)
    have hφ_eq : φ (c1 (δ / 2)) = φ p0 := by
      ext i
      rw [hdim] at i
      exact Fin.elim0 i
    have hpt_eq : c1 (δ / 2) = p0 := φ.injOn ht_mem hp0_mem hφ_eq
    have h0_eq : h.toFun (c1 (δ / 2)) 0 = h.toFun p0 0 := congrArg (fun x => h.toFun x 0) hpt_eq
    rw [hc1_h, hp0_h, mkVec2_apply_zero, mkVec2_apply_zero] at h0_eq
    linarith
  | succ d =>
    cases d with
    | zero =>
      let φ := chartAt (EuclideanSpace ℝ (Fin P.dim)) p0
      let i0 : Fin P.dim := ⟨0, by omega⟩
      have hp0_mem : p0 ∈ φ.source := mem_chart_source _ p0
      have hopen1 : IsOpen (c1 ⁻¹' φ.source) := φ.open_source.preimage hc1_cont
      have hopen2 : IsOpen (c2 ⁻¹' φ.source) := φ.open_source.preimage hc2_cont
      obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hopen1 0 hp0_mem
      obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.mp hopen2 0 (by simpa [hc2_0] using hp0_mem)
      set δ := min r1 r2 / 2 with hδ_def
      have hδ : 0 < δ := by positivity
      have hsub1 : ∀ t ∈ Set.Icc (-δ) δ, c1 t ∈ φ.source := fun t ht => hb1 (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have : δ < r1 := by have := min_le_left r1 r2; linarith [hδ_def]
        constructor <;> linarith [ht.1, ht.2])
      have hsub2 : ∀ t ∈ Set.Icc (-δ) δ, c2 t ∈ φ.source := fun t ht => hb2 (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have : δ < r2 := by have := min_le_right r1 r2; linarith [hδ_def]
        constructor <;> linarith [ht.1, ht.2])
      let f1 : ℝ → ℝ := fun t => φ (c1 t) i0
      let f2 : ℝ → ℝ := fun t => φ (c2 t) i0
      have hcoord_cont : Continuous (fun v : EuclideanSpace ℝ (Fin P.dim) => v i0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i0).continuous
      have hf1_cont : ContinuousOn f1 (Set.Icc (-δ) δ) :=
        hcoord_cont.comp_continuousOn (φ.continuousOn.comp hc1_cont.continuousOn hsub1)
      have hf2_cont : ContinuousOn f2 (Set.Icc (-δ) δ) :=
        hcoord_cont.comp_continuousOn (φ.continuousOn.comp hc2_cont.continuousOn hsub2)
      have hvec_ext : ∀ {u v : EuclideanSpace ℝ (Fin P.dim)}, u i0 = v i0 → u = v := by
        intro u v huv
        ext j
        have hj : j = i0 := Fin.ext (by omega)
        rw [hj]
        exact huv
      have hf1_inj : Set.InjOn f1 (Set.Icc (-δ) δ) := fun s hs t ht hst => by
        have hcs : c1 s = c1 t := φ.injOn (hsub1 s hs) (hsub1 t ht) (hvec_ext hst)
        have := congrArg (fun x => h.toFun x 0) hcs
        simpa [hc1_h, mkVec2_apply_zero] using this
      have hf2_0 : f2 0 = f1 0 := by simp [f1, f2, hc2_0, p0]
      have hf2_contAt : ContinuousAt f2 0 :=
        hf2_cont.continuousAt (Icc_mem_nhds (by linarith) hδ)
      have hsigns := opposite_signs_of_inj hδ hf1_cont hf1_inj
      set ε := min |f1 (-δ) - f1 0| |f1 δ - f1 0|
      have hε : 0 < ε := by
        rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))
        · exact lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))
      obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp hf2_contAt ε hε
      set t2 := min (η / 2) δ
      have ht2_pos : 0 < t2 := lt_min (by linarith) hδ
      have ht2_mem : t2 ∈ Set.Icc (-δ) δ := ⟨by linarith [min_le_right (η / 2) δ], min_le_right _ _⟩
      have hf2_close : |f2 t2 - f1 0| < ε := by
        have := hηb (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht2_pos]
          have := min_le_left (η / 2) δ
          linarith)
        rw [Real.dist_eq, hf2_0] at this
        exact this
      have ht1_ex : ∃ t1 ∈ Set.Icc (-δ) δ, f1 t1 = f2 t2 := by
        rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlo : f1 (-δ) ≤ f2 t2 := by
            have hle : ε ≤ |f1 (-δ) - f1 0| := min_le_left _ _
            rw [abs_of_neg (by linarith)] at hle
            linarith [(abs_lt.mp hf2_close).1]
          have hhi : f2 t2 ≤ f1 δ := by
            have hle : ε ≤ |f1 δ - f1 0| := min_le_right _ _
            rw [abs_of_pos (by linarith)] at hle
            linarith [(abs_lt.mp hf2_close).2]
          exact intermediate_value_Icc (by linarith) hf1_cont ⟨hlo, hhi⟩
        · have hlo : f1 δ ≤ f2 t2 := by
            have hle : ε ≤ |f1 δ - f1 0| := min_le_right _ _
            rw [abs_of_neg (by linarith)] at hle
            linarith [(abs_lt.mp hf2_close).1]
          have hhi : f2 t2 ≤ f1 (-δ) := by
            have hle : ε ≤ |f1 (-δ) - f1 0| := min_le_left _ _
            rw [abs_of_pos (by linarith)] at hle
            linarith [(abs_lt.mp hf2_close).2]
          exact intermediate_value_Icc' (by linarith) hf1_cont ⟨hlo, hhi⟩
      obtain ⟨t1, ht1, hfeq⟩ := ht1_ex
      have hceq : c1 t1 = c2 t2 := φ.injOn (hsub1 t1 ht1) (hsub2 t2 ht2_mem) (hvec_ext hfeq)
      have h1eq := congrArg (fun x => h.toFun x 1) hceq
      rw [hc1_h, hc2_h, mkVec2_apply_one, mkVec2_apply_one] at h1eq
      linarith
    | succ d' =>
      let φ := chartAt (EuclideanSpace ℝ (Fin P.dim)) p0
      let i0 : Fin P.dim := ⟨0, by omega⟩
      let i1 : Fin P.dim := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro heq
        exact absurd (congrArg Fin.val heq) (by norm_num [i0, i1])
      have hc0_mem : φ p0 ∈ φ.target := mem_chart_target _ p0
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ p0) hc0_mem
      let e0 : EuclideanSpace ℝ (Fin P.dim) := EuclideanSpace.single i0 1
      let e1 : EuclideanSpace ℝ (Fin P.dim) := EuclideanSpace.single i1 1
      let circ : ℝ → EuclideanSpace ℝ (Fin P.dim) :=
        fun θ => φ p0 + (r / 2) • (Real.cos θ • e0 + Real.sin θ • e1)
      have hcirc_cont : Continuous circ :=
        continuous_const.add
          (((Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const)).const_smul (r / 2))
      have hcirc_apply : ∀ θ (j : Fin P.dim),
          circ θ j = φ p0 j + (r / 2) *
            ((if j = i0 then Real.cos θ else 0) + (if j = i1 then Real.sin θ else 0)) := by
        intro θ j
        simp [circ, e0, e1, EuclideanSpace.single, PiLp.single_apply, mul_add]
      have hcirc_dist : ∀ θ, dist (circ θ) (φ p0) = r / 2 := by
        intro θ
        rw [dist_eq_norm, show circ θ - φ p0 =
          (r / 2) • (Real.cos θ • e0 + Real.sin θ • e1) by simp [circ]]
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hunit : ‖Real.cos θ • e0 + Real.sin θ • e1‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          have hsum : ∑ j : Fin P.dim, ‖(Real.cos θ • e0 + Real.sin θ • e1) j‖ ^ 2 = 1 := by
            have hterm : ∀ j : Fin P.dim,
                ‖(Real.cos θ • e0 + Real.sin θ • e1) j‖ ^ 2 =
                  (if j = i0 then Real.cos θ ^ 2 else 0) +
                    (if j = i1 then Real.sin θ ^ 2 else 0) := by
              intro j
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1,
                EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
              by_cases hj0 : j = i0
              · subst hj0
                have hne : i0 ≠ i1 := hi01
                simp [hne]
              · by_cases hj1 : j = i1
                · subst hj1
                  simp [hj0]
                · simp [hj0, hj1]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact Real.cos_sq_add_sin_sq θ
          rw [hsum, Real.sqrt_one]
        rw [hunit, mul_one]
      have hcirc_mem : ∀ θ, circ θ ∈ φ.target := fun θ =>
        hball (by rw [Metric.mem_ball, hcirc_dist]; linarith)
      have hcirc_ne : ∀ θ, circ θ ≠ φ p0 := fun θ heq => by
        have := hcirc_dist θ
        rw [heq, dist_self] at this
        linarith
      have hcirc_per : circ (2 * Real.pi) = circ 0 := by
        simp [circ, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
      have hcirc_inj : Set.InjOn circ (Set.Ico 0 (2 * Real.pi)) := fun a ha b hb hab => by
        apply cos_sin_injOn_Ico ha hb
        have h0 := congrArg (fun v => v i0) hab
        have h1 := congrArg (fun v => v i1) hab
        rw [hcirc_apply, hcirc_apply] at h0 h1
        have hne10 : i1 ≠ i0 := hi01.symm
        simp only [ite_true, hi01, hne10, ite_false, add_zero, zero_add] at h0 h1
        have hcos : Real.cos a = Real.cos b := by nlinarith
        have hsin : Real.sin a = Real.sin b := by nlinarith
        exact Prod.ext hcos hsin
      let γ : ℝ → P.carrier := fun θ => φ.symm (circ θ)
      have hγ_cont : Continuous γ :=
        φ.continuousOn_symm.comp_continuous hcirc_cont hcirc_mem
      have hγ_src : ∀ θ, γ θ ∈ φ.source := fun θ => φ.map_target (hcirc_mem θ)
      have hγ_ne : ∀ θ, γ θ ≠ p0 := fun θ heq => by
        apply hcirc_ne θ
        calc circ θ = φ (φ.symm (circ θ)) := (φ.right_inv (hcirc_mem θ)).symm
          _ = φ p0 := congrArg φ heq
      have hγ_inj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := fun a ha b hb hab =>
        hcirc_inj ha hb (by
          calc circ a = φ (γ a) := (φ.right_inv (hcirc_mem a)).symm
            _ = φ (γ b) := congrArg φ hab
            _ = circ b := φ.right_inv (hcirc_mem b))
      let fx : ℝ → ℝ := fun θ => h.toFun (γ θ) 0
      let fy : ℝ → ℝ := fun θ => h.toFun (γ θ) 1
      have hfx_cont : Continuous fx :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (h.contMDiff.continuous.comp hγ_cont)
      have hfy_cont : Continuous fy :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (h.contMDiff.continuous.comp hγ_cont)
      have hne_both : ∀ θ, fx θ ≠ 0 ∨ fy θ ≠ 0 := fun θ => by
        by_contra hboth
        push Not at hboth
        apply hγ_ne θ
        apply hinj
        ext j
        fin_cases j
        · simpa [fx, hp0_h, mkVec2_apply_zero] using hboth.1
        · simpa [fy, hp0_h, mkVec2_apply_one] using hboth.2
      let U : Set ℝ := { θ | fx θ ≠ 0 }
      let V : Set ℝ := { θ | fy θ ≠ 0 }
      have hU_open : IsOpen U := isOpen_ne.preimage hfx_cont
      have hV_open : IsOpen V := isOpen_ne.preimage hfy_cont
      have hdisj : Disjoint U V := Set.disjoint_left.mpr fun θ hθU hθV =>
        mul_ne_zero hθU hθV (hmem (γ θ))
      have hcov : Set.Icc 0 (2 * Real.pi) ⊆ U ∪ V := fun θ _ => hne_both θ
      have hconn : _root_.IsPreconnected (Set.Icc 0 (2 * Real.pi)) := isPreconnected_Icc
      have hsub : Set.Icc 0 (2 * Real.pi) ⊆ U ∨ Set.Icc 0 (2 * Real.pi) ⊆ V := by
        by_cases hneV : (Set.Icc 0 (2 * Real.pi) ∩ V).Nonempty
        · by_cases hneU : (Set.Icc 0 (2 * Real.pi) ∩ U).Nonempty
          · obtain ⟨θ, _, hθU, hθV⟩ := hconn U V hU_open hV_open hcov hneU hneV
            exact (Set.disjoint_left.mp hdisj hθU hθV).elim
          · right
            intro θ hθ
            exact (hcov hθ).resolve_left fun hθU => hneU ⟨θ, hθ, hθU⟩
        · left
          intro θ hθ
          exact (hcov hθ).resolve_right fun hθV => hneV ⟨θ, hθ, hθV⟩
      rcases hsub with hsubU | hsubV
      · have hfy_zero : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), fy θ = 0 := fun θ hθ =>
          (mul_eq_zero.mp (hmem (γ θ))).resolve_left (hsubU hθ)
        refine no_inj_circle_to_real hfx_cont.continuousOn ?_ ?_
        · simp [fx, γ, hcirc_per]
        · intro a ha b hb hab
          apply hγ_inj ha hb
          apply hinj
          ext j
          fin_cases j
          · exact hab
          · exact (hfy_zero a ⟨ha.1, le_of_lt ha.2⟩).trans (hfy_zero b ⟨hb.1, le_of_lt hb.2⟩).symm
      · have hfx_zero : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), fx θ = 0 := fun θ hθ =>
          (mul_eq_zero.mp (hmem (γ θ))).resolve_right (hsubV hθ)
        refine no_inj_circle_to_real hfy_cont.continuousOn ?_ ?_
        · simp [fy, γ, hcirc_per]
        · intro a ha b hb hab
          apply hγ_inj ha hb
          apply hinj
          ext j
          fin_cases j
          · exact (hfx_zero a ⟨ha.1, le_of_lt ha.2⟩).trans (hfx_zero b ⟨hb.1, le_of_lt hb.2⟩).symm
          · exact hab

private lemma not_isRepresentable_comp : ¬ IsRepresentable (𝟙 D_stack.obj ≫ F_hom) := by
  intro hrep
  obtain ⟨P, p1, p2, γ, hpb⟩ := hrep planeMan q_hom
  obtain ⟨h, hinj, hmem, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := pullback_yields_cross_bijection p1 p2 γ hpb
  exact no_manifold_cross h hinj hmem k1 hk1 k2 hk2

private noncomputable def idD : D_stack.obj ⟶ D_stack.obj := 𝟙 D_stack.obj

private noncomputable def reflIdDF : idD ≫ F_hom ≅ idD ≫ F_hom := Iso.refl _

private lemma idD_isDiag :
    IsDiagonal F_hom idD idD reflIdDF idD :=
  isDiagonal_counterexample

private lemma idD_isRep : IsRepresentable idD :=
  isRepresentable_id_D

private lemma not_isRep_idD_F : ¬ IsRepresentable (idD ≫ F_hom) :=
  not_isRepresentable_comp

end Mo316494Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316494.main) := by
  intro hmain
  exact Mo316494Disproof.not_isRep_idD_F
    (hmain
      Mo316494Disproof.D_stack
      Mo316494Disproof.C_stack
      Mo316494Disproof.F_hom
      Mo316494Disproof.D_stack
      Mo316494Disproof.idD
      Mo316494Disproof.idD
      Mo316494Disproof.reflIdDF
      Mo316494Disproof.idD
      Mo316494Disproof.idD_isDiag
      Mo316494Disproof.idD_isRep
      Mo316494Disproof.ptMan
      Mo316494Disproof.idD
      Mo316494Disproof.idD_isRep)
