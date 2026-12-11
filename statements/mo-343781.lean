import Mathlib

/-!
# MathOverflow 343781: Composition of prolongations of `Γ`-spaces

Source: https://mathoverflow.net/questions/343781

Following the standard setting of `Γ`-space theory (Segal, Bousfield–Friedlander, Lydakis),
`Top_*` denotes the convenient category `kTop_*` of compactly generated pointed topological spaces
(`CompactlyGeneratedSpace`, whose topology is coinduced by continuous maps from compact Hausdorff
spaces). Finite products and powers carry the compactly generated (`k`-ified) product topology
`kTop`, while smash products, countable wedges, and the prolongation coend carry the quotient and
coproduct topologies (which remain compactly generated).

In line with Segal's convention, `Γ`-spaces `S, T : Γᵒᵖ → kTop_*` are assumed reduced
(`Subsingleton (obj 0)`). The statement asserts that for any two reduced `Γ`-spaces `S` and `T`,
the composite prolongation `T̂ ∘ Ŝ` is naturally pointed-homeomorphic on all of `kTop_*` to the
prolongation `R̂` of the composite `Γ`-space `R : r₊ ↦ T̂(S(r₊))` (`prolongGamma T S`).
-/

namespace OMA.S_mo_343781

/-- The compactly generated refinement (`k`-ification) of a topology on `α : Type`. -/
abbrev kTop (α : Type) (t : TopologicalSpace α) : TopologicalSpace α :=
  @TopologicalSpace.compactlyGenerated.{0} α t

/-- A compactly generated pointed topological space (an object of `kTop_*`). -/
structure PointedTop where
  carrier : Type
  top : TopologicalSpace carrier
  cg : @CompactlyGeneratedSpace carrier top
  pt : carrier

instance : CoeSort PointedTop Type := ⟨PointedTop.carrier⟩
instance (X : PointedTop) : TopologicalSpace X := X.top
instance (X : PointedTop) : CompactlyGeneratedSpace X := X.cg

private def contComp {X : Type*} {Y : Type*} {Z : Type*}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {tZ : TopologicalSpace Z} {g : Y → Z} {f : X → Y}
    (hg : @Continuous Y Z tY tZ g) (hf : @Continuous X Y tX tY f) :
    @Continuous X Z tX tZ (g ∘ f) :=
  ⟨fun s hs => hf.1 _ (hg.1 s hs)⟩

private def contProdMk {X : Type*} {Y : Type*} {Z : Type*}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {tZ : TopologicalSpace Z} {f : X → Y} {g : X → Z}
    (hf : @Continuous X Y tX tY f) (hg : @Continuous X Z tX tZ g) :
    @Continuous X (Y × Z) tX (@instTopologicalSpaceProd Y Z tY tZ) (fun x => (f x, g x)) :=
  hf.prodMk hg

/-- `k`-ification is functorial on continuous maps. -/
def kTopContinuous {α β : Type} {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {f : α → β} (hf : @Continuous α β tα tβ f) :
    @Continuous α β (kTop α tα) (kTop β tβ) f :=
  let Iα := (S : CompHaus.{0}) × @ContinuousMap S α inferInstance tα
  let evα : (Σ i : Iα, i.fst) → α := fun p => p.1.2 p.2
  let Iβ := (S : CompHaus.{0}) × @ContinuousMap S β inferInstance tβ
  let evβ : (Σ i : Iβ, i.fst) → β := fun p => p.1.2 p.2
  (@continuous_coinduced_dom _ α β evα f inferInstance
    (TopologicalSpace.coinduced evβ inferInstance)).mpr
    ((@continuous_sigma_iff β Iα (fun i => i.fst) (fun _ => inferInstance)
      (TopologicalSpace.coinduced evβ inferInstance) (f ∘ evα)).mpr fun ⟨S, g⟩ =>
      let g' : @ContinuousMap S β inferInstance tβ :=
        @ContinuousMap.mk S β inferInstance tβ (f ∘ g) (contComp hf g.2)
      contComp (g := evβ) (f := @Sigma.mk Iβ (fun i => i.fst) ⟨S, g'⟩)
        (@continuous_coinduced_rng _ β evβ inferInstance)
        (@continuous_sigmaMk Iβ (fun i => i.fst) (fun _ => inferInstance) (⟨S, g'⟩ : Iβ)))

/-- The `k`-ification of any topology is compactly generated. -/
def kTopCG (α : Type) (t : TopologicalSpace α) : @CompactlyGeneratedSpace α (kTop α t) :=
  let Iα := (S : CompHaus.{0}) × @ContinuousMap S α inferInstance t
  let evα : (Σ i : Iα, i.fst) → α := fun p => p.1.2 p.2
  let tnew : TopologicalSpace α := kTop α t
  let Iα' := (S : CompHaus.{0}) × @ContinuousMap S α inferInstance tnew
  let evα' : (Σ i : Iα', i.fst) → α := fun p => p.1.2 p.2
  @UCompactlyGeneratedSpace.mk α tnew
    ((@continuous_id_iff_le α tnew (TopologicalSpace.coinduced evα' inferInstance)).mp
      ((@continuous_coinduced_dom _ α α evα _root_.id inferInstance
        (TopologicalSpace.coinduced evα' inferInstance)).mpr
        ((@continuous_sigma_iff α Iα (fun i => i.fst) (fun _ => inferInstance)
          (TopologicalSpace.coinduced evα' inferInstance) evα).mpr fun ⟨S, g⟩ =>
          let hg' : @Continuous S α inferInstance tnew g :=
            contComp (g := evα) (f := @Sigma.mk Iα (fun i => i.fst) ⟨S, g⟩)
              (@continuous_coinduced_rng _ α evα inferInstance)
              (@continuous_sigmaMk Iα (fun i => i.fst) (fun _ => inferInstance) (⟨S, g⟩ : Iα))
          let g' : @ContinuousMap S α inferInstance tnew :=
            @ContinuousMap.mk S α inferInstance tnew g hg'
          contComp (g := evα') (f := @Sigma.mk Iα' (fun i => i.fst) ⟨S, g'⟩)
            (@continuous_coinduced_rng _ α evα' inferInstance)
            (@continuous_sigmaMk Iα' (fun i => i.fst) (fun _ => inferInstance) (⟨S, g'⟩ : Iα')))))

/-- The categorical product `A ×_k B` in `kTop_*`. -/
def kProd (A B : PointedTop) : PointedTop where
  carrier := A × B
  top := kTop (A × B) (@instTopologicalSpaceProd A B A.top B.top)
  cg := kTopCG (A × B) (@instTopologicalSpaceProd A B A.top B.top)
  pt := (A.pt, B.pt)

/-- A basepoint-preserving continuous map between objects of `kTop_*`. -/
structure PointedContMap (X Y : PointedTop) where
  toFun : X → Y
  continuous_toFun : Continuous toFun
  map_pt : toFun X.pt = Y.pt

/-- A basepoint-preserving homeomorphism between objects of `kTop_*`. -/
structure PointedHomeo (X Y : PointedTop) where
  toHomeomorph : X ≃ₜ Y
  map_pt : toHomeomorph X.pt = Y.pt

/-- Morphisms in `Γᵒᵖ`: based maps `r₊ → s₊` between finite based sets `Option (Fin r)`. -/
structure GammaHom (r s : ℕ) where
  toFun : Option (Fin r) → Option (Fin s)
  map_none : toFun none = none

/-- Identity morphism in `Γᵒᵖ`. -/
def GammaHom.id (r : ℕ) : GammaHom r r :=
  ⟨_root_.id, rfl⟩

/-- Composition of morphisms in `Γᵒᵖ`. -/
def GammaHom.comp {r s t : ℕ} (g : GammaHom s t) (f : GammaHom r s) : GammaHom r t :=
  ⟨g.toFun ∘ f.toFun, Eq.trans (congrArg g.toFun f.map_none) g.map_none⟩

/-- A reduced `Γ`-space `T : Γᵒᵖ → kTop_*`. -/
structure GammaSpace where
  obj : ℕ → PointedTop
  map : ∀ {r s : ℕ}, GammaHom r s → PointedContMap (obj r) (obj s)
  map_id : ∀ (r : ℕ) (a : obj r), (map (GammaHom.id r)).toFun a = a
  map_comp : ∀ {r s t : ℕ} (g : GammaHom s t) (f : GammaHom r s) (a : obj r),
    (map (g.comp f)).toFun a = (map g).toFun ((map f).toFun a)
  reduced : Subsingleton (obj 0)

/-- The finite power `X^{r₊} ≅ X^r` in `kTop_*` with the compactly generated product topology. -/
def powSpace (X : PointedTop) (r : ℕ) : PointedTop where
  carrier := Fin r → X
  top := kTop (Fin r → X) (@Pi.topologicalSpace (Fin r) (fun _ => X) (fun _ => X.top))
  cg := kTopCG (Fin r → X) (@Pi.topologicalSpace (Fin r) (fun _ => X) (fun _ => X.top))
  pt := fun _ => X.pt

/-- Contravariant action of `f : r₊ → s₊` on `X^{s₊} → X^{r₊}` by precomposition. -/
def powPullback (X : PointedTop) {r s : ℕ} (f : GammaHom r s)
    (x : Fin s → X) : Fin r → X :=
  fun i =>
    match f.toFun (some i) with
    | none => X.pt
    | some j => x j

/-- Basepoint predicate on `A × B` for the smash product `A ∧ B`. -/
def IsBasePair (A B : PointedTop) (p : A × B) : Prop :=
  p.1 = A.pt ∨ p.2 = B.pt

/-- Equivalence relation defining the smash product `A ∧ B`. -/
def SmashRel (A B : PointedTop) (p q : A × B) : Prop :=
  p = q ∨ (IsBasePair A B p ∧ IsBasePair A B q)

/-- The smash product `A ∧ B = (A ×_k B) / (A ∨ B)` in `kTop_*`. -/
def smash (A B : PointedTop) : PointedTop where
  carrier := Quot (SmashRel A B)
  top := TopologicalSpace.coinduced (Quot.mk (SmashRel A B)) (kProd A B).top
  cg := @uCompactlyGeneratedSpace_of_coinduced.{0} (A × B) (Quot (SmashRel A B))
    (kProd A B).top (TopologicalSpace.coinduced (Quot.mk (SmashRel A B)) (kProd A B).top)
    (kProd A B).cg (Quot.mk (SmashRel A B))
    (continuous_coinduced_rng (f := Quot.mk (SmashRel A B)) (t := (kProd A B).top)) rfl
  pt := Quot.mk (SmashRel A B) (A.pt, B.pt)

/-- Canonical quotient map `A → B → A ∧ B`. -/
def smashMk (A B : PointedTop) (a : A) (b : B) : smash A B :=
  Quot.mk (SmashRel A B) (a, b)

/-- Equivalence relation defining the countable wedge sum `⋁_{r ≥ 0} F r`. -/
def WedgeRel (F : ℕ → PointedTop) (p q : Σ r : ℕ, F r) : Prop :=
  p = q ∨ (p.2 = (F p.1).pt ∧ q.2 = (F q.1).pt)

/-- The countable wedge sum `⋁_{r ≥ 0} F r` in `kTop_*`. -/
def wedge (F : ℕ → PointedTop) : PointedTop where
  carrier := Quot (WedgeRel F)
  top := TopologicalSpace.coinduced (Quot.mk (WedgeRel F)) inferInstance
  cg := @uCompactlyGeneratedSpace_of_coinduced.{0} (Σ r : ℕ, F r) (Quot (WedgeRel F))
    inferInstance (TopologicalSpace.coinduced (Quot.mk (WedgeRel F)) inferInstance)
    inferInstance (Quot.mk (WedgeRel F))
    (continuous_coinduced_rng (f := Quot.mk (WedgeRel F))) rfl
  pt := Quot.mk (WedgeRel F) ⟨0, (F 0).pt⟩

/-- Canonical inclusion of the `r`-th summand into `⋁_{r ≥ 0} F r`. -/
def wedgeMk (F : ℕ → PointedTop) (r : ℕ) (z : F r) : wedge F :=
  Quot.mk (WedgeRel F) ⟨r, z⟩

/-- The coend generating relation `(f_* a, x) ~ (a, f^* x)` on `⋁_{r ≥ 0} T(r₊) ∧ X^{r₊}`. -/
def ProlongStep (T : GammaSpace) (X : PointedTop)
    (u v : wedge (fun r => smash (T.obj r) (powSpace X r))) : Prop :=
  ∃ (r s : ℕ) (f : GammaHom r s) (a : T.obj r) (x : Fin s → X),
    u = wedgeMk (fun n => smash (T.obj n) (powSpace X n)) s
      (smashMk (T.obj s) (powSpace X s) ((T.map f).toFun a) x) ∧
    v = wedgeMk (fun n => smash (T.obj n) (powSpace X n)) r
      (smashMk (T.obj r) (powSpace X r) a (powPullback X f x))

/-- The prolongation `T̂(X) = (⋁_{r ≥ 0} T(r₊) ∧ X^{r₊}) / ~` in `kTop_*`. -/
def prolong (T : GammaSpace) (X : PointedTop) : PointedTop where
  carrier := Quot (ProlongStep T X)
  top := TopologicalSpace.coinduced (Quot.mk (ProlongStep T X)) inferInstance
  cg := @uCompactlyGeneratedSpace_of_coinduced.{0}
    (wedge (fun r => smash (T.obj r) (powSpace X r))) (Quot (ProlongStep T X))
    inferInstance (TopologicalSpace.coinduced (Quot.mk (ProlongStep T X)) inferInstance)
    (wedge (fun r => smash (T.obj r) (powSpace X r))).cg
    (Quot.mk (ProlongStep T X))
    (continuous_coinduced_rng (f := Quot.mk (ProlongStep T X))) rfl
  pt := Quot.mk (ProlongStep T X)
    (wedgeMk (fun n => smash (T.obj n) (powSpace X n)) 0
      (smashMk (T.obj 0) (powSpace X 0) (T.obj 0).pt Fin.elim0))

/-- Canonical quotient map `(r, a, x) ↦ [a, x] ∈ T̂(X)`. -/
def prolongMk (T : GammaSpace) (X : PointedTop) (r : ℕ)
    (a : T.obj r) (x : Fin r → X) : prolong T X :=
  Quot.mk (ProlongStep T X)
    (wedgeMk (fun n => smash (T.obj n) (powSpace X n)) r
      (smashMk (T.obj r) (powSpace X r) a x))

/-- Action of a pointed map `h : X → Y` on the `r`-th smash summand. -/
def prolongSmashMap (T : GammaSpace) {X Y : PointedTop}
    (h : X → Y) (hpt : h X.pt = Y.pt) (r : ℕ) :
    smash (T.obj r) (powSpace X r) → smash (T.obj r) (powSpace Y r) :=
  Quot.lift
    (fun p => smashMk (T.obj r) (powSpace Y r) p.1 (fun i => h (p.2 i)))
    (fun _ _ hpq =>
      Or.elim hpq
        (fun heq => congrArg
          (fun z : (T.obj r) × (powSpace X r) =>
            smashMk (T.obj r) (powSpace Y r) z.1 (fun i => h (z.2 i))) heq)
        (fun hbase =>
          Quot.sound (Or.inr
            ⟨Or.elim hbase.1 Or.inl
              (fun h2 => Or.inr (funext (fun i => Eq.trans (congrArg h (congrFun h2 i)) hpt))),
             Or.elim hbase.2 Or.inl
              (fun h2 => Or.inr (funext (fun i => Eq.trans (congrArg h (congrFun h2 i)) hpt)))⟩)))

/-- Action of a pointed map `h : X → Y` on the wedge `⋁_{r ≥ 0} T(r₊) ∧ X^{r₊}`. -/
def prolongWedgeMap (T : GammaSpace) {X Y : PointedTop}
    (h : X → Y) (hpt : h X.pt = Y.pt) :
    wedge (fun r => smash (T.obj r) (powSpace X r)) →
    wedge (fun r => smash (T.obj r) (powSpace Y r)) :=
  Quot.lift
    (fun p => wedgeMk (fun n => smash (T.obj n) (powSpace Y n)) p.1
      (prolongSmashMap T h hpt p.1 p.2))
    (fun p q hpq =>
      Or.elim hpq
        (fun heq => congrArg
          (fun z : Σ r : ℕ, smash (T.obj r) (powSpace X r) =>
            wedgeMk (fun n => smash (T.obj n) (powSpace Y n)) z.1
              (prolongSmashMap T h hpt z.1 z.2)) heq)
        (fun hbase =>
          Quot.sound (Or.inr
            ⟨Eq.trans
              (congrArg (prolongSmashMap T h hpt p.1) hbase.1)
              (Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)),
             Eq.trans
              (congrArg (prolongSmashMap T h hpt q.1) hbase.2)
              (Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))⟩)))

/-- Underlying functorial action of `T̂` on a pointed map `h : X → Y`. -/
def prolongMapFun (T : GammaSpace) {X Y : PointedTop}
    (h : X → Y) (hpt : h X.pt = Y.pt) : prolong T X → prolong T Y :=
  Quot.lift
    (fun u => Quot.mk (ProlongStep T Y) (prolongWedgeMap T h hpt u))
    (fun _ _ huv =>
      Exists.elim huv (fun r hr =>
        Exists.elim hr (fun s hs =>
          Exists.elim hs (fun f hf =>
            Exists.elim hf (fun a ha =>
              Exists.elim ha (fun x hx =>
                Eq.trans (congrArg (fun z => Quot.mk (ProlongStep T Y)
                  (prolongWedgeMap T h hpt z)) hx.1)
                  (Eq.trans
                    (Quot.sound ⟨r, s, f, a, (fun j => h (x j)), rfl,
                      congrArg (wedgeMk (fun n => smash (T.obj n) (powSpace Y n)) r)
                        (congrArg (smashMk (T.obj r) (powSpace Y r) a)
                          (funext (fun i =>
                            Option.casesOn
                              (motive := fun o =>
                                h (match o with | none => X.pt | some j => x j) =
                                  match o with | none => Y.pt | some j => h (x j))
                              (f.toFun (some i)) hpt (fun _ => rfl))))⟩)
                    (Eq.symm (congrArg (fun z => Quot.mk (ProlongStep T Y)
                      (prolongWedgeMap T h hpt z)) hx.2)))))))))

/-- Basepoint preservation of `prolongMapFun`. -/
def prolongMapPt (T : GammaSpace) {X Y : PointedTop}
    (h : X → Y) (hpt : h X.pt = Y.pt) :
    prolongMapFun T h hpt (prolong T X).pt = (prolong T Y).pt :=
  congrArg (prolongMk T Y 0 (T.obj 0).pt) (funext (fun i => Fin.elim0 i))

/-- Continuity of `prolongMapFun`. -/
def prolongMapCont (T : GammaSpace) {X Y : PointedTop} (h : PointedContMap X Y) :
    Continuous (prolongMapFun T h.toFun h.map_pt) :=
  let F (r : ℕ) := smash (T.obj r) (powSpace X r)
  let G (r : ℕ) := smash (T.obj r) (powSpace Y r)
  let hsmash (r : ℕ) : Continuous (prolongSmashMap T h.toFun h.map_pt r) :=
    let tPiX := @Pi.topologicalSpace (Fin r) (fun _ => X) (fun _ => X.top)
    let tPiY := @Pi.topologicalSpace (Fin r) (fun _ => Y) (fun _ => Y.top)
    let hpow0 : @Continuous (Fin r → X) (Fin r → Y) tPiX tPiY (fun x i => h.toFun (x i)) :=
      (@continuous_pi_iff (Fin r → X) (Fin r) (fun _ => Y) tPiX (fun _ => Y.top)
        (fun x i => h.toFun (x i))).mpr fun i =>
        contComp h.continuous_toFun (@continuous_apply (Fin r) (fun _ => X) (fun _ => X.top) i)
    let hpow : @Continuous (Fin r → X) (Fin r → Y) (powSpace X r).top (powSpace Y r).top
        (fun x i => h.toFun (x i)) :=
      @kTopContinuous (Fin r → X) (Fin r → Y) tPiX tPiY _ hpow0
    let tProdX := @instTopologicalSpaceProd (T.obj r) (Fin r → X)
      (T.obj r).top (powSpace X r).top
    let tProdY := @instTopologicalSpaceProd (T.obj r) (Fin r → Y)
      (T.obj r).top (powSpace Y r).top
    let h1 : @Continuous ((T.obj r) × (Fin r → X)) (T.obj r) tProdX (T.obj r).top Prod.fst :=
      @continuous_fst (T.obj r) (Fin r → X) (T.obj r).top (powSpace X r).top
    let h2 : @Continuous ((T.obj r) × (Fin r → X)) (Fin r → Y) tProdX (powSpace Y r).top
        (fun p i => h.toFun (p.2 i)) :=
      contComp hpow (@continuous_snd (T.obj r) (Fin r → X) (T.obj r).top (powSpace X r).top)
    let hpair : @Continuous ((T.obj r) × (Fin r → X)) ((T.obj r) × (Fin r → Y))
        (kProd (T.obj r) (powSpace X r)).top (kProd (T.obj r) (powSpace Y r)).top
        (fun p => (p.1, fun i => h.toFun (p.2 i))) :=
      @kTopContinuous _ _ tProdX tProdY _ (contProdMk h1 h2)
    (@continuous_coinduced_dom _ _ _ (Quot.mk (SmashRel (T.obj r) (powSpace X r)))
      (prolongSmashMap T h.toFun h.map_pt r) (kProd (T.obj r) (powSpace X r)).top (G r).top).mpr
      (contComp (g := Quot.mk (SmashRel (T.obj r) (powSpace Y r)))
        (f := fun p : (T.obj r) × (Fin r → X) => (p.1, fun i => h.toFun (p.2 i)))
        (@continuous_coinduced_rng _ _ (Quot.mk (SmashRel (T.obj r) (powSpace Y r)))
          (kProd (T.obj r) (powSpace Y r)).top) hpair)
  let hwedge : Continuous (prolongWedgeMap T h.toFun h.map_pt) :=
    (@continuous_coinduced_dom _ _ _ (Quot.mk (WedgeRel F))
      (prolongWedgeMap T h.toFun h.map_pt) inferInstance (wedge G).top).mpr
      ((@continuous_sigma_iff (wedge G) ℕ (fun r => F r) (fun r => (F r).top) (wedge G).top
        (fun p => wedgeMk G p.1 (prolongSmashMap T h.toFun h.map_pt p.1 p.2))).mpr fun r =>
        contComp (g := Quot.mk (WedgeRel G))
          (f := fun z => ⟨r, prolongSmashMap T h.toFun h.map_pt r z⟩)
          (@continuous_coinduced_rng _ _ (Quot.mk (WedgeRel G)) inferInstance)
          (contComp (g := @Sigma.mk ℕ (fun n => G n) r)
            (f := prolongSmashMap T h.toFun h.map_pt r)
            (@continuous_sigmaMk ℕ (fun n => G n) (fun n => (G n).top) r) (hsmash r)))
  (@continuous_coinduced_dom _ _ _ (Quot.mk (ProlongStep T X))
    (prolongMapFun T h.toFun h.map_pt) inferInstance (prolong T Y).top).mpr
    (contComp (g := Quot.mk (ProlongStep T Y)) (f := prolongWedgeMap T h.toFun h.map_pt)
      (@continuous_coinduced_rng _ _ (Quot.mk (ProlongStep T Y)) (wedge G).top) hwedge)

/-- Functorial action of `T̂` on a morphism `h : X → Y` in `kTop_*`. -/
def prolongMap (T : GammaSpace) {X Y : PointedTop} (h : PointedContMap X Y) :
    PointedContMap (prolong T X) (prolong T Y) where
  toFun := prolongMapFun T h.toFun h.map_pt
  continuous_toFun := prolongMapCont T h
  map_pt := prolongMapPt T h.toFun h.map_pt

/-- The composite `Γ`-space `r₊ ↦ T̂(S(r₊))`. -/
def prolongGamma (T S : GammaSpace) : GammaSpace where
  obj r := prolong T (S.obj r)
  map f := prolongMap T (S.map f)
  map_id r :=
    let F (n : ℕ) := smash (T.obj n) (powSpace (S.obj r) n)
    let h := (S.map (GammaHom.id r)).toFun
    let hp := (S.map (GammaHom.id r)).map_pt
    @Quot.ind _ (ProlongStep T (S.obj r))
      (fun w => prolongMapFun T h hp w = w)
      (@Quot.ind _ (WedgeRel F)
        (fun u => prolongMapFun T h hp (Quot.mk (ProlongStep T (S.obj r)) u) =
          Quot.mk (ProlongStep T (S.obj r)) u)
        (fun p =>
          @Quot.ind _ (SmashRel (T.obj p.1) (powSpace (S.obj r) p.1))
            (fun z => prolongMapFun T h hp
              (Quot.mk (ProlongStep T (S.obj r)) (wedgeMk F p.1 z)) =
              Quot.mk (ProlongStep T (S.obj r)) (wedgeMk F p.1 z))
            (fun pair =>
              congrArg (prolongMk T (S.obj r) p.1 pair.1)
                (funext fun i => S.map_id r (pair.2 i)))
            p.2))
  map_comp {r _ t} g f :=
    let Fr (n : ℕ) := smash (T.obj n) (powSpace (S.obj r) n)
    let hgf := (S.map (g.comp f)).toFun
    let hpgf := (S.map (g.comp f)).map_pt
    let hf := (S.map f).toFun
    let hpf := (S.map f).map_pt
    let hg := (S.map g).toFun
    let hpg := (S.map g).map_pt
    @Quot.ind _ (ProlongStep T (S.obj r))
      (fun w => prolongMapFun T hgf hpgf w =
        prolongMapFun T hg hpg (prolongMapFun T hf hpf w))
      (@Quot.ind _ (WedgeRel Fr)
        (fun u => prolongMapFun T hgf hpgf (Quot.mk (ProlongStep T (S.obj r)) u) =
          prolongMapFun T hg hpg (prolongMapFun T hf hpf
            (Quot.mk (ProlongStep T (S.obj r)) u)))
        (fun p =>
          @Quot.ind _ (SmashRel (T.obj p.1) (powSpace (S.obj r) p.1))
            (fun z => prolongMapFun T hgf hpgf
              (Quot.mk (ProlongStep T (S.obj r)) (wedgeMk Fr p.1 z)) =
              prolongMapFun T hg hpg (prolongMapFun T hf hpf
                (Quot.mk (ProlongStep T (S.obj r)) (wedgeMk Fr p.1 z))))
            (fun pair =>
              congrArg (prolongMk T (S.obj t) p.1 pair.1)
                (funext fun i => S.map_comp g f (pair.2 i)))
            p.2))
  reduced :=
    let F0 (n : ℕ) := smash (T.obj n) (powSpace (S.obj 0) n)
    let ptPair : F0 0 := smashMk (T.obj 0) (powSpace (S.obj 0) 0) (T.obj 0).pt Fin.elim0
    let ptEq : ptPair = (F0 0).pt :=
      congrArg (smashMk (T.obj 0) (powSpace (S.obj 0) 0) (T.obj 0).pt)
        (funext fun i => Fin.elim0 i)
    let toPt : ∀ w : prolong T (S.obj 0), w = (prolong T (S.obj 0)).pt :=
      @Quot.ind _ (ProlongStep T (S.obj 0))
        (fun w => w = (prolong T (S.obj 0)).pt)
        (@Quot.ind _ (WedgeRel F0)
          (fun u => Quot.mk (ProlongStep T (S.obj 0)) u = (prolong T (S.obj 0)).pt)
          (fun p =>
            @Quot.ind _ (SmashRel (T.obj p.1) (powSpace (S.obj 0) p.1))
              (fun z => Quot.mk (ProlongStep T (S.obj 0)) (wedgeMk F0 p.1 z) =
                (prolong T (S.obj 0)).pt)
              (fun pair =>
                let smEq : smashMk (T.obj p.1) (powSpace (S.obj 0) p.1) pair.1 pair.2 =
                    (F0 p.1).pt :=
                  @Quot.sound _ (SmashRel (T.obj p.1) (powSpace (S.obj 0) p.1))
                    pair ((T.obj p.1).pt, fun _ => (S.obj 0).pt)
                    (Or.inr
                      ⟨Or.inr (funext fun i =>
                        @Subsingleton.elim _ S.reduced (pair.2 i) (S.obj 0).pt),
                       Or.inl rfl⟩)
                congrArg (Quot.mk (ProlongStep T (S.obj 0)))
                  (@Quot.sound _ (WedgeRel F0)
                    ⟨p.1, smashMk (T.obj p.1) (powSpace (S.obj 0) p.1) pair.1 pair.2⟩
                    ⟨0, ptPair⟩
                    (Or.inr ⟨smEq, ptEq⟩)))
              p.2))
    ⟨fun a b => Eq.trans (toPt a) (Eq.symm (toPt b))⟩

/-- MathOverflow 343781: for every pair of reduced `Γ`-spaces `S, T : Γᵒᵖ → kTop_*`, the composite
prolongation `T̂ ∘ Ŝ` is naturally pointed-homeomorphic on `kTop_*` to the prolongation of
`r₊ ↦ T̂(S(r₊))`. -/
theorem main :
    ∀ (S T : GammaSpace),
      ∃ η : ∀ X : PointedTop,
          PointedHomeo (prolong (prolongGamma T S) X) (prolong T (prolong S X)),
        ∀ {X Y : PointedTop} (h : PointedContMap X Y) (z : prolong (prolongGamma T S) X),
          (η Y).toHomeomorph (prolongMapFun (prolongGamma T S) h.toFun h.map_pt z) =
            prolongMapFun T (prolongMapFun S h.toFun h.map_pt)
              (prolongMapPt S h.toFun h.map_pt) ((η X).toHomeomorph z) := by
  sorry

end OMA.S_mo_343781
