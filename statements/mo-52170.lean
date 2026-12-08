import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.UnitInterval

/-!
# Problem mo-52170

Title: Joins and classifying spaces in the category of compactly generated spaces
Source: https://mathoverflow.net/questions/52170

In Milnor's *Construction of Universal Bundles, II*, `E_n G` is defined by repeated joins of a
topological group `G` with itself, equipped with the strong topology rather than the pushout
topology of `X × CY ← X × Y → CX × Y` in order to verify that the orbit map `E_n G → B_n G` is a
principal `G`-bundle. This file asks whether, when working in the category of weak Hausdorff
compactly generated spaces (`CGWH`), the repeated pushout join alone already makes the orbit map
`E_n G → B_n G` a locally trivial principal `G`-bundle (so the strong topology is not needed).
-/

namespace OMA.S_mo_52170

universe u

/-- A topological space is weak Hausdorff if every continuous map from a compact Hausdorff space
has closed image. -/
def WeakHausdorffSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (K : Type u) [TopologicalSpace K], CompactSpace K → T2Space K →
    ∀ f : K → X, Continuous f → IsClosed (Set.range f)

/-- A space belongs to `CGWH` if it is compactly generated and weak Hausdorff. -/
def IsCGWH (X : Type u) [TopologicalSpace X] : Prop :=
  CompactlyGeneratedSpace X ∧ WeakHausdorffSpace X

/-- The categorical product `X ×_k Y` in `CGWH`: the Cartesian product equipped with the
compactly generated refinement of the product topology. -/
structure CGProd (X Y : Type u) where
  fst : X
  snd : Y

/-- Underlying pair of a point in `CGProd X Y`. -/
def CGProd.toProd {X Y : Type u} (p : CGProd X Y) : X × Y :=
  (p.fst, p.snd)

instance instTopologicalSpaceCGProd (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace (CGProd X Y) :=
  TopologicalSpace.induced CGProd.toProd (TopologicalSpace.compactlyGenerated.{u} (X × Y))

/-- A group object in `CGWH`: a weak Hausdorff compactly generated space with a group structure
whose multiplication `G ×_k G → G` and inversion `G → G` are continuous (in particular, every
weak Hausdorff compactly generated topological group satisfies this). -/
def IsCGWHGroup (G : Type u) [TopologicalSpace G] [Group G] : Prop :=
  IsCGWH G ∧
    Continuous (fun p : CGProd G G => p.fst * p.snd) ∧
    Continuous (fun g : G => g⁻¹)

/-- Equivalence relation on `X ×_k I` collapsing `X × {1}` to the cone vertex. -/
def coneSetoid (X : Type u) : Setoid (CGProd X (ULift.{u} unitInterval)) where
  r p q := p = q ∨ (p.snd.down = 1 ∧ q.snd.down = 1)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
     fun h1 h2 =>
       h1.elim (fun e => e.symm ▸ h2) fun ⟨hp, hq⟩ =>
         h2.elim (fun e => e ▸ Or.inr ⟨hp, hq⟩) fun ⟨_, hr⟩ => Or.inr ⟨hp, hr⟩⟩

/-- The unreduced cone `CX` in `CGWH`, formed by collapsing `X × {1}` in `X ×_k I`. -/
def Cone (X : Type u) : Type u :=
  Quotient (coneSetoid X)

instance instTopologicalSpaceCone (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (Cone X) :=
  instTopologicalSpaceQuotient

/-- Base inclusion `X → CX`, sending `x` to the class of `(x, 0)`. -/
def coneBase {X : Type u} (x : X) : Cone X :=
  Quotient.mk (coneSetoid X) ⟨x, ULift.up 0⟩

/-- Generating relation for the pushout of `X ×_k CY ← X ×_k Y → CX ×_k Y` in `CGWH`. -/
def joinRel (X Y : Type u) (a b : CGProd X (Cone Y) ⊕ CGProd (Cone X) Y) : Prop :=
  ∃ (x : X) (y : Y),
    a = Sum.inl ⟨x, coneBase y⟩ ∧ b = Sum.inr ⟨coneBase x, y⟩

/-- The join `X * Y` in `CGWH`, with the pushout topology of
`X ×_k CY ← X ×_k Y → CX ×_k Y`. -/
def PushoutJoin (X Y : Type u) : Type u :=
  Quot (joinRel X Y)

instance instTopologicalSpacePushoutJoin (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace (PushoutJoin X Y) :=
  instTopologicalSpaceQuot

/-- Induced right action on `CE` fixing the cone coordinate. -/
def coneRightAct {E G : Type u} (act : E → G → E) (c : Cone E) (g : G) : Cone E :=
  Quotient.liftOn c
    (fun p => Quotient.mk (coneSetoid E) ⟨act p.fst g, p.snd⟩)
    fun _ _ h => Quotient.sound
      (h.elim (fun e => e ▸ Or.inl rfl) fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩)

/-- Induced diagonal right `G`-action on the pushout join `E * G`. -/
def joinRightAct {E G : Type u} [Group G]
    (act : E → G → E) (z : PushoutJoin E G) (g : G) : PushoutJoin E G :=
  Quot.lift
    (fun s =>
      match s with
      | Sum.inl p =>
          Quot.mk (joinRel E G) (Sum.inl ⟨act p.fst g, coneRightAct (· * ·) p.snd g⟩)
      | Sum.inr p =>
          Quot.mk (joinRel E G) (Sum.inr ⟨coneRightAct act p.fst g, p.snd * g⟩))
    (fun _ _ ⟨x, y, ha, hb⟩ =>
      ha.symm ▸ hb.symm ▸ Quot.sound ⟨act x g, y * g, rfl, rfl⟩)
    z

/-- The `n`-th Milnor space `E_n G` formed by repeated pushout joins of `G` with itself in `CGWH`
(`E_0 G = G` and `E_{n+1} G = (E_n G) * G`). -/
def IteratedJoin (G : Type u) : ℕ → Type u
  | 0 => G
  | n + 1 => PushoutJoin (IteratedJoin G n) G

instance instTopologicalSpaceIteratedJoin (G : Type u) [tG : TopologicalSpace G] :
    ∀ n : ℕ, TopologicalSpace (IteratedJoin G n)
  | 0 => tG
  | n + 1 =>
      letI : TopologicalSpace (IteratedJoin G n) := instTopologicalSpaceIteratedJoin G n
      instTopologicalSpacePushoutJoin (IteratedJoin G n) G

/-- Diagonal right `G`-action on `E_n G`. -/
def iteratedJoinAct (G : Type u) [Group G] :
    ∀ n : ℕ, IteratedJoin G n → G → IteratedJoin G n
  | 0 => fun (x g : G) => x * g
  | n + 1 => joinRightAct (iteratedJoinAct G n)

/-- Orbit relation of the diagonal right `G`-action on `E_n G`. -/
def orbitRel (G : Type u) [Group G] (n : ℕ) (x y : IteratedJoin G n) : Prop :=
  ∃ g : G, iteratedJoinAct G n x g = y

/-- The `n`-th classifying-space stage `B_n G = (E_n G) / G` with the quotient topology. -/
def ClassifyingStage (G : Type u) [Group G] (n : ℕ) : Type u :=
  Quot (orbitRel G n)

instance instTopologicalSpaceClassifyingStage (G : Type u) [TopologicalSpace G] [Group G]
    (n : ℕ) : TopologicalSpace (ClassifyingStage G n) :=
  instTopologicalSpaceQuot

/-- The orbit projection `E_n G → B_n G`. -/
def orbitMap (G : Type u) [Group G] (n : ℕ) :
    IteratedJoin G n → ClassifyingStage G n :=
  Quot.mk (orbitRel G n)

/-- A map `p : E → B` with right action `act : E → G → E` is a locally trivial principal
`G`-bundle in the category `CGWH`: `E` and `B` lie in `CGWH`, `act` is a free continuous right
action `E ×_k G → E`, `p` is the orbit quotient map, and every `b : B` has an open neighborhood
`U` with a right `G`-equivariant homeomorphism `p ⁻¹' U ≃ₜ U ×_k G` over `U`. -/
def IsCGWHPrincipalBundle {G E B : Type u} [TopologicalSpace G] [Group G]
    [TopologicalSpace E] [TopologicalSpace B] (act : E → G → E) (p : E → B) : Prop :=
  IsCGWH E ∧ IsCGWH B ∧
    (∀ x : E, act x 1 = x) ∧
    (∀ (x : E) (g h : G), act (act x g) h = act x (g * h)) ∧
    (∀ (x : E) (g : G), act x g = x → g = 1) ∧
    Continuous (fun q : CGProd E G => act q.fst q.snd) ∧
    Topology.IsQuotientMap p ∧
    (∀ x y : E, p x = p y ↔ ∃ g : G, act x g = y) ∧
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ φ : p ⁻¹' U ≃ₜ CGProd U G,
        (∀ x : p ⁻¹' U, ((φ x).fst : B) = p x.1) ∧
        ∀ (x : p ⁻¹' U) (g : G) (hxg : act x.1 g ∈ p ⁻¹' U),
          φ ⟨act x.1 g, hxg⟩ = ⟨(φ x).fst, (φ x).snd * g⟩

/-- In the category of weak Hausdorff compactly generated spaces, the strong topology on the join
is not needed to make `E_n G → B_n G` a bundle: for every group `G` in `CGWH` and every `n : ℕ`,
the orbit map of the repeated pushout join `E_n G` is a locally trivial principal `G`-bundle in
`CGWH`. -/
theorem main :
    ∀ (G : Type u) [TopologicalSpace G] [Group G],
      IsCGWHGroup G →
      ∀ n : ℕ, IsCGWHPrincipalBundle (iteratedJoinAct G n) (orbitMap G n) := by
  sorry

end OMA.S_mo_52170
