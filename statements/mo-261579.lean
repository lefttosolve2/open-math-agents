import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Definition of homotopy limit of bisimplicial sets

Source: https://mathoverflow.net/questions/261579

For a small diagram `X : I ⥤ S` of simplicial sets, Goerss and Jardine (Simplicial Homotopy
Theory, pp. 400-401) form the cosimplicial replacement `T^• X` in `S^I` with
`(T^n X)(j) = ∏_{j → i_0 → ⋯ → i_n} X(i_n)`, take a pointwise fibrant replacement `Y` of `X`, and
define `holim_I X = Tot (lim_I T^• Y)`, where `Tot(Z)` is the equalizer of the cosimplicial action
and restriction maps `∏_n Hom(Δ^n, Z^n) ⇉ ∏_{φ : [n] → [m]} Hom(Δ^n, Z^m)` built from the internal
hom `Hom(-, -)` of `S` (noting the standard source index `Δ^n` in the equalizer target).

Replacing `S` by the category `Bisimp` of bisimplicial sets and `Δ^n` by the representable
bisimplex `Δ^{n, n}`, the question asks whether `Tot (lim_I T^• Y)` gives the homotopy limit of a
small diagram `X : I ⥤ Bisimp` with respect to pointwise weak equivalences, where `f : X ⟶ Y` is a
weak equivalence if `X_k ⟶ Y_k` (with `X_k = X(k, *)`) is a weak equivalence of simplicial sets
for every `k`.
-/

namespace OMA.S_mo_261579

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u

/-- The map on `π₀` induced by a continuous map `g : C(X, Y)`. -/
def piZeroMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quot.map g fun _ _ h => h.map g.continuous

/-- The map on based `n`-loops induced by a continuous map `g : C(X, Y)`. -/
def genLoopMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) (n : ℕ)
    (x : X) : GenLoop (Fin n) X x → GenLoop (Fin n) Y (g x) :=
  fun p => ⟨g.comp p.1, fun y hy => congrArg g (p.2 y hy)⟩

/-- The map on `π_n(X, x) → π_n(Y, g x)` induced by a continuous map `g : C(X, Y)`. -/
def piGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) (n : ℕ)
    (x : X) : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (g x) :=
  Quot.map (genLoopMap g n x) fun _ _ h => h.elim fun H => ⟨H.compContinuousMap g⟩

/-- A morphism of simplicial sets is a weak equivalence if its geometric realization induces a
bijection on `π₀` and on `π_n(-, x)` for all `n ≥ 1` and all basepoints `x`. -/
def SSetWeakEquiv {K L : SSet.{u}} (f : K ⟶ L) : Prop :=
  Function.Bijective (piZeroMap (SSet.toTop.map f).hom) ∧
    ∀ (n : ℕ) (x : SSet.toTop.obj K),
      Function.Bijective (piGroupMap (SSet.toTop.map f).hom (n + 1) x)

/-- Two simplicial sets are weakly equivalent if they are connected by a zig-zag of simplicial weak
equivalences. -/
def SSetWeakEquivZigZag (K L : SSet.{u}) : Prop :=
  Relation.EqvGen (fun A B : SSet.{u} => ∃ f : A ⟶ B, SSetWeakEquiv f) K L

/-- The category of bisimplicial sets `(Δ × Δ)ᵒᵖ ⥤ Type u`. -/
abbrev Bisimp : Type (u + 1) :=
  (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u

/-- The functor `Δᵒᵖ ⥤ (Δ × Δ)ᵒᵖ` inserting fixed first index `k`. -/
def sliceIncl (k : SimplexCategory) : SimplexCategoryᵒᵖ ⥤ (SimplexCategory × SimplexCategory)ᵒᵖ
    where
  obj q := op (k, unop q)
  map α := op (𝟙 k, α.unop)
  map_id _ := rfl
  map_comp α β := congrArg (fun f : k ⟶ k => op (f, β.unop ≫ α.unop))
    (Category.comp_id (𝟙 k)).symm

/-- The functor `X ↦ X_k = X(k, *)` evaluating a bisimplicial set at first index `k`. -/
def bisimpSlice (k : SimplexCategory) : Bisimp.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (sliceIncl k)

/-- A morphism of bisimplicial sets is a pointwise weak equivalence if `X_k ⟶ Y_k` is a weak
equivalence of simplicial sets for every `k`. -/
def BisimpWeakEquiv {X Y : Bisimp.{u}} (f : X ⟶ Y) : Prop :=
  ∀ k : SimplexCategory, SSetWeakEquiv ((bisimpSlice k).map f)

/-- A bisimplicial set is pointwise fibrant if each simplicial set `Y_k = Y(k, *)` is a Kan
complex. -/
def IsPointwiseFibrant (Y : Bisimp.{u}) : Prop :=
  ∀ k : SimplexCategory, SSet.KanComplex ((bisimpSlice k).obj Y)

/-- The diagonal functor `Δ ⥤ Δ × Δ` sending `[n]` to `([n], [n])`. -/
def simplexDiag : SimplexCategory ⥤ SimplexCategory × SimplexCategory where
  obj n := (n, n)
  map φ := (φ, φ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cosimplicial bisimplicial set `[n] ↦ Δ^{n, n}` represented by `([n], [n])`. -/
def stdBisimplex : CosimplicialObject Bisimp.{u} :=
  simplexDiag ⋙ uliftYoneda.{u}

/-- The index type of composable chains `j → i_0 → ⋯ → i_n` in `I` starting at `j`. -/
structure NerveChain (I : Type u) [SmallCategory I] (j : I) (n : SimplexCategory) : Type u where
  chain : Fin (n.len + 1) ⥤ I
  head : j ⟶ chain.obj 0

/-- Precomposition of a chain `j₂ → i_0 → ⋯ → i_n` with `h : j₁ ⟶ j₂`. -/
def NerveChain.precomp {I : Type u} [SmallCategory I] {j₁ j₂ : I} {n : SimplexCategory}
    (h : j₁ ⟶ j₂) (c : NerveChain I j₂ n) : NerveChain I j₁ n where
  chain := c.chain
  head := h ≫ c.head

/-- Pullback of a chain `j → i_0 → ⋯ → i_m` along `φ : n ⟶ m` in `SimplexCategory`. -/
def NerveChain.pull {I : Type u} [SmallCategory I] {j : I} {n m : SimplexCategory} (φ : n ⟶ m)
    (c : NerveChain I j m) : NerveChain I j n where
  chain := (φ.toOrderHom.monotone.functor : Fin (n.len + 1) ⥤ Fin (m.len + 1)) ⋙ c.chain
  head := c.head ≫ c.chain.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))

/-- The tail morphism `i_{φ(n)} ⟶ i_m` of a chain `c` along `φ : n ⟶ m`. -/
def NerveChain.tailHom {I : Type u} [SmallCategory I] {j : I} {n m : SimplexCategory} (φ : n ⟶ m)
    (c : NerveChain I j m) :
    (c.pull φ).chain.obj (Fin.last n.len) ⟶ c.chain.obj (Fin.last m.len) :=
  c.chain.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last n.len))))

/-- The product `(T^n X)(j) = ∏_{j → i_0 → ⋯ → i_n} X(i_n)` at object `j` and level `n`. -/
noncomputable abbrev cosimpReplPt {I : Type u} [SmallCategory I] {C : Type (u + 1)}
    [Category.{u} C] [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) (n : SimplexCategory) (j : I) : C :=
  ∏ᶜ fun c : NerveChain I j n => X.obj (c.chain.obj (Fin.last n.len))

/-- Induced morphism `(T^n X)(j₁) ⟶ (T^n X)(j₂)` for `h : j₁ ⟶ j₂`. -/
noncomputable abbrev cosimpReplHom {I : Type u} [SmallCategory I] {C : Type (u + 1)}
    [Category.{u} C] [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) (n : SimplexCategory) {j₁ j₂ : I}
    (h : j₁ ⟶ j₂) : cosimpReplPt X n j₁ ⟶ cosimpReplPt X n j₂ :=
  Pi.lift fun c : NerveChain I j₂ n =>
    Pi.π (fun e : NerveChain I j₁ n => X.obj (e.chain.obj (Fin.last n.len))) (c.precomp h)

/-- The `n`-th cosimplicial replacement `(T^n X)(j) = ∏_{j → i_0 → ⋯ → i_n} X(i_n)`. -/
noncomputable def cosimpReplObj {I : Type u} [SmallCategory I] {C : Type (u + 1)} [Category.{u} C]
    [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) (n : SimplexCategory) : I ⥤ C where
  obj j := cosimpReplPt X n j
  map h := cosimpReplHom X n h
  map_id j := Pi.hom_ext _ _ fun c =>
    let fam (e : NerveChain I j n) : C := X.obj (e.chain.obj (Fin.last n.len))
    (Pi.lift_π _ c).trans
      ((@congrArg (j ⟶ c.chain.obj 0) (cosimpReplPt X n j ⟶ fam c) _ _
        (fun hd => Pi.π fam ⟨c.chain, hd⟩) (Category.id_comp c.head)).trans
        (Category.id_comp _).symm)
  map_comp {j₁ _ j₃} h₁ h₂ := Pi.hom_ext _ _ fun c =>
    let fam (j : I) (e : NerveChain I j n) : C := X.obj (e.chain.obj (Fin.last n.len))
    have h1 : cosimpReplHom X n (h₁ ≫ h₂) ≫ Pi.π (fam j₃) c =
        Pi.π (fam j₁) (c.precomp (h₁ ≫ h₂)) := Pi.lift_π _ c
    have h2 : Pi.π (fam j₁) (c.precomp (h₁ ≫ h₂)) =
        Pi.π (fam j₁) ((c.precomp h₂).precomp h₁) :=
      @congrArg (j₁ ⟶ c.chain.obj 0) (cosimpReplPt X n j₁ ⟶ fam j₃ c) _ _
        (fun hd => Pi.π (fam j₁) ⟨c.chain, hd⟩) (Category.assoc h₁ h₂ c.head)
    have h3 : (cosimpReplHom X n h₁ ≫ cosimpReplHom X n h₂) ≫ Pi.π (fam j₃) c =
        Pi.π (fam j₁) ((c.precomp h₂).precomp h₁) :=
      (Category.assoc (cosimpReplHom X n h₁) (cosimpReplHom X n h₂) (Pi.π (fam j₃) c)).trans
        ((congrArg (cosimpReplHom X n h₁ ≫ ·) (Pi.lift_π _ c)).trans
          (Pi.lift_π _ (c.precomp h₂)))
    h1.trans (h2.trans h3.symm)

/-- The cosimplicial action map `(T^n X)(j) ⟶ (T^m X)(j)` for `φ : n ⟶ m`. -/
noncomputable abbrev cosimpReplApp {I : Type u} [SmallCategory I] {C : Type (u + 1)}
    [Category.{u} C] [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) {n m : SimplexCategory} (φ : n ⟶ m)
    (j : I) : cosimpReplPt X n j ⟶ cosimpReplPt X m j :=
  Pi.lift fun c : NerveChain I j m =>
    Pi.π (fun e : NerveChain I j n => X.obj (e.chain.obj (Fin.last n.len))) (c.pull φ) ≫
      X.map (c.tailHom φ)

/-- The cosimplicial morphism `T^φ X : T^n X ⟶ T^m X` for `φ : n ⟶ m` in `SimplexCategory`. -/
noncomputable def cosimpReplMap {I : Type u} [SmallCategory I] {C : Type (u + 1)} [Category.{u} C]
    [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) {n m : SimplexCategory} (φ : n ⟶ m) :
    cosimpReplObj X n ⟶ cosimpReplObj X m where
  app j := cosimpReplApp X φ j
  naturality {j₁ j₂} h := Pi.hom_ext _ _ fun c =>
    let fam (e : NerveChain I j₁ n) : C := X.obj (e.chain.obj (Fin.last n.len))
    ((Category.assoc (cosimpReplHom X n h) (cosimpReplApp X φ j₂) _).trans
      ((congrArg (cosimpReplHom X n h ≫ ·) (Pi.lift_π _ c)).trans
        (((Category.assoc (cosimpReplHom X n h) _ _).symm.trans
          (congrArg (· ≫ X.map (c.tailHom φ)) (Pi.lift_π _ (c.pull φ)))).trans
          (congrArg (fun hd : j₁ ⟶ (c.pull φ).chain.obj 0 =>
            Pi.π fam ⟨(c.pull φ).chain, hd⟩ ≫ X.map (c.tailHom φ))
            (Category.assoc h c.head _).symm)))).trans
      ((Category.assoc (cosimpReplApp X φ j₁) (cosimpReplHom X m h) _).trans
        ((congrArg (cosimpReplApp X φ j₁ ≫ ·) (Pi.lift_π _ c)).trans
          (Pi.lift_π _ (c.precomp h)))).symm

/-- The limit cosimplicial object `[n] ↦ lim_I (T^n X)` associated to a diagram `X : I ⥤ C`. -/
noncomputable def cosimpReplLim {I : Type u} [SmallCategory I] {C : Type (u + 1)} [Category.{u} C]
    [HasLimitsOfSize.{u, u} C] (X : I ⥤ C) : CosimplicialObject C where
  obj n := limit (cosimpReplObj X n)
  map φ := limMap (cosimpReplMap X φ)
  map_id n := limit.hom_ext fun j =>
    let fam (e : NerveChain I j n) : C := X.obj (e.chain.obj (Fin.last n.len))
    let pN : limit (cosimpReplObj X n) ⟶ cosimpReplPt X n j := limit.π (cosimpReplObj X n) j
    have hApp : cosimpReplApp X (𝟙 n) j = 𝟙 (cosimpReplPt X n j) :=
      Pi.hom_ext _ _ fun c =>
        (Pi.lift_π _ c).trans
          (((congrArg (fun hd : j ⟶ c.chain.obj 0 =>
              Pi.π fam ⟨c.chain, hd⟩ ≫ X.map (c.tailHom (𝟙 n)))
            ((congrArg (c.head ≫ ·) (c.chain.map_id 0)).trans (Category.comp_id c.head))).trans
            (congrArg (Pi.π fam c ≫ ·)
              ((congrArg (X.map ·) (c.chain.map_id (Fin.last n.len))).trans (X.map_id _)))).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))
    (limMap_π (cosimpReplMap X (𝟙 n)) j).trans
      ((congrArg (pN ≫ ·) hApp).trans
        ((Category.comp_id pN).trans (Category.id_comp _).symm))
  map_comp {n m r} φ ψ := limit.hom_ext fun j =>
    let fam (e : NerveChain I j n) : C := X.obj (e.chain.obj (Fin.last n.len))
    let famR (e : NerveChain I j r) : C := X.obj (e.chain.obj (Fin.last r.len))
    let pN : limit (cosimpReplObj X n) ⟶ cosimpReplPt X n j := limit.π (cosimpReplObj X n) j
    let pM : limit (cosimpReplObj X m) ⟶ cosimpReplPt X m j := limit.π (cosimpReplObj X m) j
    have replPi : ∀ {ch : Fin (n.len + 1) ⥤ I} {hd₁ hd₂ : j ⟶ ch.obj 0}, hd₁ = hd₂ →
        ∀ {W : C} {g₁ g₂ : X.obj (ch.obj (Fin.last n.len)) ⟶ W}, g₁ = g₂ →
          Pi.π fam ⟨ch, hd₁⟩ ≫ g₁ = Pi.π fam ⟨ch, hd₂⟩ ≫ g₂ :=
      fun {_ _ _} hh {_ _ _} hg => (congrArg (fun hd => Pi.π fam ⟨_, hd⟩ ≫ _) hh).trans
        (congrArg (Pi.π fam ⟨_, _⟩ ≫ ·) hg)
    have hApp : cosimpReplApp X (φ ≫ ψ) j = cosimpReplApp X φ j ≫ cosimpReplApp X ψ j :=
      Pi.hom_ext _ _ fun c =>
        (Pi.lift_π _ c).trans
          ((replPi (ch := (c.pull (φ ≫ ψ)).chain)
            ((congrArg (c.head ≫ ·)
              (c.chain.map_comp (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))
                (homOfLE (ψ.toOrderHom.monotone (Fin.zero_le (φ.toOrderHom 0)))))).trans
              (Category.assoc c.head _ _).symm)
            ((congrArg (X.map ·)
              (c.chain.map_comp
                (homOfLE (ψ.toOrderHom.monotone (Fin.le_last (φ.toOrderHom (Fin.last n.len)))))
                (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last m.len)))))).trans
              (X.map_comp _ _))).trans
            ((Category.assoc (cosimpReplApp X φ j) (cosimpReplApp X ψ j) (Pi.π famR c)).trans
              ((congrArg (cosimpReplApp X φ j ≫ ·) (Pi.lift_π _ c)).trans
                (((Category.assoc (cosimpReplApp X φ j) _ _).symm.trans
                  (congrArg (· ≫ X.map (c.tailHom ψ)) (Pi.lift_π _ (c.pull ψ)))).trans
                  (Category.assoc _ _ _)))).symm)
    (limMap_π (cosimpReplMap X (φ ≫ ψ)) j).trans
      (((congrArg (pN ≫ ·) hApp).trans
        (Category.assoc pN (cosimpReplApp X φ j) (cosimpReplApp X ψ j)).symm).trans
        ((Category.assoc (limMap (cosimpReplMap X φ)) (limMap (cosimpReplMap X ψ))
          (limit.π (cosimpReplObj X r) j)).trans
          ((congrArg (limMap (cosimpReplMap X φ) ≫ ·) (limMap_π (cosimpReplMap X ψ) j)).trans
            ((Category.assoc (limMap (cosimpReplMap X φ)) pM (cosimpReplApp X ψ j)).symm.trans
              (congrArg (· ≫ cosimpReplApp X ψ j) (limMap_π (cosimpReplMap X φ) j))))).symm)

/-- The index type of all morphisms `φ : [n] ⟶ [m]` in `SimplexCategory`. -/
abbrev CosimpArrow : Type u :=
  ULift.{u} (Σ n m : SimplexCategory, n ⟶ m)

/-- First equalizer morphism `∏_n Hom(D^n, Z^n) ⟶ ∏_{φ : [n] → [m]} Hom(D^n, Z^m)` applying
`Z(φ)` covariantly via the internal hom `ihom`. -/
noncomputable def totCovMap {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [MonoidalClosed C] [HasLimitsOfSize.{u, u} C] (D Z : CosimplicialObject C) :
    (∏ᶜ fun n : ULift.{u} SimplexCategory => (ihom (D.obj n.down)).obj (Z.obj n.down)) ⟶
      (∏ᶜ fun a : CosimpArrow.{u} => (ihom (D.obj a.down.1)).obj (Z.obj a.down.2.1)) :=
  Pi.lift fun a =>
    Pi.π (fun n : ULift.{u} SimplexCategory => (ihom (D.obj n.down)).obj (Z.obj n.down))
        ⟨a.down.1⟩ ≫
      (ihom (D.obj a.down.1)).map (Z.map a.down.2.2)

/-- Second equalizer morphism `∏_n Hom(D^n, Z^n) ⟶ ∏_{φ : [n] → [m]} Hom(D^n, Z^m)` applying
`D(φ)` contravariantly via the internal hom `ihom`. -/
noncomputable def totContraMap {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [MonoidalClosed C] [HasLimitsOfSize.{u, u} C] (D Z : CosimplicialObject C) :
    (∏ᶜ fun n : ULift.{u} SimplexCategory => (ihom (D.obj n.down)).obj (Z.obj n.down)) ⟶
      (∏ᶜ fun a : CosimpArrow.{u} => (ihom (D.obj a.down.1)).obj (Z.obj a.down.2.1)) :=
  Pi.lift fun a =>
    Pi.π (fun n : ULift.{u} SimplexCategory => (ihom (D.obj n.down)).obj (Z.obj n.down))
        ⟨a.down.2.1⟩ ≫
      (MonoidalClosed.pre (D.map a.down.2.2)).app (Z.obj a.down.2.1)

/-- The totalization `Tot_D(Z) = eq(∏_n Hom(D^n, Z^n) ⇉ ∏_{φ : [n] → [m]} Hom(D^n, Z^m))`. -/
noncomputable def totalization {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [MonoidalClosed C] [HasLimitsOfSize.{u, u} C] (D Z : CosimplicialObject C) : C :=
  equalizer (totCovMap D Z) (totContraMap D Z)

/-- The Goerss-Jardine homotopy limit `Tot (lim_I T^• Y)` of a pointwise fibrant diagram
`Y : I ⥤ SSet` using the standard cosimplicial simplex `Δ^•`. -/
noncomputable def ssetHolim {I : Type u} [SmallCategory I] (Y : I ⥤ SSet.{u}) : SSet.{u} :=
  totalization SSet.stdSimplex.{u} (cosimpReplLim Y)

/-- The proposed homotopy limit `Tot (lim_I T^• Y)` of a pointwise fibrant diagram
`Y : I ⥤ Bisimp` using the cosimplicial bisimplex `Δ^{•, •}`. -/
noncomputable def bisimpHolim {I : Type u} [SmallCategory I] (Y : I ⥤ Bisimp.{u}) : Bisimp.{u} :=
  totalization stdBisimplex.{u} (cosimpReplLim Y)

/-- Does the proposed construction `bisimpHolim Y = Tot (lim_I T^• Y)` using `Δ^{n, n}` compute the
homotopy limit of every small diagram `X : I ⥤ Bisimp` of bisimplicial sets with respect to
pointwise weak equivalences? -/
theorem main :
    ∀ (I : Type u) [SmallCategory I] (X : I ⥤ Bisimp.{u}),
      ∃ (Y : I ⥤ Bisimp.{u}) (η : X ⟶ Y),
        (∀ i : I, IsPointwiseFibrant (Y.obj i)) ∧
        (∀ i : I, BisimpWeakEquiv (η.app i)) ∧
        ∀ k : SimplexCategory,
          SSetWeakEquivZigZag
            ((bisimpSlice k).obj (bisimpHolim Y))
            (ssetHolim (Y ⋙ bisimpSlice k)) := by
  sorry

end OMA.S_mo_261579
