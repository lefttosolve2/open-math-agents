import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homotopy.Equiv

/-!
# Actions of cofibrations and induced maps of cofibres

Source: https://mathoverflow.net/questions/196437 (Mark Grant, 2015)

In a nice category of based topological spaces (compactly generated Hausdorff spaces of CW
homotopy type with nondegenerate basepoints), consider a homotopy-commutative diagram of based
maps `j : A → X`, `j' : A' → X'`, `f : A → A'`, `g : X → X'` whose horizontal maps `j, j'` are
cofibrations. Any based homotopy `H` from `g ∘ j` to `j' ∘ f` induces a whisker map
`g_H : C → C'` between the reduced mapping cones (homotopy cofibres) `C = C_j` and `C' = C_{j'}`.

Pinching the cone coordinate of `C` halfway up defines the Puppe coaction `C → C ∨ Σ A`, which
induces a right action of `[Σ A, C']` on `[C, C']` sending `(h, ξ)` to the composite
`h^ξ : C → C ∨ Σ A →^{h ∨ ξ} C' ∨ C' →^{∇} C'`, where `∇` is the fold map.

Precise question: given a based homotopy `H` witnessing commutativity of the square and any based
map `ξ : Σ A → C'` (representing a class in `[Σ A, C']`), does there always exist a based homotopy
`K` witnessing commutativity of the square such that `g_H` is based-homotopic to `(g_K)^ξ`?

## Formalization notes

* `IsNiceBasedSpace X` requires `X` to be a compactly generated Hausdorff pointed space of CW
  homotopy type (`Topology.CWComplex`) with a nondegenerate basepoint (`IsWellPointed`).
* `IsPointedCofibration j` requires both the unbased and based homotopy extension properties for
  `j : A → X`.
* `MappingCone j`, `ReducedSusp A`, `Wedge`, `conePinch`, `coactionAction`, and `whiskerMap`
  formalize the reduced mapping cone `C_j`, reduced suspension `Σ A`, wedge sum, halfway-pinch
  coaction, induced action `h^ξ = ∇ ∘ (h ∨ ξ) ∘ conePinch`, and whisker map `g_H`, all universe-
  polymorphically in `u`.
-/

namespace OMA.S_mo_196437

universe u

/-- A based (pointed) topological space. -/
structure PointedTop : Type (u + 1) where
  Carrier : Type u
  [instTop : TopologicalSpace Carrier]
  base : Carrier

instance instTopologicalSpacePointedTop (X : PointedTop.{u}) : TopologicalSpace X.Carrier :=
  X.instTop

/-- A based continuous map between pointed topological spaces. -/
structure PointedMap (X Y : PointedTop.{u}) : Type u where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : Continuous toFun
  map_base : toFun X.base = Y.base

/-- Composition of based continuous maps. -/
def PointedMap.comp {X Y Z : PointedTop.{u}} (g : PointedMap Y Z) (f : PointedMap X Y) :
    PointedMap X Z where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  map_base := (congrArg g.toFun f.map_base).trans g.map_base

/-- A based homotopy from `f` to `g` (continuous on `X × I` and stationary on the basepoint). -/
structure PointedHomotopy {X Y : PointedTop.{u}} (f g : PointedMap X Y) : Type u where
  toFun : X.Carrier × unitInterval → Y.Carrier
  continuous_toFun : Continuous toFun
  map_zero : ∀ x : X.Carrier, toFun (x, 0) = f.toFun x
  map_one : ∀ x : X.Carrier, toFun (x, 1) = g.toFun x
  map_base : ∀ t : unitInterval, toFun (X.base, t) = Y.base

/-- Two based maps are based-homotopic (equal in `[X, Y]`) if a based homotopy joins them. -/
def PointedHomotopic {X Y : PointedTop.{u}} (f g : PointedMap X Y) : Prop :=
  Nonempty (PointedHomotopy f g)

/-- The unbased homotopy extension property for a continuous map `j : A → X`. -/
def HasHomotopyExtension {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (j : A → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (φ : X → Y) (G : A × unitInterval → Y),
    Continuous φ → Continuous G → (∀ a : A, G (a, 0) = φ (j a)) →
    ∃ G' : X × unitInterval → Y,
      Continuous G' ∧ (∀ x : X, G' (x, 0) = φ x) ∧
      ∀ (a : A) (t : unitInterval), G' (j a, t) = G (a, t)

/-- A based space is well-pointed if the inclusion of its basepoint is a cofibration. -/
def IsWellPointed (X : PointedTop.{u}) : Prop :=
  HasHomotopyExtension (fun _ : PUnit.{u + 1} => X.base)

/-- A based space has CW homotopy type if it is homotopy equivalent to a CW complex. -/
def HasCWHomotopyType (X : PointedTop.{u}) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W),
    Nonempty (Topology.CWComplex (Set.univ : Set W)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X.Carrier W)

/-- A nice based topological space: compactly generated, Hausdorff, well-pointed, and of CW
homotopy type. -/
def IsNiceBasedSpace (X : PointedTop.{u}) : Prop :=
  CompactlyGeneratedSpace X.Carrier ∧ T2Space X.Carrier ∧ IsWellPointed X ∧ HasCWHomotopyType X

/-- A based map `j : A → X` is a (based and unbased) cofibration if it satisfies the unbased and
based homotopy extension properties. -/
def IsPointedCofibration {A X : PointedTop.{u}} (j : PointedMap A X) : Prop :=
  HasHomotopyExtension j.toFun ∧
  ∀ (Y : PointedTop.{u}) (φ : PointedMap X Y) (G : A.Carrier × unitInterval → Y.Carrier),
    Continuous G →
    (∀ a : A.Carrier, G (a, 0) = φ.toFun (j.toFun a)) →
    (∀ t : unitInterval, G (A.base, t) = Y.base) →
    ∃ G' : X.Carrier × unitInterval → Y.Carrier,
      Continuous G' ∧
      (∀ x : X.Carrier, G' (x, 0) = φ.toFun x) ∧
      (∀ (a : A.Carrier) (t : unitInterval), G' (j.toFun a, t) = G (a, t)) ∧
      (∀ t : unitInterval, G' (X.base, t) = Y.base)

/-- Generating identifications for the reduced mapping cone `C_j = (X ⊔ (A × I)) / ~`. -/
inductive ConeRel {A X : PointedTop.{u}} (j : PointedMap A X) :
    X.Carrier ⊕ (A.Carrier × unitInterval) →
    X.Carrier ⊕ (A.Carrier × unitInterval) → Prop
  | attach (a : A.Carrier) : ConeRel j (Sum.inl (j.toFun a)) (Sum.inr (a, 0))
  | tip (a : A.Carrier) : ConeRel j (Sum.inr (a, 1)) (Sum.inl X.base)
  | base (t : unitInterval) : ConeRel j (Sum.inr (A.base, t)) (Sum.inl X.base)

/-- The reduced mapping cone (homotopy cofibre) `C_j` of a based map `j : A → X`. -/
def MappingCone {A X : PointedTop.{u}} (j : PointedMap A X) : PointedTop.{u} where
  Carrier := Quot (ConeRel j)
  base := Quot.mk (ConeRel j) (Sum.inl X.base)

/-- Generating identifications for the reduced suspension `Σ A = (A × I) / ~`. -/
inductive SuspRel (A : PointedTop.{u}) :
    A.Carrier × unitInterval → A.Carrier × unitInterval → Prop
  | zero (a : A.Carrier) : SuspRel A (a, 0) (A.base, 0)
  | one (a : A.Carrier) : SuspRel A (a, 1) (A.base, 0)
  | base (t : unitInterval) : SuspRel A (A.base, t) (A.base, 0)

/-- The reduced suspension `Σ A` of a based space `A`. -/
def ReducedSusp (A : PointedTop.{u}) : PointedTop.{u} where
  Carrier := Quot (SuspRel A)
  base := Quot.mk (SuspRel A) (A.base, 0)

/-- Generating identification for the wedge sum `Y ∨ Z = (Y ⊔ Z) / (y₀ ~ z₀)`. -/
inductive WedgeRel (Y Z : PointedTop.{u}) :
    Y.Carrier ⊕ Z.Carrier → Y.Carrier ⊕ Z.Carrier → Prop
  | glue : WedgeRel Y Z (Sum.inl Y.base) (Sum.inr Z.base)

/-- The wedge sum `Y ∨ Z` of two based spaces. -/
def Wedge (Y Z : PointedTop.{u}) : PointedTop.{u} where
  Carrier := Quot (WedgeRel Y Z)
  base := Quot.mk (WedgeRel Y Z) (Sum.inl Y.base)

/-- Induced map `h ∨ ξ : Y ∨ Z → W` into a wedge-sum target `W₁ ∨ W₂`. -/
def wedgeMap {Y Z W₁ W₂ : PointedTop.{u}} (h : PointedMap Y W₁) (ξ : PointedMap Z W₂) :
    PointedMap (Wedge Y Z) (Wedge W₁ W₂) where
  toFun :=
    Quot.lift
      (Sum.elim
        (fun y => Quot.mk (WedgeRel W₁ W₂) (Sum.inl (h.toFun y)))
        (fun z => Quot.mk (WedgeRel W₁ W₂) (Sum.inr (ξ.toFun z))))
      fun _ _ r =>
        match r with
        | .glue =>
            (congrArg (fun w => Quot.mk (WedgeRel W₁ W₂) (Sum.inl w)) h.map_base).trans
              ((Quot.sound WedgeRel.glue).trans
                (congrArg (fun w => Quot.mk (WedgeRel W₁ W₂) (Sum.inr w)) ξ.map_base).symm)
  continuous_toFun :=
    continuous_quot_lift _
      ((continuous_quot_mk.comp (continuous_inl.comp h.continuous_toFun)).sumElim
        (continuous_quot_mk.comp (continuous_inr.comp ξ.continuous_toFun)))
  map_base := congrArg (fun w => Quot.mk (WedgeRel W₁ W₂) (Sum.inl w)) h.map_base

/-- The fold map `∇ : W ∨ W → W`. -/
def foldMap (W : PointedTop.{u}) : PointedMap (Wedge W W) W where
  toFun :=
    Quot.lift (Sum.elim id id) fun _ _ r =>
      match r with
      | .glue => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_id.sumElim continuous_id)
  map_base := rfl

/-- Lower-half rescaling `t ↦ clamp_[0, 1](2 t)` on `unitInterval`. -/
noncomputable def scaleLower (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))

/-- Upper-half rescaling `t ↦ clamp_[0, 1](2 t - 1)` on `unitInterval`. -/
noncomputable def scaleUpper (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)

/-- The Puppe coaction `C_j → C_j ∨ Σ A` obtained by pinching the cone coordinate halfway up. -/
noncomputable def conePinch {A X : PointedTop.{u}} (j : PointedMap A X) :
    PointedMap (MappingCone j) (Wedge (MappingCone j) (ReducedSusp A)) :=
  have hContL : Continuous scaleLower :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hContU : Continuous scaleUpper :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hL0 : scaleLower 0 = 0 :=
    (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) (mul_zero (2 : ℝ))).trans
      (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have hLhalf : ∀ {t : unitInterval}, 2 * (t : ℝ) = 1 → scaleLower t = 1 :=
    fun h => (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) h).trans
      (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  have hUhalf : ∀ {t : unitInterval}, 2 * (t : ℝ) = 1 → scaleUpper t = 0 :=
    fun h =>
      (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
        ((congrArg (· - (1 : ℝ)) h).trans (sub_self (1 : ℝ)))).trans
        (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have hU1 : scaleUpper 1 = 1 :=
    have h21 : (2 : ℝ) * (1 : ℝ) - 1 = 1 :=
      (congrArg (· - (1 : ℝ)) ((mul_one (2 : ℝ)).trans one_add_one_eq_two.symm)).trans
        (add_sub_cancel_right (1 : ℝ) 1)
    (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) h21).trans
      (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  let mkW : (MappingCone j).Carrier ⊕ (ReducedSusp A).Carrier →
      (Wedge (MappingCone j) (ReducedSusp A)).Carrier :=
    Quot.mk (WedgeRel (MappingCone j) (ReducedSusp A))
  let low : A.Carrier × unitInterval → (Wedge (MappingCone j) (ReducedSusp A)).Carrier :=
    fun p => mkW (Sum.inl (Quot.mk (ConeRel j) (Sum.inr (p.1, scaleLower p.2))))
  let high : A.Carrier × unitInterval → (Wedge (MappingCone j) (ReducedSusp A)).Carrier :=
    fun p => mkW (Sum.inr (Quot.mk (SuspRel A) (p.1, scaleUpper p.2)))
  let onCone : A.Carrier × unitInterval → (Wedge (MappingCone j) (ReducedSusp A)).Carrier :=
    fun p => if 2 * (p.2 : ℝ) ≤ 1 then low p else high p
  have hGlue : ∀ p : A.Carrier × unitInterval, 2 * (p.2 : ℝ) = 1 → low p = high p :=
    fun p hp =>
      (congrArg (fun s => mkW (Sum.inl (Quot.mk (ConeRel j) (Sum.inr (p.1, s)))))
          (hLhalf hp)).trans
        ((congrArg (fun c => mkW (Sum.inl c)) (Quot.sound (ConeRel.tip p.1))).trans
          ((Quot.sound WedgeRel.glue).trans
            ((congrArg (fun s => mkW (Sum.inr s))
                (Quot.sound (SuspRel.zero p.1)).symm).trans
              (congrArg (fun s => mkW (Sum.inr (Quot.mk (SuspRel A) (p.1, s))))
                (hUhalf hp).symm))))
  have hContMkW : Continuous mkW :=
    @continuous_quot_mk _ _ (WedgeRel (MappingCone j) (ReducedSusp A))
  have hContCone : Continuous onCone :=
    Continuous.if_le
      (hContMkW.comp (continuous_inl.comp (continuous_quot_mk.comp
        (continuous_inr.comp (continuous_fst.prodMk (hContL.comp continuous_snd))))))
      (hContMkW.comp (continuous_inr.comp (continuous_quot_mk.comp
        (continuous_fst.prodMk (hContU.comp continuous_snd)))))
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
      continuous_const
      hGlue
  { toFun :=
      Quot.lift
        (Sum.elim (fun x => mkW (Sum.inl (Quot.mk (ConeRel j) (Sum.inl x)))) onCone)
        fun _ _ r =>
          match r with
          | .attach a =>
              have hle : (2 : ℝ) * ((0 : unitInterval) : ℝ) ≤ 1 :=
                (mul_zero (2 : ℝ)).trans_le zero_le_one
              ((congrArg (fun c => mkW (Sum.inl c))
                  (Quot.sound (ConeRel.attach a))).trans
                (congrArg (fun s => mkW (Sum.inl (Quot.mk (ConeRel j) (Sum.inr (a, s)))))
                  hL0.symm)).trans
                (if_pos hle).symm
          | .tip a =>
              have hnot : ¬ ((2 : ℝ) * ((1 : unitInterval) : ℝ) ≤ 1) :=
                not_le_of_gt ((lt_add_of_pos_right (1 : ℝ) zero_lt_one).trans_eq
                  (one_add_one_eq_two.trans (mul_one (2 : ℝ)).symm))
              (if_neg hnot).trans
                ((congrArg (fun s => mkW (Sum.inr (Quot.mk (SuspRel A) (a, s))))
                    hU1).trans
                  ((congrArg (fun s => mkW (Sum.inr s)) (Quot.sound (SuspRel.one a))).trans
                    (Quot.sound WedgeRel.glue).symm))
          | .base t =>
              dite (2 * (t : ℝ) ≤ 1)
                (fun h => (if_pos h).trans
                  (congrArg (fun c => mkW (Sum.inl c))
                    (Quot.sound (ConeRel.base (scaleLower t)))))
                (fun h => (if_neg h).trans
                  ((congrArg (fun s => mkW (Sum.inr s))
                      (Quot.sound (SuspRel.base (scaleUpper t)))).trans
                    (Quot.sound WedgeRel.glue).symm))
    continuous_toFun :=
      continuous_quot_lift _
        ((hContMkW.comp (continuous_inl.comp
            (continuous_quot_mk.comp continuous_inl))).sumElim hContCone)
    map_base := rfl }

/-- The action `h^ξ = ∇ ∘ (h ∨ ξ) ∘ conePinch : C_j → C'` induced by the Puppe coaction. -/
noncomputable def coactionAction {A X C' : PointedTop.{u}} (j : PointedMap A X)
    (h : PointedMap (MappingCone j) C') (ξ : PointedMap (ReducedSusp A) C') :
    PointedMap (MappingCone j) C' :=
  (foldMap C').comp ((wedgeMap h ξ).comp (conePinch j))

/-- The induced whisker map `g_H : C_j → C_{j'}` associated to a based homotopy `H` from `g ∘ j`
to `j' ∘ f`. -/
noncomputable def whiskerMap {A X A' X' : PointedTop.{u}}
    (j : PointedMap A X) (j' : PointedMap A' X')
    (f : PointedMap A A') (g : PointedMap X X')
    (H : PointedHomotopy (g.comp j) (j'.comp f)) :
    PointedMap (MappingCone j) (MappingCone j') :=
  have hContL : Continuous scaleLower :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hContU : Continuous scaleUpper :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hL0 : scaleLower 0 = 0 :=
    (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) (mul_zero (2 : ℝ))).trans
      (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have hLhalf : ∀ {t : unitInterval}, 2 * (t : ℝ) = 1 → scaleLower t = 1 :=
    fun h => (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) h).trans
      (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  have hUhalf : ∀ {t : unitInterval}, 2 * (t : ℝ) = 1 → scaleUpper t = 0 :=
    fun h =>
      (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
        ((congrArg (· - (1 : ℝ)) h).trans (sub_self (1 : ℝ)))).trans
        (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have hU1 : scaleUpper 1 = 1 :=
    have h21 : (2 : ℝ) * (1 : ℝ) - 1 = 1 :=
      (congrArg (· - (1 : ℝ)) ((mul_one (2 : ℝ)).trans one_add_one_eq_two.symm)).trans
        (add_sub_cancel_right (1 : ℝ) 1)
    (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) h21).trans
      (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  let low : A.Carrier × unitInterval → (MappingCone j').Carrier :=
    fun p => Quot.mk (ConeRel j') (Sum.inl (H.toFun (p.1, scaleLower p.2)))
  let high : A.Carrier × unitInterval → (MappingCone j').Carrier :=
    fun p => Quot.mk (ConeRel j') (Sum.inr (f.toFun p.1, scaleUpper p.2))
  let onCone : A.Carrier × unitInterval → (MappingCone j').Carrier :=
    fun p => if 2 * (p.2 : ℝ) ≤ 1 then low p else high p
  have hGlue : ∀ p : A.Carrier × unitInterval, 2 * (p.2 : ℝ) = 1 → low p = high p :=
    fun p hp =>
      (congrArg (fun s => Quot.mk (ConeRel j') (Sum.inl (H.toFun (p.1, s))))
          (hLhalf hp)).trans
        ((congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x)) (H.map_one p.1)).trans
          ((Quot.sound (ConeRel.attach (f.toFun p.1))).trans
            (congrArg (fun s => Quot.mk (ConeRel j') (Sum.inr (f.toFun p.1, s)))
              (hUhalf hp).symm)))
  have hContCone : Continuous onCone :=
    Continuous.if_le
      (continuous_quot_mk.comp (continuous_inl.comp (H.continuous_toFun.comp
        (continuous_fst.prodMk (hContL.comp continuous_snd)))))
      (continuous_quot_mk.comp (continuous_inr.comp
        ((f.continuous_toFun.comp continuous_fst).prodMk
          (hContU.comp continuous_snd))))
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
      continuous_const
      hGlue
  { toFun :=
      Quot.lift
        (Sum.elim (fun x => Quot.mk (ConeRel j') (Sum.inl (g.toFun x))) onCone)
        fun _ _ r =>
          match r with
          | .attach a =>
              have hle : (2 : ℝ) * ((0 : unitInterval) : ℝ) ≤ 1 :=
                (mul_zero (2 : ℝ)).trans_le zero_le_one
              ((congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x)) (H.map_zero a).symm).trans
                (congrArg (fun s => Quot.mk (ConeRel j') (Sum.inl (H.toFun (a, s))))
                  hL0.symm)).trans
                (if_pos hle).symm
          | .tip a =>
              have hnot : ¬ ((2 : ℝ) * ((1 : unitInterval) : ℝ) ≤ 1) :=
                not_le_of_gt ((lt_add_of_pos_right (1 : ℝ) zero_lt_one).trans_eq
                  (one_add_one_eq_two.trans (mul_one (2 : ℝ)).symm))
              ((if_neg hnot).trans
                ((congrArg (fun s => Quot.mk (ConeRel j') (Sum.inr (f.toFun a, s)))
                    hU1).trans
                  (Quot.sound (ConeRel.tip (f.toFun a))))).trans
                (congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x)) g.map_base.symm)
          | .base t =>
              dite (2 * (t : ℝ) ≤ 1)
                (fun h => (if_pos h).trans
                  (congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x))
                    ((H.map_base (scaleLower t)).trans g.map_base.symm)))
                (fun h => ((if_neg h).trans
                  ((congrArg (fun a' => Quot.mk (ConeRel j') (Sum.inr (a', scaleUpper t)))
                      f.map_base).trans
                    (Quot.sound (ConeRel.base (scaleUpper t))))).trans
                  (congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x)) g.map_base.symm))
    continuous_toFun :=
      continuous_quot_lift _
        ((continuous_quot_mk.comp (continuous_inl.comp g.continuous_toFun)).sumElim hContCone)
    map_base := congrArg (fun x => Quot.mk (ConeRel j') (Sum.inl x)) g.map_base }

/-- Precise question of MO 196437: for every homotopy-commutative square of based maps between nice
based spaces whose horizontal maps `j, j'` are cofibrations, every based homotopy `H` witnessing
commutativity, and every `ξ : Σ A → C'`, does there exist a based homotopy `K` witnessing
commutativity such that `g_H` is based-homotopic to `(g_K)^ξ`? -/
theorem main :
    ∀ (A X A' X' : PointedTop.{u}),
      IsNiceBasedSpace A → IsNiceBasedSpace X →
      IsNiceBasedSpace A' → IsNiceBasedSpace X' →
      ∀ (j : PointedMap A X) (j' : PointedMap A' X'),
        IsPointedCofibration j → IsPointedCofibration j' →
        ∀ (f : PointedMap A A') (g : PointedMap X X')
          (H : PointedHomotopy (g.comp j) (j'.comp f))
          (ξ : PointedMap (ReducedSusp A) (MappingCone j')),
          ∃ K : PointedHomotopy (g.comp j) (j'.comp f),
            PointedHomotopic (whiskerMap j j' f g H)
              (coactionAction j (whiskerMap j j' f g K) ξ) := by
  sorry

end OMA.S_mo_196437
