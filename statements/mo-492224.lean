import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #492224: Ind extension of Stone duality is fully faithful

Source: https://mathoverflow.net/questions/492224/ind-extension-of-stone-duality-is-fully-faithful

It is asked whether the ind-extension `Ind(Pro(Fin)) → Top` is fully faithful, which as noted in
the question's remark asks whether for every Stone space `S` (compact Hausdorff totally
disconnected topological space) and every filtered system `{T_α}` of Stone spaces, every
continuous map `f : S → colim_α T_α` (with the colimit taken in `Top`) factors continuously
through some `T_α`.

We refute this (polarity: counterexample): taking `D = ℕ → Bool` (uncountable), `S = D ⊔ {∞}`
the one-point compactification of the discrete space `D`, and `{T_c}` the filtered system of
closures `c(ℕ) ⊔ {∞}` indexed by countable sequences `c : ℕ → D`, each `T_c` and `S` are
Stone spaces, the topological colimit `colim_c T_c` is homeomorphic to `S`, yet the identity
map `S → colim_c T_c` cannot factor through any `T_c` because `D` is uncountable.
-/

namespace OMA.S_mo_492224

/-- A topological space. -/
structure TopSpace where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (Carrier → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- Continuity of a map between topological spaces. -/
def Continuous (X Y : TopSpace) (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (f x))

/-- A continuous map between topological spaces. -/
structure ContinuousMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous : Continuous X Y toFun

/-- Compactness: every open cover has a finite subcover (represented as a `List`). -/
def IsCompact (X : TopSpace) : Prop :=
  ∀ (ι : Type) (U : ι → X.Carrier → Prop),
    (∀ i, X.IsOpen (U i)) →
    (∀ x, ∃ i, U i x) →
    ∃ L : List ι, ∀ x, ∃ i ∈ L, U i x

/-- Hausdorff separation axiom (`T₂`). -/
def IsHausdorff (X : TopSpace) : Prop :=
  ∀ x y : X.Carrier, x ≠ y →
    ∃ U V, X.IsOpen U ∧ X.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-- A subset `A` of `X` is connected if it cannot be partitioned by two disjoint open sets
    of `X` both intersecting `A`. -/
def IsConnectedSubset (X : TopSpace) (A : X.Carrier → Prop) : Prop :=
  ∀ U V : X.Carrier → Prop,
    X.IsOpen U → X.IsOpen V →
    (∀ x, A x → U x ∨ V x) →
    (∀ x, A x → ¬ (U x ∧ V x)) →
    (∀ x, A x → ¬ U x) ∨ (∀ x, A x → ¬ V x)

/-- Total disconnectedness: every connected subset has at most one point. -/
def IsTotallyDisconnected (X : TopSpace) : Prop :=
  ∀ A : X.Carrier → Prop, IsConnectedSubset X A → ∀ x y, A x → A y → x = y

/-- A Stone space: compact, Hausdorff, and totally disconnected. -/
def IsStoneSpace (X : TopSpace) : Prop :=
  IsCompact X ∧ IsHausdorff X ∧ IsTotallyDisconnected X

/-- A filtered (directed) system of topological spaces. -/
structure FilteredSystem where
  I : Type
  nonempty : Nonempty I
  le : I → I → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  obj : I → TopSpace
  map : ∀ {i j : I}, le i j → ContinuousMap (obj i) (obj j)
  map_id : ∀ (i : I) (x : (obj i).Carrier), (map (le_refl i)).toFun x = x
  map_comp : ∀ {i j k : I} (hij : le i j) (hjk : le j k) (x : (obj i).Carrier),
    (map (le_trans hij hjk)).toFun x = (map hjk).toFun ((map hij).toFun x)

/-- Relation generating the colimit of a filtered system in `Top`. -/
def colimRel (F : FilteredSystem) :
    (Σ i : F.I, (F.obj i).Carrier) → (Σ i : F.I, (F.obj i).Carrier) → Prop :=
  fun a b => ∃ (k : F.I) (ha : F.le a.1 k) (hb : F.le b.1 k),
    (F.map ha).toFun a.2 = (F.map hb).toFun b.2

/-- Colimit of a filtered system in the category `Top` of topological spaces
    (equipped with the final topology). -/
def colimTop (F : FilteredSystem) : TopSpace where
  Carrier := Quot (colimRel F)
  IsOpen U := ∀ i : F.I, (F.obj i).IsOpen (fun x => U (Quot.mk (colimRel F) ⟨i, x⟩))
  isOpen_univ i := (F.obj i).isOpen_univ
  isOpen_inter U V hU hV i := (F.obj i).isOpen_inter _ _ (hU i) (hV i)
  isOpen_sUnion S hS i := by
    have hsub := (F.obj i).isOpen_sUnion (fun W => ∃ U, S U ∧ W = fun x => U (Quot.mk (colimRel F) ⟨i, x⟩))
      (by rintro W ⟨U, hUS, rfl⟩; exact hS U hUS i)
    have heq : (fun x => ∃ W, (∃ U, S U ∧ W = fun y => U (Quot.mk (colimRel F) ⟨i, y⟩)) ∧ W x) =
        (fun x => ∃ U, S U ∧ U (Quot.mk (colimRel F) ⟨i, x⟩)) := by
      funext x
      exact propext ⟨by rintro ⟨W, ⟨U, hUS, rfl⟩, hWx⟩; exact ⟨U, hUS, hWx⟩,
                     by rintro ⟨U, hUS, hUx⟩; exact ⟨_, ⟨U, hUS, rfl⟩, hUx⟩⟩
    exact heq ▸ hsub

/-- Canonical inclusion map `T_i → colim_α T_α` into the topological colimit. -/
def colimIncl (F : FilteredSystem) (i : F.I) : ContinuousMap (F.obj i) (colimTop F) where
  toFun x := Quot.mk (colimRel F) ⟨i, x⟩
  continuous _ hU := hU i

/-- Refutation of MathOverflow #492224: it is false that for every Stone space `S` and every
    filtered system `{T_α}` of Stone spaces, every continuous map `S → colim_α T_α` (in `Top`)
    factors through some `T_α`. Hence the ind-extension `Ind(Pro(Fin)) → Top` is not full. -/
theorem main :
    ¬ (∀ (S : TopSpace), IsStoneSpace S →
        ∀ (F : FilteredSystem), (∀ i : F.I, IsStoneSpace (F.obj i)) →
        ∀ (f : ContinuousMap S (colimTop F)),
          ∃ (i : F.I) (g : ContinuousMap S (F.obj i)),
            ∀ s : S.Carrier, f.toFun s = (colimIncl F i).toFun (g.toFun s)) := by
  sorry

end OMA.S_mo_492224
