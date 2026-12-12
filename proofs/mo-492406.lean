import OMAStatements.S_mo_492406
import Mathlib

/-!
# Disproof of MO 492406: `3Cat` is not dense in `GrayCat`

We disprove the density of the canonical fully faithful inclusion
`strict3CatToGrayCat : Strict3Cat.{u} ⥤ LaxGrayCat.{u}` in every universe `u`.

1. For any type `S : Type u` and distinguished element `s₀ : S`, we construct a `3`-object
   `Gray`-category `grayTri S s₀` on `{v0, v1, v2}` with `hom v0 v1 = hom v1 v2 = [1]` (the
   walking `1`-cell `false → true`), `hom v0 v2 = square2Cat S` (the walking lax Gray square with
   two parallel composite `1`-cells `pUR ≠ pRU` from `(false, false)` to `(true, true)` and set
   `S` of `2`-cells `pUR ⇒ pRU`), and lax Gray interchanger `swap α₀ β₀ = cell s₀`.
   - `walkGray := grayTri PUnit PUnit.unit` has the unique interchanger `3`-cell `cell ()`.
   - `doubleGray := grayTri (ULift Bool) ⟨false⟩` has two parallel `3`-cells `cell ⟨false⟩` and
     `cell ⟨true⟩`, with designated interchanger `cell ⟨false⟩`.
2. For every strict `3`-category `C` and `Gray`-functor `F : strict3CatToGrayCat.obj C ⟶ walkGray`,
   we construct a twisted `Gray`-functor `twistFunctor F : strict3CatToGrayCat.obj C ⟶ doubleGray`
   agreeing with `F` on `0`-, `1`-, and `2`-cells and sending `cell ()` in `hom v0 v2` to
   `cell ⟨true⟩`. This preserves all lax interchangers because in `C` every lax interchanger is an
   identity `3`-cell, so `F` can never simultaneously send a composable pair `(α, β)` to `(α₀, β₀)`.
   Moreover `twistFunctor` is strictly natural in `C`, forming a cocone `twistCocone` with point
   `doubleGray` on `CostructuredArrow.proj strict3CatToGrayCat walkGray ⋙ strict3CatToGrayCat`.
3. If `strict3CatToGrayCat` were dense, the canonical cocone `Functor.cocone strict3CatToGrayCat
   walkGray` would be colimiting, yielding `Φ : walkGray ⟶ doubleGray` with `F ≫ Φ = twistFunctor F`
   for all `F`. Evaluating at the three suspension probes for `hom v0 v1`, `hom v1 v2`, and
   `hom v0 v2` forces `Φ` to fix `α₀` and `β₀` (hence `Φ(cell ()) = cell ⟨false⟩` by interchanger
   preservation) while also sending `cell ()` to `cell ⟨true⟩`, a contradiction.
4. We also verify `strict3CatToGrayCat_fullyFaithful`, confirming that `strict3CatToGrayCat` is
   indeed fully faithful as stated in MO 492406.
-/

open CategoryTheory OMA.S_mo_492406

namespace MO492406Disproof

universe u

/-! ### Section 1: Elementary strict `2`-categories `0`, `1`, `[1]`, and `square2Cat S` -/

/-- The empty strict `2`-category. -/
def empty2Cat : Strict2Cat.{u} where
  Cell0 := PEmpty.{u + 1}
  Cell1 := PEmpty.{u + 1}
  Cell2 := PEmpty.{u + 1}
  s1 := PEmpty.elim
  t1 := PEmpty.elim
  s2 := PEmpty.elim
  t2 := PEmpty.elim
  s1_s2 a := a.elim
  t1_s2 a := a.elim
  id1 := PEmpty.elim
  s1_id1 a := a.elim
  t1_id1 a := a.elim
  comp1 f _ _ := f.elim
  s1_comp1 f _ _ := f.elim
  t1_comp1 f _ _ := f.elim
  id1_comp1 a _ _ := a.elim
  comp1_id1 f _ _ := f.elim
  comp1_assoc f _ _ _ _ := f.elim
  id2 := PEmpty.elim
  s2_id2 f := f.elim
  t2_id2 f := f.elim
  vcomp a _ _ := a.elim
  s2_vcomp a _ _ := a.elim
  t2_vcomp a _ _ := a.elim
  id2_vcomp f _ _ := f.elim
  vcomp_id2 a _ _ := a.elim
  vcomp_assoc a _ _ _ _ := a.elim
  hcomp a _ _ := a.elim
  s2_hcomp a _ _ := a.elim
  t2_hcomp a _ _ := a.elim
  hcomp_id2 f _ _ _ := f.elim
  id1_hcomp a _ _ := a.elim
  hcomp_id1 a _ _ := a.elim
  hcomp_assoc a _ _ _ _ := a.elim
  hcomp_vcomp a _ _ _ _ _ _ _ _ _ := a.elim

/-- The terminal strict `2`-category. -/
def unit2Cat : Strict2Cat.{u} where
  Cell0 := PUnit.{u + 1}
  Cell1 := PUnit.{u + 1}
  Cell2 := PUnit.{u + 1}
  s1 _ := PUnit.unit
  t1 _ := PUnit.unit
  s2 _ := PUnit.unit
  t2 _ := PUnit.unit
  s1_s2 _ := rfl
  t1_s2 _ := rfl
  id1 _ := PUnit.unit
  s1_id1 _ := rfl
  t1_id1 _ := rfl
  comp1 _ _ _ := PUnit.unit
  s1_comp1 _ _ _ := rfl
  t1_comp1 _ _ _ := rfl
  id1_comp1 _ _ _ := rfl
  comp1_id1 _ _ _ := rfl
  comp1_assoc _ _ _ _ _ := rfl
  id2 _ := PUnit.unit
  s2_id2 _ := rfl
  t2_id2 _ := rfl
  vcomp _ _ _ := PUnit.unit
  s2_vcomp _ _ _ := rfl
  t2_vcomp _ _ _ := rfl
  id2_vcomp _ _ _ := rfl
  vcomp_id2 _ _ _ := rfl
  vcomp_assoc _ _ _ _ _ := rfl
  hcomp _ _ _ := PUnit.unit
  s2_hcomp _ _ _ := rfl
  t2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ _ := rfl
  id1_hcomp _ _ _ := rfl
  hcomp_id1 _ _ _ := rfl
  hcomp_assoc _ _ _ _ _ := rfl
  hcomp_vcomp _ _ _ _ _ _ _ _ _ _ := rfl

/-- `1`-cells of the walking arrow `[1]`: ordered pairs `x ≤ y` in `Bool`. -/
structure Arr1 : Type where
  src : Bool
  tgt : Bool
  le : src ≤ tgt

theorem Arr1.ext {f g : Arr1} (hs : f.src = g.src) (ht : f.tgt = g.tgt) : f = g := by
  cases f; cases g; cases hs; cases ht; rfl

/-- The unique non-identity `1`-cell `false → true` in `[1]`. -/
def arrGen : Arr1 := ⟨false, true, Bool.false_le true⟩

/-- The walking `1`-cell `[1]` as a locally discrete strict `2`-category. -/
def arrow2Cat : Strict2Cat.{u} where
  Cell0 := ULift.{u} Bool
  Cell1 := ULift.{u} Arr1
  Cell2 := ULift.{u} Arr1
  s1 f := ⟨f.down.src⟩
  t1 f := ⟨f.down.tgt⟩
  s2 a := a
  t2 a := a
  s1_s2 _ := rfl
  t1_s2 _ := rfl
  id1 x := ⟨⟨x.down, x.down, le_rfl⟩⟩
  s1_id1 _ := rfl
  t1_id1 _ := rfl
  comp1 f g h :=
    ⟨⟨f.down.src, g.down.tgt,
      le_trans f.down.le (by
        rw [show f.down.tgt = g.down.src from congrArg ULift.down h]; exact g.down.le)⟩⟩
  s1_comp1 _ _ _ := rfl
  t1_comp1 _ _ _ := rfl
  id1_comp1 a f h := congrArg ULift.up (Arr1.ext (congrArg ULift.down h) rfl)
  comp1_id1 f b h := congrArg ULift.up (Arr1.ext rfl (congrArg ULift.down h).symm)
  comp1_assoc _ _ _ _ _ := rfl
  id2 f := f
  s2_id2 _ := rfl
  t2_id2 _ := rfl
  vcomp a _ _ := a
  s2_vcomp _ _ _ := rfl
  t2_vcomp _ _ h := h
  id2_vcomp _ _ h := h
  vcomp_id2 _ _ _ := rfl
  vcomp_assoc _ _ _ _ _ := rfl
  hcomp a b h :=
    ⟨⟨a.down.src, b.down.tgt,
      le_trans a.down.le (by
        rw [show a.down.tgt = b.down.src from congrArg ULift.down h]; exact b.down.le)⟩⟩
  s2_hcomp _ _ _ := rfl
  t2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ _ := rfl
  id1_hcomp a f h := congrArg ULift.up (Arr1.ext (congrArg ULift.down h) rfl)
  hcomp_id1 f b h := congrArg ULift.up (Arr1.ext rfl (congrArg ULift.down h).symm)
  hcomp_assoc _ _ _ _ _ := rfl
  hcomp_vcomp _ _ _ _ _ _ _ _ _ _ := congrArg ULift.up (Arr1.ext rfl rfl)

/-- `1`-cells of the lax Gray square `[1] ⊗ [1]`: monotone steps in `Bool × Bool`, with two
distinct diagonal `1`-cells `(false, false) → (true, true)` indexed by `via : Bool`
(`via = false` via `(false, true)`, `via = true` via `(true, false)`). -/
structure Sq1 : Type where
  s1 : Bool
  s2 : Bool
  t1 : Bool
  t2 : Bool
  le1 : s1 ≤ t1
  le2 : s2 ≤ t2
  via : Bool
  valid : (s1 = false ∧ s2 = false ∧ t1 = true ∧ t2 = true) ∨ via = false

theorem Sq1.ext {f g : Sq1} (h1 : f.s1 = g.s1) (h2 : f.s2 = g.s2)
    (h3 : f.t1 = g.t1) (h4 : f.t2 = g.t2) (hv : f.via = g.via) : f = g := by
  cases f; cases g; cases h1; cases h2; cases h3; cases h4; cases hv; rfl

def sq1Id (x : Bool × Bool) : Sq1 :=
  ⟨x.1, x.2, x.1, x.2, le_rfl, le_rfl, false, Or.inr rfl⟩

/-- Diagonal `1`-cell `pUR : (false, false) → (false, true) → (true, true)` (`via = false`). -/
def sq1UR : Sq1 :=
  ⟨false, false, true, true, Bool.false_le true, Bool.false_le true, false,
    Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Diagonal `1`-cell `pRU : (false, false) → (true, false) → (true, true)` (`via = true`). -/
def sq1RU : Sq1 :=
  ⟨false, false, true, true, Bool.false_le true, Bool.false_le true, true,
    Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

theorem sq1RU_ne_UR : sq1RU ≠ sq1UR := by
  intro h
  exact Bool.noConfusion (congrArg Sq1.via h)

/-- Auxiliary tag for composition of `1`-cells in the lax Gray square. -/
def sq1Via (f g : Sq1) : Bool :=
  match f.s1, f.s2, g.t1, g.t2 with
  | false, false, true, true =>
    match f.t1, f.t2 with
    | false, false => g.via
    | false, true => false
    | true, false => true
    | true, true => f.via
  | _, _, _, _ => false

def sq1Comp (f g : Sq1) (h1 : f.t1 = g.s1) (h2 : f.t2 = g.s2) : Sq1 where
  s1 := f.s1
  s2 := f.s2
  t1 := g.t1
  t2 := g.t2
  le1 := le_trans f.le1 (h1 ▸ g.le1)
  le2 := le_trans f.le2 (h2 ▸ g.le2)
  via := sq1Via f g
  valid := by
    rcases f with ⟨fs1, fs2, ft1, ft2, _, _, fv, _⟩
    rcases g with ⟨gs1, gs2, gt1, gt2, _, _, gv, _⟩
    cases fs1 <;> cases fs2 <;> cases gt1 <;> cases gt2 <;> simp [sq1Via]

theorem sq1Id_comp (a : Bool × Bool) (f : Sq1) (h1 : a.1 = f.s1) (h2 : a.2 = f.s2) :
    sq1Comp (sq1Id a) f h1 h2 = f := by
  rcases a with ⟨a1, a2⟩
  rcases f with ⟨s1, s2, t1, t2, _, _, v, hv⟩
  dsimp at h1 h2; subst h1; subst h2
  refine Sq1.ext rfl rfl rfl rfl ?_
  cases a1 <;> cases a2 <;> cases t1 <;> cases t2 <;> cases v <;>
    simp only [sq1Comp, sq1Via, sq1Id] <;>
    first | rfl
          | (rcases hv with ⟨h, _, _, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, h, _, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, _, h, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, _, _, h⟩ | h <;> exact Bool.noConfusion h)

theorem sq1Comp_id (f : Sq1) (b : Bool × Bool) (h1 : f.t1 = b.1) (h2 : f.t2 = b.2) :
    sq1Comp f (sq1Id b) h1 h2 = f := by
  rcases b with ⟨b1, b2⟩
  rcases f with ⟨s1, s2, t1, t2, _, _, v, hv⟩
  dsimp at h1 h2; subst h1; subst h2
  refine Sq1.ext rfl rfl rfl rfl ?_
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> cases v <;>
    simp only [sq1Comp, sq1Via, sq1Id] <;>
    first | rfl
          | (rcases hv with ⟨h, _, _, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, h, _, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, _, h, _⟩ | h <;> exact Bool.noConfusion h)
          | (rcases hv with ⟨_, _, _, h⟩ | h <;> exact Bool.noConfusion h)

theorem sq1Comp_assoc (f g k : Sq1) (hfg1 : f.t1 = g.s1) (hfg2 : f.t2 = g.s2)
    (hgk1 : g.t1 = k.s1) (hgk2 : g.t2 = k.s2) :
    sq1Comp (sq1Comp f g hfg1 hfg2) k hgk1 hgk2 =
      sq1Comp f (sq1Comp g k hgk1 hgk2) hfg1 hfg2 := by
  refine Sq1.ext rfl rfl rfl rfl ?_
  rcases f with ⟨a1, a2, b1, b2, h1, h2, vf, _⟩
  rcases g with ⟨b1', b2', c1, c2, h3, h4, vg, _⟩
  rcases k with ⟨c1', c2', d1, d2, h5, h6, vk, _⟩
  dsimp at hfg1 hfg2 hgk1 hgk2
  subst hfg1; subst hfg2; subst hgk1; subst hgk2
  cases a1 <;> cases a2 <;> cases d1 <;> cases d2 <;> simp only [sq1Comp, sq1Via]
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    first | exact False.elim (not_lt_of_ge h3 Bool.false_lt_true)
          | exact False.elim (not_lt_of_ge h4 Bool.false_lt_true)
          | rfl

theorem sq1_eq_id_ff {f : Sq1} (h1 : f.t1 = false) (h2 : f.t2 = false) :
    f = sq1Id (false, false) := by
  rcases f with ⟨s1, s2, t1, t2, hl1, hl2, v, hv⟩
  dsimp at h1 h2; subst h1; subst h2
  cases s1 <;> cases s2 <;> cases v <;>
    first | exact False.elim (not_lt_of_ge hl1 Bool.false_lt_true)
          | exact False.elim (not_lt_of_ge hl2 Bool.false_lt_true)
          | rfl
          | (rcases hv with ⟨_, _, h, _⟩ | h <;> cases h)

theorem sq1_eq_id_tt {g : Sq1} (h1 : g.s1 = true) (h2 : g.s2 = true) :
    g = sq1Id (true, true) := by
  rcases g with ⟨s1, s2, t1, t2, hl1, hl2, v, hv⟩
  dsimp at h1 h2; subst h1; subst h2
  cases t1 <;> cases t2 <;> cases v <;>
    first | exact False.elim (not_lt_of_ge hl1 Bool.false_lt_true)
          | exact False.elim (not_lt_of_ge hl2 Bool.false_lt_true)
          | rfl
          | (rcases hv with ⟨h, _⟩ | h <;> cases h)

/-- `2`-cells of `square2Cat S`: identities `refl f` and elements `cell s : sq1UR ⇒ sq1RU`. -/
inductive Sq2 (S : Type u) : Type u
  | refl : Sq1 → Sq2 S
  | cell : S → Sq2 S

def Sq2.src {S : Type u} : Sq2 S → Sq1
  | refl f => f
  | cell _ => sq1UR

def Sq2.tgt {S : Type u} : Sq2 S → Sq1
  | refl f => f
  | cell _ => sq1RU

def Sq2.vcomp {S : Type u} : ∀ (a b : Sq2 S), a.tgt = b.src → Sq2 S
  | refl _, b, _ => b
  | cell s, refl _, _ => cell s
  | cell _, cell _, h => False.elim (sq1RU_ne_UR h)

def Sq2.hcomp {S : Type u} :
    ∀ (a b : Sq2 S), a.src.t1 = b.src.s1 → a.src.t2 = b.src.s2 → Sq2 S
  | refl f, refl g, h1, h2 => refl (sq1Comp f g h1 h2)
  | refl _, cell s, _, _ => cell s
  | cell s, refl _, _, _ => cell s
  | cell _, cell _, h1, _ => False.elim (Bool.noConfusion h1)

/-- Strict `2`-category on the lax Gray square with `S`-indexed `2`-cells `sq1UR ⇒ sq1RU`. -/
def square2Cat (S : Type u) : Strict2Cat.{u} where
  Cell0 := ULift.{u} (Bool × Bool)
  Cell1 := ULift.{u} Sq1
  Cell2 := Sq2 S
  s1 f := ⟨(f.down.s1, f.down.s2)⟩
  t1 f := ⟨(f.down.t1, f.down.t2)⟩
  s2 a := ⟨a.src⟩
  t2 a := ⟨a.tgt⟩
  s1_s2 a := by cases a <;> rfl
  t1_s2 a := by cases a <;> rfl
  id1 x := ⟨sq1Id x.down⟩
  s1_id1 x := congrArg ULift.up (Prod.ext rfl rfl)
  t1_id1 x := congrArg ULift.up (Prod.ext rfl rfl)
  comp1 f g h :=
    ⟨sq1Comp f.down g.down
      (congrArg (Prod.fst ∘ ULift.down) h) (congrArg (Prod.snd ∘ ULift.down) h)⟩
  s1_comp1 _ _ _ := rfl
  t1_comp1 _ _ _ := rfl
  id1_comp1 a f h := congrArg ULift.up
    (sq1Id_comp a.down f.down (congrArg (Prod.fst ∘ ULift.down) h)
      (congrArg (Prod.snd ∘ ULift.down) h))
  comp1_id1 f b h := congrArg ULift.up
    (sq1Comp_id f.down b.down (congrArg (Prod.fst ∘ ULift.down) h)
      (congrArg (Prod.snd ∘ ULift.down) h))
  comp1_assoc f g k _ _ := congrArg ULift.up (sq1Comp_assoc f.down g.down k.down _ _ _ _)
  id2 f := Sq2.refl f.down
  s2_id2 _ := rfl
  t2_id2 _ := rfl
  vcomp a b h := Sq2.vcomp a b (congrArg ULift.down h)
  s2_vcomp a b h := by
    cases a <;> cases b
    · exact (congrArg ULift.up (congrArg ULift.down h)).symm
    · exact (congrArg ULift.up (congrArg ULift.down h)).symm
    · rfl
    · exact False.elim (sq1RU_ne_UR (congrArg ULift.down h))
  t2_vcomp a b h := by
    cases a <;> cases b
    · rfl
    · rfl
    · exact congrArg ULift.up (congrArg ULift.down h)
    · exact False.elim (sq1RU_ne_UR (congrArg ULift.down h))
  id2_vcomp _ a _ := rfl
  vcomp_id2 a _ h := by cases a with
    | refl _ => exact congrArg Sq2.refl (congrArg ULift.down h).symm
    | cell _ => rfl
  vcomp_assoc a b c h1 _ := by
    have h1' : a.tgt = b.src := congrArg ULift.down h1
    cases a <;> cases b <;> cases c <;> try rfl
    · exact False.elim (sq1RU_ne_UR h1')
    · exact False.elim (sq1RU_ne_UR h1')
  hcomp a b h :=
    Sq2.hcomp a b (congrArg (Prod.fst ∘ ULift.down) h) (congrArg (Prod.snd ∘ ULift.down) h)
  s2_hcomp a b h := by
    have h1 : a.src.t1 = b.src.s1 := congrArg (Prod.fst ∘ ULift.down) h
    have h2 : a.src.t2 = b.src.s2 := congrArg (Prod.snd ∘ ULift.down) h
    cases a with
    | refl f =>
      cases b with
      | refl g => rfl
      | cell s =>
        obtain rfl := sq1_eq_id_ff h1 h2
        exact (congrArg ULift.up (sq1Id_comp (false, false) sq1UR rfl rfl)).symm
    | cell s =>
      cases b with
      | refl g =>
        obtain rfl := sq1_eq_id_tt h1.symm h2.symm
        exact (congrArg ULift.up (sq1Comp_id sq1UR (true, true) rfl rfl)).symm
      | cell _ => exact False.elim (Bool.noConfusion h1)
  t2_hcomp a b h := by
    have h1 : a.src.t1 = b.src.s1 := congrArg (Prod.fst ∘ ULift.down) h
    have h2 : a.src.t2 = b.src.s2 := congrArg (Prod.snd ∘ ULift.down) h
    cases a with
    | refl f =>
      cases b with
      | refl g => rfl
      | cell s =>
        obtain rfl := sq1_eq_id_ff h1 h2
        exact (congrArg ULift.up (sq1Id_comp (false, false) sq1RU rfl rfl)).symm
    | cell s =>
      cases b with
      | refl g =>
        obtain rfl := sq1_eq_id_tt h1.symm h2.symm
        exact (congrArg ULift.up (sq1Comp_id sq1RU (true, true) rfl rfl)).symm
      | cell _ => exact False.elim (Bool.noConfusion h1)
  hcomp_id2 _ _ _ _ := rfl
  id1_hcomp a α h := by
    cases α with
    | refl f =>
      exact congrArg Sq2.refl (sq1Id_comp a.down f
        (congrArg (Prod.fst ∘ ULift.down) h) (congrArg (Prod.snd ∘ ULift.down) h))
    | cell s => rfl
  hcomp_id1 α b h := by
    cases α with
    | refl f =>
      exact congrArg Sq2.refl (sq1Comp_id f b.down
        (congrArg (Prod.fst ∘ ULift.down) h) (congrArg (Prod.snd ∘ ULift.down) h))
    | cell s => rfl
  hcomp_assoc a b c h1 h2 := by
    have ha1 : a.src.t1 = b.src.s1 := congrArg (Prod.fst ∘ ULift.down) h1
    have hb1 : b.src.t1 = c.src.s1 := congrArg (Prod.fst ∘ ULift.down) h2
    cases a <;> cases b <;> cases c
    · exact congrArg Sq2.refl (sq1Comp_assoc _ _ _ _ _ _ _)
    · rfl
    · rfl
    · exact False.elim (Bool.noConfusion hb1)
    · rfl
    · exact False.elim (by
        have hg := sq1_eq_id_tt ha1.symm (congrArg (Prod.snd ∘ ULift.down) h1).symm
        rw [hg] at hb1; exact Bool.noConfusion hb1)
    · exact False.elim (Bool.noConfusion ha1)
    · exact False.elim (Bool.noConfusion ha1)
  hcomp_vcomp a1 a2 b1 b2 ha hb h1 _ _ _ := by
    have ha' : a1.tgt = a2.src := congrArg ULift.down ha
    have hb' : b1.tgt = b2.src := congrArg ULift.down hb
    have hx : a1.src.t1 = b1.src.s1 := congrArg (Prod.fst ∘ ULift.down) h1
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      first
      | exact False.elim (sq1RU_ne_UR ha')
      | exact False.elim (sq1RU_ne_UR hb')
      | exact False.elim (Bool.noConfusion hx)
      | (dsimp [Sq2.src, Sq2.tgt] at ha' hb'; subst ha'; try subst hb'
         rfl)

/-- Functorial action of a map `k : S → T` on `square2Cat`. -/
def mapSquare {S T : Type u} (k : S → T) : Strict2Functor (square2Cat S) (square2Cat T) where
  map0 x := x
  map1 f := f
  map2
    | Sq2.refl f => Sq2.refl f
    | Sq2.cell s => Sq2.cell (k s)
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 a := by cases a <;> rfl
  map_t2 a := by cases a <;> rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp a b h := by
    cases a <;> cases b <;>
      first | rfl | exact False.elim (sq1RU_ne_UR (congrArg ULift.down h))
  map_hcomp a b h := by
    cases a <;> cases b <;>
      first | rfl | exact False.elim (Bool.noConfusion (congrArg (Prod.fst ∘ ULift.down) h))

theorem ext2F {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (h0 : ∀ a, F.map0 a = G.map0 a) (h1 : ∀ f, F.map1 f = G.map1 f)
    (h2 : ∀ α, F.map2 α = G.map2 α) : F = G := by
  cases F; cases G
  have e0 := funext h0; have e1 := funext h1; have e2 := funext h2
  subst e0; subst e1; subst e2; rfl

/-! ### Section 2: Lax Gray bilinear composition and the `3`-object `Gray`-category `grayTri` -/

def emptyFrom (B : Strict2Cat.{u}) : Strict2Functor empty2Cat.{u} B where
  map0 := PEmpty.elim
  map1 := PEmpty.elim
  map2 := PEmpty.elim
  map_s1 f := f.elim
  map_t1 f := f.elim
  map_s2 a := a.elim
  map_t2 a := a.elim
  map_id1 a := a.elim
  map_comp1 f _ _ := f.elim
  map_id2 f := f.elim
  map_vcomp a _ _ := a.elim
  map_hcomp a _ _ := a.elim

def emptyLeftBilinear (B C : Strict2Cat.{u}) : LaxGrayBilinear empty2Cat.{u} B C where
  obj a _ := a.elim
  left _ := emptyFrom C
  right a := a.elim
  left_obj a _ := a.elim
  right_obj a _ := a.elim
  swap f _ := f.elim
  s2_swap f _ := f.elim
  t2_swap f _ := f.elim
  swap_id_left a _ := a.elim
  swap_id_right f _ := f.elim
  swap_comp_left f _ _ _ _ _ _ := f.elim
  swap_comp_right f _ _ _ _ _ _ := f.elim
  swap_nat_left a _ _ _ _ _ := a.elim
  swap_nat_right f _ _ _ _ _ := f.elim

def emptyRightBilinear (A C : Strict2Cat.{u}) : LaxGrayBilinear A empty2Cat.{u} C where
  obj _ b := b.elim
  left b := b.elim
  right _ := emptyFrom C
  left_obj _ b := b.elim
  right_obj _ b := b.elim
  swap _ g := g.elim
  s2_swap _ g := g.elim
  t2_swap _ g := g.elim
  swap_id_left _ g := g.elim
  swap_id_right _ b := b.elim
  swap_comp_left _ _ _ g _ _ _ := g.elim
  swap_comp_right _ g _ _ _ _ _ := g.elim
  swap_nat_left _ g _ _ _ _ := g.elim
  swap_nat_right _ b _ _ _ _ := b.elim

def unitConst (A : Strict2Cat.{u}) (a : A.Cell0) : Strict2Functor unit2Cat.{u} A where
  map0 _ := a
  map1 _ := A.id1 a
  map2 _ := A.id2 (A.id1 a)
  map_s1 _ := A.s1_id1 a
  map_t1 _ := A.t1_id1 a
  map_s2 _ := A.s2_id2 (A.id1 a)
  map_t2 _ := A.t2_id2 (A.id1 a)
  map_id1 _ := rfl
  map_comp1 _ _ _ := (A.id1_comp1 a (A.id1 a) _).symm
  map_id2 _ := rfl
  map_vcomp _ _ _ := (A.id2_vcomp (A.id1 a) (A.id2 (A.id1 a)) _).symm
  map_hcomp _ _ _ := (A.id1_hcomp a (A.id2 (A.id1 a)) _).symm

def unitLeftProd (A : Strict2Cat.{u}) : Strict2Functor (unit2Cat.{u}.prod A) A where
  map0 x := x.2
  map1 f := f.2
  map2 a := a.2
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl

def unitRightProd (A : Strict2Cat.{u}) : Strict2Functor (A.prod unit2Cat.{u}) A where
  map0 x := x.1
  map1 f := f.1
  map2 a := a.1
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl

def sqLeft (S : Type u) (b : Bool) : Strict2Functor arrow2Cat.{u} (square2Cat S) where
  map0 a := ⟨(a.down, b)⟩
  map1 f :=
    ⟨⟨f.down.src, b, f.down.tgt, b, f.down.le, le_rfl, false, Or.inr rfl⟩⟩
  map2 f :=
    Sq2.refl ⟨f.down.src, b, f.down.tgt, b, f.down.le, le_rfl, false, Or.inr rfl⟩
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 f g _ := congrArg ULift.up (by
    refine Sq1.ext rfl rfl rfl rfl ?_
    rcases f with ⟨⟨a1, a2, _⟩⟩; rcases g with ⟨⟨b1, b2, _⟩⟩
    cases b <;> cases a1 <;> cases b2 <;> rfl)
  map_id2 _ := rfl
  map_vcomp f g h := by
    have he : f = g := h
    subst he; rfl
  map_hcomp f g _ := congrArg Sq2.refl (by
    refine Sq1.ext rfl rfl rfl rfl ?_
    rcases f with ⟨⟨a1, a2, _⟩⟩; rcases g with ⟨⟨b1, b2, _⟩⟩
    cases b <;> cases a1 <;> cases b2 <;> rfl)

def sqRight (S : Type u) (a : Bool) : Strict2Functor arrow2Cat.{u} (square2Cat S) where
  map0 b := ⟨(a, b.down)⟩
  map1 g :=
    ⟨⟨a, g.down.src, a, g.down.tgt, le_rfl, g.down.le, false, Or.inr rfl⟩⟩
  map2 g :=
    Sq2.refl ⟨a, g.down.src, a, g.down.tgt, le_rfl, g.down.le, false, Or.inr rfl⟩
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 f g _ := congrArg ULift.up (by
    refine Sq1.ext rfl rfl rfl rfl ?_
    rcases f with ⟨⟨a1, a2, _⟩⟩; rcases g with ⟨⟨b1, b2, _⟩⟩
    cases a <;> cases a1 <;> cases b2 <;> rfl)
  map_id2 _ := rfl
  map_vcomp f g h := by
    have he : f = g := h
    subst he; rfl
  map_hcomp f g _ := congrArg Sq2.refl (by
    refine Sq1.ext rfl rfl rfl rfl ?_
    rcases f with ⟨⟨a1, a2, _⟩⟩; rcases g with ⟨⟨b1, b2, _⟩⟩
    cases a <;> cases a1 <;> cases b2 <;> rfl)

def arrSwap {S : Type u} (s0 : S) (f g : Arr1) : Sq2 S :=
  match f, g with
  | ⟨false, true, _⟩, ⟨false, true, _⟩ => Sq2.cell s0
  | ⟨false, false, hf⟩, ⟨gs, gt, hg⟩ => Sq2.refl ⟨false, gs, false, gt, hf, hg, false, Or.inr rfl⟩
  | ⟨true, true, hf⟩, ⟨gs, gt, hg⟩ => Sq2.refl ⟨true, gs, true, gt, hf, hg, false, Or.inr rfl⟩
  | ⟨false, true, hf⟩, ⟨false, false, hg⟩ =>
    Sq2.refl ⟨false, false, true, false, hf, hg, false, Or.inr rfl⟩
  | ⟨false, true, hf⟩, ⟨true, true, hg⟩ =>
    Sq2.refl ⟨false, true, true, true, hf, hg, false, Or.inr rfl⟩
  | ⟨true, false, hf⟩, _ => False.elim (not_lt_of_ge hf Bool.false_lt_true)
  | _, ⟨true, false, hg⟩ => False.elim (not_lt_of_ge hg Bool.false_lt_true)

/-- The canonical lax Gray bilinear map `[1] × [1] → square2Cat S` with `swap α₀ β₀ = cell s0`. -/
def arrowSquareBilinear (S : Type u) (s0 : S) :
    LaxGrayBilinear arrow2Cat.{u} arrow2Cat.{u} (square2Cat S) where
  obj a b := ⟨(a.down, b.down)⟩
  left b := sqLeft S b.down
  right a := sqRight S a.down
  left_obj _ _ := rfl
  right_obj _ _ := rfl
  swap f g := arrSwap s0 f.down g.down
  s2_swap f g := by
    rcases f with ⟨⟨fs, ft, hf⟩⟩; rcases g with ⟨⟨gs, gt, hg⟩⟩
    cases fs <;> cases ft <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | exact congrArg ULift.up (Sq1.ext rfl rfl rfl rfl rfl)
  t2_swap f g := by
    rcases f with ⟨⟨fs, ft, hf⟩⟩; rcases g with ⟨⟨gs, gt, hg⟩⟩
    cases fs <;> cases ft <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | exact congrArg ULift.up (Sq1.ext rfl rfl rfl rfl rfl)
  swap_id_left a g := by
    rcases a with ⟨a⟩; rcases g with ⟨⟨gs, gt, hg⟩⟩
    cases a <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | exact congrArg Sq2.refl (Sq1.ext rfl rfl rfl rfl rfl)
  swap_id_right f b := by
    rcases f with ⟨⟨fs, ft, hf⟩⟩; rcases b with ⟨b⟩
    cases fs <;> cases ft <;> cases b <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact congrArg Sq2.refl (Sq1.ext rfl rfl rfl rfl rfl)
  swap_comp_left f1 f2 hf g _ _ _ := by
    rcases f1 with ⟨⟨a1, a2, h1⟩⟩; rcases f2 with ⟨⟨a2', a3, h2⟩⟩
    rcases g with ⟨⟨b1, b2, hg⟩⟩
    have heq : a2 = a2' := congrArg ULift.down hf; subst heq
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;>
      first | exact False.elim (not_lt_of_ge h1 Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge h2 Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | rfl
  swap_comp_right f g1 g2 hg _ _ _ := by
    rcases f with ⟨⟨a1, a2, hf⟩⟩
    rcases g1 with ⟨⟨b1, b2, h1⟩⟩; rcases g2 with ⟨⟨b2', b3, h2⟩⟩
    have heq : b2 = b2' := congrArg ULift.down hg; subst heq
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge h1 Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge h2 Bool.false_lt_true)
            | rfl
  swap_nat_left a g _ _ _ _ := by
    rcases a with ⟨⟨fs, ft, hf⟩⟩; rcases g with ⟨⟨gs, gt, hg⟩⟩
    cases fs <;> cases ft <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | rfl
  swap_nat_right f b _ _ _ _ := by
    rcases f with ⟨⟨fs, ft, hf⟩⟩; rcases b with ⟨⟨gs, gt, hg⟩⟩
    cases fs <;> cases ft <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | rfl

/-- Three-element object type `{v0, v1, v2}` in `Type u`. -/
inductive Tri : Type u
  | v0 : Tri
  | v1 : Tri
  | v2 : Tri

def triHom (S : Type u) : Tri.{u} → Tri.{u} → Strict2Cat.{u}
  | .v0, .v0 | .v1, .v1 | .v2, .v2 => unit2Cat.{u}
  | .v0, .v1 | .v1, .v2 => arrow2Cat.{u}
  | .v0, .v2 => square2Cat S
  | .v1, .v0 | .v2, .v0 | .v2, .v1 => empty2Cat.{u}

def triComp (S : Type u) (s0 : S) :
    ∀ X Y Z : Tri.{u}, LaxGrayBilinear (triHom S X Y) (triHom S Y Z) (triHom S X Z)
  | .v0, .v0, Z => LaxGrayBilinear.ofProd (unitLeftProd (triHom S .v0 Z))
  | .v1, .v1, Z => LaxGrayBilinear.ofProd (unitLeftProd (triHom S .v1 Z))
  | .v2, .v2, Z => LaxGrayBilinear.ofProd (unitLeftProd (triHom S .v2 Z))
  | .v0, .v1, .v1 => LaxGrayBilinear.ofProd (unitRightProd arrow2Cat.{u})
  | .v0, .v2, .v2 => LaxGrayBilinear.ofProd (unitRightProd (square2Cat S))
  | .v1, .v2, .v2 => LaxGrayBilinear.ofProd (unitRightProd arrow2Cat.{u})
  | .v0, .v1, .v2 => arrowSquareBilinear S s0
  | .v0, .v1, .v0 => emptyRightBilinear arrow2Cat.{u} unit2Cat.{u}
  | .v0, .v2, .v0 => emptyRightBilinear (square2Cat S) unit2Cat.{u}
  | .v0, .v2, .v1 => emptyRightBilinear (square2Cat S) arrow2Cat.{u}
  | .v1, .v2, .v0 => emptyRightBilinear arrow2Cat.{u} empty2Cat.{u}
  | .v1, .v2, .v1 => emptyRightBilinear arrow2Cat.{u} unit2Cat.{u}
  | .v1, .v0, Z => emptyLeftBilinear (triHom S .v0 Z) (triHom S .v1 Z)
  | .v2, .v0, Z => emptyLeftBilinear (triHom S .v0 Z) (triHom S .v2 Z)
  | .v2, .v1, Z => emptyLeftBilinear (triHom S .v1 Z) (triHom S .v2 Z)

/-- The `3`-object `Gray`-category `grayTri S s0`. -/
def grayTri (S : Type u) (s0 : S) : LaxGrayCat.{u} where
  Obj := Tri.{u}
  hom := triHom S
  id X := by cases X <;> exact PUnit.unit
  comp := triComp S s0
  id_comp X Y := by
    cases X <;> cases Y <;>
      exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
        (fun f => by first | exact PEmpty.elim f | rfl)
        (fun α => by first | exact PEmpty.elim α | rfl)
  comp_id X Y := by
    cases X <;> cases Y <;>
      exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
        (fun f => by first | exact PEmpty.elim f | rfl)
        (fun α => by first | exact PEmpty.elim α | rfl)
  assoc_left_left W X Y Z g k := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim g | exact PEmpty.elim k
            | exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
                (fun f => by first | exact PEmpty.elim f | rfl)
                (fun α => by first | exact PEmpty.elim α | rfl)
  assoc_right_left W X Y Z f k := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim f | exact PEmpty.elim k
            | exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
                (fun g => by first | exact PEmpty.elim g | rfl)
                (fun α => by first | exact PEmpty.elim α | rfl)
  assoc_right_right W X Y Z f g := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g
            | exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
                (fun k => by first | exact PEmpty.elim k | rfl)
                (fun α => by first | exact PEmpty.elim α | rfl)
  assoc_swap_left W X Y Z α β k := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim α | exact PEmpty.elim β | exact PEmpty.elim k
            | rfl
            | exact ((arrowSquareBilinear S s0).swap_id_right α k).symm
  assoc_swap_right W X Y Z f β γ := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim f | exact PEmpty.elim β | exact PEmpty.elim γ
            | rfl
            | exact ((arrowSquareBilinear S s0).swap_id_left f γ).symm
  assoc_swap_mid W X Y Z α g γ := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | exact PEmpty.elim α | exact PEmpty.elim g | exact PEmpty.elim γ
            | rfl
            | exact (arrowSquareBilinear S s0).swap_id_left g γ
            | exact ((arrowSquareBilinear S s0).swap_id_right α g).symm

/-- The walking `Gray`-interchanger `walkGray` (`S = PUnit`) and its doubled target `doubleGray`
(`S = ULift Bool`, designated interchanger `⟨false⟩`). -/
abbrev walkGray : LaxGrayCat.{u} := grayTri.{u} PUnit.{u + 1} PUnit.unit

abbrev doubleGray : LaxGrayCat.{u} := grayTri.{u} (ULift.{u} Bool) ⟨false⟩

/-! ### Section 3: The non-representable twisted cocone on `(3Cat ↓ walkGray)` -/

/-- Hom-wise twist sending the unique `2`-cell `cell ()` of `walkGray.hom v0 v2` to `cell ⟨true⟩`
(distinct from the designated interchanger `cell ⟨false⟩` of `doubleGray`) and acting as the
identity on all other hom-`2`-categories. -/
def twistHom : ∀ X Y : Tri.{u}, Strict2Functor (walkGray.{u}.hom X Y) (doubleGray.{u}.hom X Y)
  | .v0, .v2 => mapSquare (fun _ => ⟨true⟩)
  | .v0, .v0 => Strict2Functor.id unit2Cat.{u}
  | .v1, .v1 => Strict2Functor.id unit2Cat.{u}
  | .v2, .v2 => Strict2Functor.id unit2Cat.{u}
  | .v0, .v1 => Strict2Functor.id arrow2Cat.{u}
  | .v1, .v2 => Strict2Functor.id arrow2Cat.{u}
  | .v1, .v0 => Strict2Functor.id empty2Cat.{u}
  | .v2, .v0 => Strict2Functor.id empty2Cat.{u}
  | .v2, .v1 => Strict2Functor.id empty2Cat.{u}

theorem twistHom_id (X : Tri.{u}) :
    (twistHom.{u} X X).map0 (walkGray.{u}.id X) = doubleGray.{u}.id X := by
  cases X <;> rfl

theorem twistHom_comp_left (X Y Z : Tri.{u}) (g : (walkGray.{u}.hom Y Z).Cell0) :
    ((walkGray.{u}.comp X Y Z).left g).comp (twistHom X Z) =
      (twistHom X Y).comp ((doubleGray.{u}.comp X Y Z).left ((twistHom Y Z).map0 g)) := by
  cases X <;> cases Y <;> cases Z <;>
    first | exact PEmpty.elim g
          | exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
              (fun f => by first | exact PEmpty.elim f | rfl)
              (fun α => by first | exact PEmpty.elim α | (cases α <;> rfl))

theorem twistHom_comp_right (X Y Z : Tri.{u}) (f : (walkGray.{u}.hom X Y).Cell0) :
    ((walkGray.{u}.comp X Y Z).right f).comp (twistHom X Z) =
      (twistHom Y Z).comp ((doubleGray.{u}.comp X Y Z).right ((twistHom X Y).map0 f)) := by
  cases X <;> cases Y <;> cases Z <;>
    first | exact PEmpty.elim f
          | exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
              (fun g => by first | exact PEmpty.elim g | rfl)
              (fun α => by first | exact PEmpty.elim α | (cases α <;> rfl))

theorem sq2_refl_inj {S : Type u} {f g : Sq1} (h : (Sq2.refl f : Sq2 S) = Sq2.refl g) : f = g := by
  cases h; rfl

theorem twistHom_swap_of_refl : ∀ (X Y Z : Tri.{u})
    (α : (walkGray.{u}.hom X Y).Cell1) (β : (walkGray.{u}.hom Y Z).Cell1)
    (w : (walkGray.{u}.hom X Z).Cell1),
    (walkGray.{u}.hom X Z).id2 w = (walkGray.{u}.comp X Y Z).swap α β →
    (twistHom X Z).map2 ((walkGray.{u}.hom X Z).id2 w) =
      (doubleGray.{u}.comp X Y Z).swap ((twistHom X Y).map1 α) ((twistHom Y Z).map1 β)
  | .v0, .v1, .v2, ⟨⟨fs, ft, hf⟩⟩, ⟨⟨gs, gt, hg⟩⟩, w, h => by
    -- Crucial case `(X, Y, Z) = (v0, v1, v2)`: `id2 w = arrSwap () α β` rules out `(α₀, β₀)`.
    change Sq2.refl w.down = arrSwap PUnit.unit ⟨fs, ft, hf⟩ ⟨gs, gt, hg⟩ at h
    change Sq2.refl w.down = arrSwap (⟨false⟩ : ULift.{u} Bool) ⟨fs, ft, hf⟩ ⟨gs, gt, hg⟩
    cases fs <;> cases ft <;> cases gs <;> cases gt <;>
      first | exact False.elim (not_lt_of_ge hf Bool.false_lt_true)
            | exact False.elim (not_lt_of_ge hg Bool.false_lt_true)
            | (dsimp [arrSwap] at h; cases h)
            | (dsimp [arrSwap] at h ⊢; exact congrArg Sq2.refl (sq2_refl_inj h))
  | .v0, .v0, .v2, _, β, w, h =>
    congrArg Sq2.refl (sq2_refl_inj (show (Sq2.refl w.down : Sq2 PUnit.{u + 1}) = Sq2.refl β.down
      from h))
  | .v0, .v2, .v2, α, _, w, h =>
    congrArg Sq2.refl (sq2_refl_inj (show (Sq2.refl w.down : Sq2 PUnit.{u + 1}) = Sq2.refl α.down
      from h))
  | .v0, .v0, .v0, _, _, _, h => h
  | .v0, .v0, .v1, _, _, _, h => h
  | .v0, .v1, .v1, _, _, _, h => h
  | .v1, .v1, .v1, _, _, _, h => h
  | .v1, .v1, .v2, _, _, _, h => h
  | .v1, .v2, .v2, _, _, _, h => h
  | .v2, .v2, .v2, _, _, _, h => h
  | .v0, .v1, .v0, _, β, _, _ => PEmpty.elim β
  | .v0, .v2, .v0, _, β, _, _ => PEmpty.elim β
  | .v0, .v2, .v1, _, β, _, _ => PEmpty.elim β
  | .v1, .v2, .v0, _, β, _, _ => PEmpty.elim β
  | .v1, .v2, .v1, _, β, _, _ => PEmpty.elim β
  | .v1, .v0, _, α, _, _, _ => PEmpty.elim α
  | .v2, .v0, _, α, _, _, _ => PEmpty.elim α
  | .v2, .v1, _, α, _, _, _ => PEmpty.elim α

/-- For any strict `3`-category `C` and `F : J(C) ⟶ walkGray`, the twisted `Gray`-functor
`twistFunctor F : J(C) ⟶ doubleGray`. -/
def twistFunctor {C : Strict3Cat.{u}}
    (F : strict3CatToGrayCat.{u}.obj C ⟶ walkGray.{u}) :
    strict3CatToGrayCat.{u}.obj C ⟶ doubleGray.{u} where
  mapObj X := F.mapObj X
  mapHom X Y := (F.mapHom X Y).comp (twistHom (F.mapObj X) (F.mapObj Y))
  map_id X :=
    (congrArg (twistHom _ _).map0 (F.map_id X)).trans (twistHom_id (F.mapObj X))
  map_comp_left X Y Z g := by
    have h1 := congrArg (fun M => M.comp (twistHom (F.mapObj X) (F.mapObj Z)))
      (F.map_comp_left X Y Z g)
    have h2 := congrArg (fun M => (F.mapHom X Y).comp M)
      (twistHom_comp_left (F.mapObj X) (F.mapObj Y) (F.mapObj Z) ((F.mapHom Y Z).map0 g))
    exact h1.trans h2
  map_comp_right X Y Z f := by
    have h1 := congrArg (fun M => M.comp (twistHom (F.mapObj X) (F.mapObj Z)))
      (F.map_comp_right X Y Z f)
    have h2 := congrArg (fun M => (F.mapHom Y Z).comp M)
      (twistHom_comp_right (F.mapObj X) (F.mapObj Y) (F.mapObj Z) ((F.mapHom X Y).map0 f))
    exact h1.trans h2
  map_swap X Y Z α β := by
    let w := (F.mapHom X Z).map1 ((C.comp X Y Z).map1 (α, β))
    have hFid : (F.mapHom X Z).map2
        (((strict3CatToGrayCat.{u}.obj C).comp X Y Z).swap α β) =
        (walkGray.{u}.hom (F.mapObj X) (F.mapObj Z)).id2 w :=
      (F.mapHom X Z).map_id2 ((C.comp X Y Z).map1 (α, β))
    have hsw : (walkGray.{u}.hom (F.mapObj X) (F.mapObj Z)).id2 w =
        (walkGray.{u}.comp (F.mapObj X) (F.mapObj Y) (F.mapObj Z)).swap
          ((F.mapHom X Y).map1 α) ((F.mapHom Y Z).map1 β) :=
      hFid.symm.trans (F.map_swap X Y Z α β)
    change (twistHom (F.mapObj X) (F.mapObj Z)).map2
      ((F.mapHom X Z).map2 (((strict3CatToGrayCat.{u}.obj C).comp X Y Z).swap α β)) = _
    rw [hFid]
    exact twistHom_swap_of_refl (F.mapObj X) (F.mapObj Y) (F.mapObj Z)
      ((F.mapHom X Y).map1 α) ((F.mapHom Y Z).map1 β) w hsw

/-- Natural cocone on `CostructuredArrow.proj strict3CatToGrayCat walkGray ⋙ strict3CatToGrayCat`
with nadir `doubleGray`. -/
def twistCocone :
    Limits.Cocone
      (CostructuredArrow.proj strict3CatToGrayCat.{u} walkGray.{u} ⋙
        strict3CatToGrayCat.{u}) where
  pt := doubleGray.{u}
  ι :=
    { app := fun j => twistFunctor j.hom
      naturality := fun {j1 j2} u => by
        have hw : strict3CatToGrayCat.{u}.map u.left ≫ j2.hom = j1.hom := CostructuredArrow.w u
        dsimp
        rw [Category.comp_id, ← hw]
        rfl }

/-! ### Section 4: Suspension strict `3`-categories and refutation of density -/

def suspHom (A : Strict2Cat.{u}) : ULift.{u} Bool → ULift.{u} Bool → Strict2Cat.{u}
  | ⟨false⟩, ⟨false⟩ => unit2Cat.{u}
  | ⟨true⟩, ⟨true⟩ => unit2Cat.{u}
  | ⟨false⟩, ⟨true⟩ => A
  | ⟨true⟩, ⟨false⟩ => empty2Cat.{u}

def suspComp (A : Strict2Cat.{u}) :
    ∀ X Y Z : ULift.{u} Bool,
      Strict2Functor ((suspHom A X Y).prod (suspHom A Y Z)) (suspHom A X Z)
  | ⟨false⟩, ⟨false⟩, Z => unitLeftProd (suspHom A ⟨false⟩ Z)
  | ⟨true⟩, ⟨true⟩, Z => unitLeftProd (suspHom A ⟨true⟩ Z)
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ => unitRightProd A
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ =>
    { map0 := fun x => x.2.elim, map1 := fun f => f.2.elim, map2 := fun a => a.2.elim
      map_s1 := fun f => f.2.elim, map_t1 := fun f => f.2.elim
      map_s2 := fun a => a.2.elim, map_t2 := fun a => a.2.elim
      map_id1 := fun x => x.2.elim, map_comp1 := fun f _ _ => f.2.elim
      map_id2 := fun f => f.2.elim, map_vcomp := fun a _ _ => a.2.elim
      map_hcomp := fun a _ _ => a.2.elim }
  | ⟨true⟩, ⟨false⟩, _ =>
    { map0 := fun x => x.1.elim, map1 := fun f => f.1.elim, map2 := fun a => a.1.elim
      map_s1 := fun f => f.1.elim, map_t1 := fun f => f.1.elim
      map_s2 := fun a => a.1.elim, map_t2 := fun a => a.1.elim
      map_id1 := fun x => x.1.elim, map_comp1 := fun f _ _ => f.1.elim
      map_id2 := fun f => f.1.elim, map_vcomp := fun a _ _ => a.1.elim
      map_hcomp := fun a _ _ => a.1.elim }

/-- Two-object suspension strict `3`-category `Σ A` of any strict `2`-category `A`. -/
def susp3Cat (A : Strict2Cat.{u}) : Strict3Cat.{u} where
  Obj := ULift.{u} Bool
  hom := suspHom A
  id
    | ⟨false⟩ => PUnit.unit
    | ⟨true⟩ => PUnit.unit
  comp := suspComp A
  id_comp X Y := by
    rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    cases x <;> cases y <;> exact ext2F (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  comp_id X Y := by
    rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    cases x <;> cases y <;>
      exact ext2F (fun a => by first | exact PEmpty.elim a | rfl)
        (fun f => by first | exact PEmpty.elim f | rfl)
        (fun α => by first | exact PEmpty.elim α | rfl)
  assoc W X Y Z := by
    rcases W with ⟨w⟩; rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
    cases w <;> cases x <;> cases y <;> cases z <;>
      exact ext2F
        (fun a => by first | exact PEmpty.elim a.1.1 | exact PEmpty.elim a.1.2
                           | exact PEmpty.elim a.2 | rfl)
        (fun f => by first | exact PEmpty.elim f.1.1 | exact PEmpty.elim f.1.2
                           | exact PEmpty.elim f.2 | rfl)
        (fun α => by first | exact PEmpty.elim α.1.1 | exact PEmpty.elim α.1.2
                           | exact PEmpty.elim α.2 | rfl)

/-- Canonical `Gray`-functor `J(Σ A) ⟶ G` picking out a strict `2`-functor `A → G.hom X₀ Y₀`. -/
def suspProbe {A : Strict2Cat.{u}} {G : LaxGrayCat.{u}} (X0 Y0 : G.Obj)
    (M : Strict2Functor A (G.hom X0 Y0)) :
    strict3CatToGrayCat.{u}.obj (susp3Cat A) ⟶ G :=
  let objFn : ULift.{u} Bool → G.Obj
    | ⟨false⟩ => X0
    | ⟨true⟩ => Y0
  let homFn : ∀ X Y : ULift.{u} Bool,
      Strict2Functor (suspHom A X Y) (G.hom (objFn X) (objFn Y))
    | ⟨false⟩, ⟨false⟩ => unitConst (G.hom X0 X0) (G.id X0)
    | ⟨true⟩, ⟨true⟩ => unitConst (G.hom Y0 Y0) (G.id Y0)
    | ⟨false⟩, ⟨true⟩ => M
    | ⟨true⟩, ⟨false⟩ => emptyFrom (G.hom Y0 X0)
  { mapObj := objFn
    mapHom := homFn
    map_id := fun X => by rcases X with ⟨x⟩; cases x <;> rfl
    map_comp_left := fun X Y Z g => by
      rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
      cases x <;> cases y <;> cases z
      · change unitConst _ _ = (unitConst _ _).comp ((G.comp X0 X0 X0).left (G.id X0))
        rw [G.comp_id]; rfl
      · have hid0 : ((G.comp X0 X0 Y0).right (G.id X0)).map0 (M.map0 g) = M.map0 g :=
          congrFun (congrArg Strict2Functor.map0 (G.id_comp X0 Y0)) (M.map0 g)
        have hobj : ((G.comp X0 X0 Y0).left (M.map0 g)).map0 (G.id X0) = M.map0 g :=
          ((G.comp X0 X0 Y0).left_obj (G.id X0) (M.map0 g)).trans
            (((G.comp X0 X0 Y0).right_obj (G.id X0) (M.map0 g)).symm.trans hid0)
        exact ext2F
          (fun _ => hobj.symm)
          (fun _ => (M.map_id1 g).trans ((congrArg (G.hom X0 Y0).id1 hobj.symm).trans
            (((G.comp X0 X0 Y0).left (M.map0 g)).map_id1 (G.id X0)).symm))
          (fun _ => (M.map_id2 (A.id1 g)).trans
            ((congrArg (G.hom X0 Y0).id2 (M.map_id1 g)).trans
              ((congrArg (fun v => (G.hom X0 Y0).id2 ((G.hom X0 Y0).id1 v)) hobj.symm).trans
                (((G.comp X0 X0 Y0).left (M.map0 g)).map_id2 _ |>.trans
                  (congrArg (G.hom X0 Y0).id2
                    (((G.comp X0 X0 Y0).left (M.map0 g)).map_id1 (G.id X0)))).symm)))
      · exact PEmpty.elim g
      · change M = M.comp ((G.comp X0 Y0 Y0).left (G.id Y0))
        rw [G.comp_id]; rfl
      · exact ext2F (fun a => a.elim) (fun f => f.elim) (fun α => α.elim)
      · exact ext2F (fun a => a.elim) (fun f => f.elim) (fun α => α.elim)
      · exact PEmpty.elim g
      · change unitConst _ _ = (unitConst _ _).comp ((G.comp Y0 Y0 Y0).left (G.id Y0))
        rw [G.comp_id]; rfl
    map_comp_right := fun X Y Z f => by
      rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
      cases x <;> cases y <;> cases z
      · change unitConst _ _ = (unitConst _ _).comp ((G.comp X0 X0 X0).right (G.id X0))
        rw [G.id_comp]; rfl
      · change M = M.comp ((G.comp X0 X0 Y0).right (G.id X0))
        rw [G.id_comp]; rfl
      · exact ext2F (fun a => a.elim) (fun g => g.elim) (fun α => α.elim)
      · have hid0 : ((G.comp X0 Y0 Y0).left (G.id Y0)).map0 (M.map0 f) = M.map0 f :=
          congrFun (congrArg Strict2Functor.map0 (G.comp_id X0 Y0)) (M.map0 f)
        have hobj : ((G.comp X0 Y0 Y0).right (M.map0 f)).map0 (G.id Y0) = M.map0 f :=
          ((G.comp X0 Y0 Y0).right_obj (M.map0 f) (G.id Y0)).trans
            (((G.comp X0 Y0 Y0).left_obj (M.map0 f) (G.id Y0)).symm.trans hid0)
        exact ext2F
          (fun _ => hobj.symm)
          (fun _ => (M.map_id1 f).trans ((congrArg (G.hom X0 Y0).id1 hobj.symm).trans
            (((G.comp X0 Y0 Y0).right (M.map0 f)).map_id1 (G.id Y0)).symm))
          (fun _ => (M.map_id2 (A.id1 f)).trans
            ((congrArg (G.hom X0 Y0).id2 (M.map_id1 f)).trans
              ((congrArg (fun v => (G.hom X0 Y0).id2 ((G.hom X0 Y0).id1 v)) hobj.symm).trans
                (((G.comp X0 Y0 Y0).right (M.map0 f)).map_id2 _ |>.trans
                  (congrArg (G.hom X0 Y0).id2
                    (((G.comp X0 Y0 Y0).right (M.map0 f)).map_id1 (G.id Y0)))).symm)))
      · exact PEmpty.elim f
      · exact PEmpty.elim f
      · exact ext2F (fun a => a.elim) (fun g => g.elim) (fun α => α.elim)
      · change unitConst _ _ = (unitConst _ _).comp ((G.comp Y0 Y0 Y0).right (G.id Y0))
        rw [G.id_comp]; rfl
    map_swap := fun X Y Z α β => by
      rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
      cases x <;> cases y <;> cases z
      · change (G.hom X0 X0).id2 ((G.hom X0 X0).id1 (G.id X0)) =
          (G.comp X0 X0 X0).swap ((G.hom X0 X0).id1 (G.id X0)) ((G.hom X0 X0).id1 (G.id X0))
        rw [(G.comp X0 X0 X0).swap_id_left, G.id_comp]; rfl
      · exact (M.map_id2 β).trans (((G.comp X0 X0 Y0).swap_id_left (G.id X0) (M.map1 β)).trans
          (congrArg (G.hom X0 Y0).id2
            (congrFun (congrArg Strict2Functor.map1 (G.id_comp X0 Y0)) (M.map1 β)))).symm
      · exact PEmpty.elim β
      · exact (M.map_id2 α).trans (((G.comp X0 Y0 Y0).swap_id_right (M.map1 α) (G.id Y0)).trans
          (congrArg (G.hom X0 Y0).id2
            (congrFun (congrArg Strict2Functor.map1 (G.comp_id X0 Y0)) (M.map1 α)))).symm
      · exact PEmpty.elim α
      · exact PEmpty.elim α
      · exact PEmpty.elim β
      · change (G.hom Y0 Y0).id2 ((G.hom Y0 Y0).id1 (G.id Y0)) =
          (G.comp Y0 Y0 Y0).swap ((G.hom Y0 Y0).id1 (G.id Y0)) ((G.hom Y0 Y0).id1 (G.id Y0))
        rw [(G.comp Y0 Y0 Y0).swap_id_left, G.id_comp]; rfl }

/-- Transport `Φ.mapHom X Y` when `Φ` fixes the objects `X` and `Y`. -/
def castMapHom (Φ : walkGray.{u} ⟶ doubleGray.{u}) {X Y : Tri.{u}}
    (hX : Φ.mapObj X = X) (hY : Φ.mapObj Y = Y) :
    Strict2Functor (walkGray.{u}.hom X Y) (doubleGray.{u}.hom X Y) :=
  match Φ.mapObj X, Φ.mapObj Y, hX, hY, Φ.mapHom X Y with
  | _, _, rfl, rfl, Ψ => Ψ

/-- Helper extracting `1`-cell action when source and target objects are fixed. -/
theorem probe_map1_eq {Φ : walkGray.{u} ⟶ doubleGray.{u}} {A : Strict2Cat.{u}}
    {X Y : Tri.{u}} (M : Strict2Functor A (walkGray.{u}.hom X Y))
    (hΦ : suspProbe X Y M ≫ Φ = twistFunctor (suspProbe X Y M))
    (hX : Φ.mapObj X = X) (hY : Φ.mapObj Y = Y) (f : A.Cell1) :
    (castMapHom Φ hX hY).map1 (M.map1 f) = (twistHom X Y).map1 (M.map1 f) := by
  have hhom : HEq ((suspProbe X Y M ≫ Φ).mapHom ⟨false⟩ ⟨true⟩)
      ((twistFunctor (suspProbe X Y M)).mapHom ⟨false⟩ ⟨true⟩) := by rw [hΦ]
  change HEq (M.comp (Φ.mapHom X Y)) (M.comp (twistHom X Y)) at hhom
  have hgen : ∀ (X' Y' : Tri.{u}) (eX : X' = X) (eY : Y' = Y)
      (Ψ : Strict2Functor (walkGray.{u}.hom X Y) (doubleGray.{u}.hom X' Y')),
      HEq (M.comp Ψ) (M.comp (twistHom X Y)) →
      (match X', Y', eX, eY, Ψ with | _, _, rfl, rfl, Ψ => Ψ).map1 (M.map1 f) =
        (twistHom X Y).map1 (M.map1 f) := by
    rintro _ _ rfl rfl Ψ h
    exact congrFun (congrArg Strict2Functor.map1 (eq_of_heq h)) f
  exact hgen _ _ hX hY (Φ.mapHom X Y) hhom

/-- Helper extracting `2`-cell action when source and target objects are fixed. -/
theorem probe_map2_eq {Φ : walkGray.{u} ⟶ doubleGray.{u}} {A : Strict2Cat.{u}}
    {X Y : Tri.{u}} (M : Strict2Functor A (walkGray.{u}.hom X Y))
    (hΦ : suspProbe X Y M ≫ Φ = twistFunctor (suspProbe X Y M))
    (hX : Φ.mapObj X = X) (hY : Φ.mapObj Y = Y) (θ : A.Cell2) :
    (castMapHom Φ hX hY).map2 (M.map2 θ) = (twistHom X Y).map2 (M.map2 θ) := by
  have hhom : HEq ((suspProbe X Y M ≫ Φ).mapHom ⟨false⟩ ⟨true⟩)
      ((twistFunctor (suspProbe X Y M)).mapHom ⟨false⟩ ⟨true⟩) := by rw [hΦ]
  change HEq (M.comp (Φ.mapHom X Y)) (M.comp (twistHom X Y)) at hhom
  have hgen : ∀ (X' Y' : Tri.{u}) (eX : X' = X) (eY : Y' = Y)
      (Ψ : Strict2Functor (walkGray.{u}.hom X Y) (doubleGray.{u}.hom X' Y')),
      HEq (M.comp Ψ) (M.comp (twistHom X Y)) →
      (match X', Y', eX, eY, Ψ with | _, _, rfl, rfl, Ψ => Ψ).map2 (M.map2 θ) =
        (twistHom X Y).map2 (M.map2 θ) := by
    rintro _ _ rfl rfl Ψ h
    exact congrFun (congrArg Strict2Functor.map2 (eq_of_heq h)) θ
  exact hgen _ _ hX hY (Φ.mapHom X Y) hhom

/-- Helper rewriting `Φ.map_swap` when `Φ` fixes the three objects `X, Y, Z`. -/
theorem map_swap_fixed (Φ : walkGray.{u} ⟶ doubleGray.{u}) {X Y Z : Tri.{u}}
    (hX : Φ.mapObj X = X) (hY : Φ.mapObj Y = Y) (hZ : Φ.mapObj Z = Z)
    (α : (walkGray.{u}.hom X Y).Cell1) (β : (walkGray.{u}.hom Y Z).Cell1) :
    (castMapHom Φ hX hZ).map2 ((walkGray.{u}.comp X Y Z).swap α β) =
      (doubleGray.{u}.comp X Y Z).swap
        ((castMapHom Φ hX hY).map1 α) ((castMapHom Φ hY hZ).map1 β) := by
  have hgen : ∀ (X' Y' Z' : Tri.{u}) (eX : X' = X) (eY : Y' = Y) (eZ : Z' = Z)
      (ΨXY : Strict2Functor (walkGray.{u}.hom X Y) (doubleGray.{u}.hom X' Y'))
      (ΨYZ : Strict2Functor (walkGray.{u}.hom Y Z) (doubleGray.{u}.hom Y' Z'))
      (ΨXZ : Strict2Functor (walkGray.{u}.hom X Z) (doubleGray.{u}.hom X' Z')),
      ΨXZ.map2 ((walkGray.{u}.comp X Y Z).swap α β) =
        (doubleGray.{u}.comp X' Y' Z').swap (ΨXY.map1 α) (ΨYZ.map1 β) →
      (match X', Z', eX, eZ, ΨXZ with | _, _, rfl, rfl, Ψ => Ψ).map2
          ((walkGray.{u}.comp X Y Z).swap α β) =
        (doubleGray.{u}.comp X Y Z).swap
          ((match X', Y', eX, eY, ΨXY with | _, _, rfl, rfl, Ψ => Ψ).map1 α)
          ((match Y', Z', eY, eZ, ΨYZ with | _, _, rfl, rfl, Ψ => Ψ).map1 β) := by
    rintro _ _ _ rfl rfl rfl _ _ _ h; exact h
  exact hgen _ _ _ hX hY hZ (Φ.mapHom X Y) (Φ.mapHom Y Z) (Φ.mapHom X Z)
    (Φ.map_swap X Y Z α β)

/-- Sanity verification: `strict3CatToGrayCat` is indeed fully faithful (as noted in MO 492406). -/
def strict3CatToGrayCatFullyFaithful : (strict3CatToGrayCat.{u}).FullyFaithful where
  preimage {C D} F :=
    { mapObj := F.mapObj
      mapHom := F.mapHom
      map_id := F.map_id
      map_comp := fun X Y Z => by
        refine ext2F ?_ ?_ ?_
        · rintro ⟨f, g⟩
          exact congrFun (congrArg Strict2Functor.map0 (F.map_comp_left X Y Z g)) f
        · rintro ⟨α, β⟩
          let A := C.hom X Y; let B := C.hom Y Z
          let A' := D.hom (F.mapObj X) (F.mapObj Y)
          let B' := D.hom (F.mapObj Y) (F.mapObj Z)
          let M : Strict2Functor (A.prod B) (C.hom X Z) := C.comp X Y Z
          let M' : Strict2Functor (A'.prod B') (D.hom (F.mapObj X) (F.mapObj Z)) :=
            D.comp (F.mapObj X) (F.mapObj Y) (F.mapObj Z)
          let FXY : Strict2Functor A A' := F.mapHom X Y
          let FYZ : Strict2Functor B B' := F.mapHom Y Z
          let FXZ : Strict2Functor (C.hom X Z) (D.hom (F.mapObj X) (F.mapObj Z)) := F.mapHom X Z
          have hp : (A.prod B).t1 (α, B.id1 (B.s1 β)) = (A.prod B).s1 (A.id1 (A.t1 α), β) :=
            Prod.ext (A.s1_id1 (A.t1 α)).symm (B.t1_id1 (B.s1 β))
          have hdecomp : (α, β) = (A.prod B).comp1 (α, B.id1 (B.s1 β)) (A.id1 (A.t1 α), β) hp :=
            Prod.ext (A.comp1_id1 α (A.t1 α) _).symm (B.id1_comp1 (B.s1 β) β _).symm
          have hL : FXZ.map1 (M.map1 (α, B.id1 (B.s1 β))) =
              M'.map1 (FXY.map1 α, B'.id1 (FYZ.map0 (B.s1 β))) :=
            congrFun (congrArg Strict2Functor.map1 (F.map_comp_left X Y Z (B.s1 β))) α
          have hR : FXZ.map1 (M.map1 (A.id1 (A.t1 α), β)) =
              M'.map1 (A'.id1 (FXY.map0 (A.t1 α)), FYZ.map1 β) :=
            congrFun (congrArg Strict2Functor.map1 (F.map_comp_right X Y Z (A.t1 α))) β
          have hlhs : FXZ.map1 (M.map1 (α, β)) = (D.hom (F.mapObj X) (F.mapObj Z)).comp1
              (FXZ.map1 (M.map1 (α, B.id1 (B.s1 β))))
              (FXZ.map1 (M.map1 (A.id1 (A.t1 α), β)))
              ((FXZ.map_t1 _).trans ((congrArg FXZ.map0
                ((M.map_t1 _).trans ((congrArg M.map0 hp).trans (M.map_s1 _).symm))).trans
                (FXZ.map_s1 _).symm)) :=
            (congrArg (fun p => FXZ.map1 (M.map1 p)) hdecomp).trans
              ((congrArg FXZ.map1 (M.map_comp1 _ _ hp)).trans (FXZ.map_comp1 _ _ _))
          have hp' : (A'.prod B').t1 (FXY.map1 α, B'.id1 (FYZ.map0 (B.s1 β))) =
              (A'.prod B').s1 (A'.id1 (FXY.map0 (A.t1 α)), FYZ.map1 β) :=
            Prod.ext ((FXY.map_t1 α).trans (A'.s1_id1 _).symm)
              ((B'.t1_id1 _).trans (FYZ.map_s1 β).symm)
          have hrhs : M'.map1 (FXY.map1 α, FYZ.map1 β) =
              (D.hom (F.mapObj X) (F.mapObj Z)).comp1
                (M'.map1 (FXY.map1 α, B'.id1 (FYZ.map0 (B.s1 β))))
                (M'.map1 (A'.id1 (FXY.map0 (A.t1 α)), FYZ.map1 β))
                ((M'.map_t1 _).trans ((congrArg M'.map0 hp').trans (M'.map_s1 _).symm)) :=
            (congrArg M'.map1 (Prod.ext (A'.comp1_id1 _ _ _).symm
              (B'.id1_comp1 _ _ _).symm)).trans (M'.map_comp1 _ _ hp')
          have hmid : ∀ {u1 u2 v1 v2 : (D.hom (F.mapObj X) (F.mapObj Z)).Cell1},
              u1 = u2 → v1 = v2 →
              ∀ (k1 : (D.hom (F.mapObj X) (F.mapObj Z)).t1 u1 =
                  (D.hom (F.mapObj X) (F.mapObj Z)).s1 v1)
                (k2 : (D.hom (F.mapObj X) (F.mapObj Z)).t1 u2 =
                  (D.hom (F.mapObj X) (F.mapObj Z)).s1 v2),
                (D.hom (F.mapObj X) (F.mapObj Z)).comp1 u1 v1 k1 =
                  (D.hom (F.mapObj X) (F.mapObj Z)).comp1 u2 v2 k2 := by
            rintro _ _ _ _ rfl rfl _ _; rfl
          exact hlhs.trans ((hmid hL hR _ _).trans hrhs.symm)
        · rintro ⟨θ, ψ⟩
          let A := C.hom X Y; let B := C.hom Y Z
          let A' := D.hom (F.mapObj X) (F.mapObj Y)
          let B' := D.hom (F.mapObj Y) (F.mapObj Z)
          let M : Strict2Functor (A.prod B) (C.hom X Z) := C.comp X Y Z
          let M' : Strict2Functor (A'.prod B') (D.hom (F.mapObj X) (F.mapObj Z)) :=
            D.comp (F.mapObj X) (F.mapObj Y) (F.mapObj Z)
          let FXY : Strict2Functor A A' := F.mapHom X Y
          let FYZ : Strict2Functor B B' := F.mapHom Y Z
          let FXZ : Strict2Functor (C.hom X Z) (D.hom (F.mapObj X) (F.mapObj Z)) := F.mapHom X Z
          have hp : (A.prod B).t1 ((A.prod B).s2 (θ, B.id2 (B.id1 (B.s1 (B.s2 ψ))))) =
              (A.prod B).s1 ((A.prod B).s2 (A.id2 (A.id1 (A.t1 (A.s2 θ))), ψ)) :=
            Prod.ext ((A.s1_id1 _).symm.trans (congrArg A.s1 (A.s2_id2 _)).symm)
              ((congrArg B.t1 (B.s2_id2 _)).trans (B.t1_id1 _))
          have hdecomp : (θ, ψ) = (A.prod B).hcomp
              (θ, B.id2 (B.id1 (B.s1 (B.s2 ψ)))) (A.id2 (A.id1 (A.t1 (A.s2 θ))), ψ) hp :=
            Prod.ext (A.hcomp_id1 θ _ _).symm (B.id1_hcomp _ ψ _).symm
          have hL : FXZ.map2 (M.map2 (θ, B.id2 (B.id1 (B.s1 (B.s2 ψ))))) =
              M'.map2 (FXY.map2 θ, B'.id2 (B'.id1 (FYZ.map0 (B.s1 (B.s2 ψ))))) :=
            congrFun (congrArg Strict2Functor.map2
              (F.map_comp_left X Y Z (B.s1 (B.s2 ψ)))) θ
          have hR : FXZ.map2 (M.map2 (A.id2 (A.id1 (A.t1 (A.s2 θ))), ψ)) =
              M'.map2 (A'.id2 (A'.id1 (FXY.map0 (A.t1 (A.s2 θ)))), FYZ.map2 ψ) :=
            congrFun (congrArg Strict2Functor.map2
              (F.map_comp_right X Y Z (A.t1 (A.s2 θ)))) ψ
          have hM : (C.hom X Z).t1 ((C.hom X Z).s2
              (M.map2 (θ, B.id2 (B.id1 (B.s1 (B.s2 ψ)))))) =
              (C.hom X Z).s1 ((C.hom X Z).s2
              (M.map2 (A.id2 (A.id1 (A.t1 (A.s2 θ))), ψ))) :=
            (congrArg (C.hom X Z).t1 (M.map_s2 _)).trans ((M.map_t1 _).trans
              ((congrArg M.map0 hp).trans ((M.map_s1 _).symm.trans
                (congrArg (C.hom X Z).s1 (M.map_s2 _)).symm)))
          have hlhs : FXZ.map2 (M.map2 (θ, ψ)) = (D.hom (F.mapObj X) (F.mapObj Z)).hcomp
              (FXZ.map2 (M.map2 (θ, B.id2 (B.id1 (B.s1 (B.s2 ψ))))))
              (FXZ.map2 (M.map2 (A.id2 (A.id1 (A.t1 (A.s2 θ))), ψ)))
              ((congrArg _ (FXZ.map_s2 _)).trans ((FXZ.map_t1 _).trans
                ((congrArg FXZ.map0 hM).trans ((FXZ.map_s1 _).symm.trans
                  (congrArg _ (FXZ.map_s2 _)).symm)))) :=
            (congrArg (fun p => FXZ.map2 (M.map2 p)) hdecomp).trans
              ((congrArg FXZ.map2 (M.map_hcomp _ _ hp)).trans (FXZ.map_hcomp _ _ _))
          have hp' : (A'.prod B').t1 ((A'.prod B').s2
              (FXY.map2 θ, B'.id2 (B'.id1 (FYZ.map0 (B.s1 (B.s2 ψ)))))) =
              (A'.prod B').s1 ((A'.prod B').s2
              (A'.id2 (A'.id1 (FXY.map0 (A.t1 (A.s2 θ)))), FYZ.map2 ψ)) :=
            Prod.ext ((congrArg A'.t1 (FXY.map_s2 θ)).trans ((FXY.map_t1 _).trans
                ((A'.s1_id1 _).symm.trans (congrArg A'.s1 (A'.s2_id2 _)).symm)))
              ((congrArg B'.t1 (B'.s2_id2 _)).trans ((B'.t1_id1 _).trans
                ((FYZ.map_s1 _).symm.trans (congrArg B'.s1 (FYZ.map_s2 ψ)).symm)))
          have hrhs : M'.map2 (FXY.map2 θ, FYZ.map2 ψ) =
              (D.hom (F.mapObj X) (F.mapObj Z)).hcomp
                (M'.map2 (FXY.map2 θ, B'.id2 (B'.id1 (FYZ.map0 (B.s1 (B.s2 ψ))))))
                (M'.map2 (A'.id2 (A'.id1 (FXY.map0 (A.t1 (A.s2 θ)))), FYZ.map2 ψ))
                ((congrArg _ (M'.map_s2 _)).trans ((M'.map_t1 _).trans
                  ((congrArg M'.map0 hp').trans ((M'.map_s1 _).symm.trans
                    (congrArg _ (M'.map_s2 _)).symm)))) :=
            (congrArg M'.map2 (Prod.ext (A'.hcomp_id1 _ _ _).symm
              (B'.id1_hcomp _ _ _).symm)).trans (M'.map_hcomp _ _ hp')
          let C' := D.hom (F.mapObj X) (F.mapObj Z)
          have hmid : ∀ {u1 u2 v1 v2 : C'.Cell2}, u1 = u2 → v1 = v2 →
              ∀ (k1 : C'.t1 (C'.s2 u1) = C'.s1 (C'.s2 v1))
                (k2 : C'.t1 (C'.s2 u2) = C'.s1 (C'.s2 v2)),
                C'.hcomp u1 v1 k1 = C'.hcomp u2 v2 k2 := by
            rintro _ _ _ _ rfl rfl _ _; rfl
          exact hlhs.trans ((hmid hL hR _ _).trans hrhs.symm) }
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Main theorem: `strict3CatToGrayCat` is not dense in any universe `u`. -/
theorem not_isDense_strict3CatToGrayCat : ¬ (strict3CatToGrayCat.{u}).IsDense := by
  intro hD
  have : strict3CatToGrayCat.{u}.IsDense := hD
  let hc := strict3CatToGrayCat.{u}.denseAtEquiv walkGray.{u}
    (strict3CatToGrayCat.{u}.denseAt walkGray.{u})
  let Φ : walkGray.{u} ⟶ doubleGray.{u} := hc.desc twistCocone.{u}
  have hΦ : ∀ {C : Strict3Cat.{u}} (F : strict3CatToGrayCat.{u}.obj C ⟶ walkGray.{u}),
      F ≫ Φ = twistFunctor F := fun F =>
    (Category.id_comp (F ≫ Φ)).symm.trans
      ((Category.assoc _ F Φ).symm.trans (hc.fac twistCocone.{u} (CostructuredArrow.mk F)))
  let p01 := suspProbe (G := walkGray.{u}) Tri.v0 Tri.v1 (Strict2Functor.id arrow2Cat.{u})
  let p12 := suspProbe (G := walkGray.{u}) Tri.v1 Tri.v2 (Strict2Functor.id arrow2Cat.{u})
  let p02 := suspProbe (G := walkGray.{u}) Tri.v0 Tri.v2
    (Strict2Functor.id (square2Cat PUnit.{u + 1}))
  have h01 := hΦ p01
  have h12 := hΦ p12
  have h02 := hΦ p02
  have hv0 : Φ.mapObj Tri.v0 = Tri.v0 :=
    congrFun (congrArg LaxGrayFunctor.mapObj h01) ⟨false⟩
  have hv1 : Φ.mapObj Tri.v1 = Tri.v1 :=
    congrFun (congrArg LaxGrayFunctor.mapObj h01) ⟨true⟩
  have hv2 : Φ.mapObj Tri.v2 = Tri.v2 :=
    congrFun (congrArg LaxGrayFunctor.mapObj h12) ⟨true⟩
  have hα : (castMapHom Φ hv0 hv1).map1 (⟨arrGen⟩ : arrow2Cat.{u}.Cell1) = ⟨arrGen⟩ :=
    probe_map1_eq (Strict2Functor.id arrow2Cat.{u}) h01 hv0 hv1 (⟨arrGen⟩ : arrow2Cat.{u}.Cell1)
  have hβ : (castMapHom Φ hv1 hv2).map1 (⟨arrGen⟩ : arrow2Cat.{u}.Cell1) = ⟨arrGen⟩ :=
    probe_map1_eq (Strict2Functor.id arrow2Cat.{u}) h12 hv1 hv2 (⟨arrGen⟩ : arrow2Cat.{u}.Cell1)
  have htrue : (castMapHom Φ hv0 hv2).map2 (Sq2.cell PUnit.unit) = Sq2.cell ⟨true⟩ :=
    probe_map2_eq (Strict2Functor.id (square2Cat PUnit.{u + 1})) h02 hv0 hv2 (Sq2.cell PUnit.unit)
  have hfalse : (castMapHom Φ hv0 hv2).map2 (Sq2.cell PUnit.unit) = Sq2.cell ⟨false⟩ := by
    have hsw := map_swap_fixed Φ hv0 hv1 hv2 (⟨arrGen⟩ : arrow2Cat.{u}.Cell1)
      (⟨arrGen⟩ : arrow2Cat.{u}.Cell1)
    rw [hα, hβ] at hsw
    exact hsw
  have hcontra : (Sq2.cell (⟨false⟩ : ULift.{u} Bool)) = Sq2.cell ⟨true⟩ :=
    hfalse.symm.trans htrue
  cases hcontra

end MO492406Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492406.main) :=
  MO492406Disproof.not_isDense_strict3CatToGrayCat
