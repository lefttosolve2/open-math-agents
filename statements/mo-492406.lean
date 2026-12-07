import Mathlib

open CategoryTheory

namespace OMA.S_mo_492406

universe u

/-- A small strict `2`-category (an object of `2Cat`), with `0`-cells `Cell0`, `1`-cells `Cell1`,
`2`-cells `Cell2`, strictly associative and unital `1`-cell composition `comp1` and vertical
`2`-cell composition `vcomp`, and strictly associative, unital, and bifunctorial horizontal
`2`-cell composition `hcomp` satisfying the strict middle-four interchange law. -/
structure Strict2Cat where
  Cell0 : Type u
  Cell1 : Type u
  Cell2 : Type u
  s1 : Cell1 → Cell0
  t1 : Cell1 → Cell0
  s2 : Cell2 → Cell1
  t2 : Cell2 → Cell1
  s1_s2 : ∀ α : Cell2, s1 (s2 α) = s1 (t2 α)
  t1_s2 : ∀ α : Cell2, t1 (s2 α) = t1 (t2 α)
  id1 : Cell0 → Cell1
  s1_id1 : ∀ a : Cell0, s1 (id1 a) = a
  t1_id1 : ∀ a : Cell0, t1 (id1 a) = a
  comp1 : ∀ (f g : Cell1), t1 f = s1 g → Cell1
  s1_comp1 : ∀ (f g : Cell1) (h : t1 f = s1 g), s1 (comp1 f g h) = s1 f
  t1_comp1 : ∀ (f g : Cell1) (h : t1 f = s1 g), t1 (comp1 f g h) = t1 g
  id1_comp1 : ∀ (a : Cell0) (f : Cell1) (h : t1 (id1 a) = s1 f), comp1 (id1 a) f h = f
  comp1_id1 : ∀ (f : Cell1) (b : Cell0) (h : t1 f = s1 (id1 b)), comp1 f (id1 b) h = f
  comp1_assoc : ∀ (f g k : Cell1) (hfg : t1 f = s1 g) (hgk : t1 g = s1 k),
    comp1 (comp1 f g hfg) k ((t1_comp1 f g hfg).trans hgk) =
      comp1 f (comp1 g k hgk) (hfg.trans (s1_comp1 g k hgk).symm)
  id2 : Cell1 → Cell2
  s2_id2 : ∀ f : Cell1, s2 (id2 f) = f
  t2_id2 : ∀ f : Cell1, t2 (id2 f) = f
  vcomp : ∀ (α β : Cell2), t2 α = s2 β → Cell2
  s2_vcomp : ∀ (α β : Cell2) (h : t2 α = s2 β), s2 (vcomp α β h) = s2 α
  t2_vcomp : ∀ (α β : Cell2) (h : t2 α = s2 β), t2 (vcomp α β h) = t2 β
  id2_vcomp : ∀ (f : Cell1) (α : Cell2) (h : t2 (id2 f) = s2 α), vcomp (id2 f) α h = α
  vcomp_id2 : ∀ (α : Cell2) (g : Cell1) (h : t2 α = s2 (id2 g)), vcomp α (id2 g) h = α
  vcomp_assoc : ∀ (α β γ : Cell2) (h1 : t2 α = s2 β) (h2 : t2 β = s2 γ),
    vcomp (vcomp α β h1) γ ((t2_vcomp α β h1).trans h2) =
      vcomp α (vcomp β γ h2) (h1.trans (s2_vcomp β γ h2).symm)
  hcomp : ∀ (α β : Cell2), t1 (s2 α) = s1 (s2 β) → Cell2
  s2_hcomp : ∀ (α β : Cell2) (h : t1 (s2 α) = s1 (s2 β)),
    s2 (hcomp α β h) = comp1 (s2 α) (s2 β) h
  t2_hcomp : ∀ (α β : Cell2) (h : t1 (s2 α) = s1 (s2 β)),
    t2 (hcomp α β h) = comp1 (t2 α) (t2 β) ((t1_s2 α).symm.trans (h.trans (s1_s2 β)))
  hcomp_id2 : ∀ (f g : Cell1) (h : t1 f = s1 g) (h' : t1 (s2 (id2 f)) = s1 (s2 (id2 g))),
    hcomp (id2 f) (id2 g) h' = id2 (comp1 f g h)
  id1_hcomp : ∀ (a : Cell0) (α : Cell2) (h : t1 (s2 (id2 (id1 a))) = s1 (s2 α)),
    hcomp (id2 (id1 a)) α h = α
  hcomp_id1 : ∀ (α : Cell2) (b : Cell0) (h : t1 (s2 α) = s1 (s2 (id2 (id1 b)))),
    hcomp α (id2 (id1 b)) h = α
  hcomp_assoc : ∀ (α β γ : Cell2) (h1 : t1 (s2 α) = s1 (s2 β)) (h2 : t1 (s2 β) = s1 (s2 γ)),
    hcomp (hcomp α β h1) γ
      ((congrArg t1 (s2_hcomp α β h1)).trans ((t1_comp1 (s2 α) (s2 β) h1).trans h2)) =
    hcomp α (hcomp β γ h2)
      (h1.trans ((s1_comp1 (s2 β) (s2 γ) h2).symm.trans (congrArg s1 (s2_hcomp β γ h2)).symm))
  hcomp_vcomp : ∀ (α1 α2 β1 β2 : Cell2) (hα : t2 α1 = s2 α2) (hβ : t2 β1 = s2 β2)
      (h1 : t1 (s2 α1) = s1 (s2 β1)) (h2 : t1 (s2 α2) = s1 (s2 β2))
      (hl : t1 (s2 (vcomp α1 α2 hα)) = s1 (s2 (vcomp β1 β2 hβ)))
      (hv : t2 (hcomp α1 β1 h1) = s2 (hcomp α2 β2 h2)),
    hcomp (vcomp α1 α2 hα) (vcomp β1 β2 hβ) hl = vcomp (hcomp α1 β1 h1) (hcomp α2 β2 h2) hv

/-- Left whiskering of a `2`-cell `β` by a `1`-cell `f` in a strict `2`-category. -/
def Strict2Cat.whiskerL (A : Strict2Cat.{u}) (f : A.Cell1) (β : A.Cell2)
    (h : A.t1 f = A.s1 (A.s2 β)) : A.Cell2 :=
  A.hcomp (A.id2 f) β ((congrArg A.t1 (A.s2_id2 f)).trans h)

/-- Right whiskering of a `2`-cell `α` by a `1`-cell `g` in a strict `2`-category. -/
def Strict2Cat.whiskerR (A : Strict2Cat.{u}) (α : A.Cell2) (g : A.Cell1)
    (h : A.t1 (A.s2 α) = A.s1 g) : A.Cell2 :=
  A.hcomp α (A.id2 g) (h.trans (congrArg A.s1 (A.s2_id2 g)).symm)

/-- A strict `2`-functor between small strict `2`-categories (a morphism in `2Cat`). -/
structure Strict2Functor (A B : Strict2Cat.{u}) where
  map0 : A.Cell0 → B.Cell0
  map1 : A.Cell1 → B.Cell1
  map2 : A.Cell2 → B.Cell2
  map_s1 : ∀ f : A.Cell1, B.s1 (map1 f) = map0 (A.s1 f)
  map_t1 : ∀ f : A.Cell1, B.t1 (map1 f) = map0 (A.t1 f)
  map_s2 : ∀ α : A.Cell2, B.s2 (map2 α) = map1 (A.s2 α)
  map_t2 : ∀ α : A.Cell2, B.t2 (map2 α) = map1 (A.t2 α)
  map_id1 : ∀ a : A.Cell0, map1 (A.id1 a) = B.id1 (map0 a)
  map_comp1 : ∀ (f g : A.Cell1) (h : A.t1 f = A.s1 g),
    map1 (A.comp1 f g h) =
      B.comp1 (map1 f) (map1 g) ((map_t1 f).trans ((congrArg map0 h).trans (map_s1 g).symm))
  map_id2 : ∀ f : A.Cell1, map2 (A.id2 f) = B.id2 (map1 f)
  map_vcomp : ∀ (α β : A.Cell2) (h : A.t2 α = A.s2 β),
    map2 (A.vcomp α β h) =
      B.vcomp (map2 α) (map2 β) ((map_t2 α).trans ((congrArg map1 h).trans (map_s2 β).symm))
  map_hcomp : ∀ (α β : A.Cell2) (h : A.t1 (A.s2 α) = A.s1 (A.s2 β)),
    map2 (A.hcomp α β h) =
      B.hcomp (map2 α) (map2 β)
        ((congrArg B.t1 (map_s2 α)).trans ((map_t1 (A.s2 α)).trans
          ((congrArg map0 h).trans ((map_s1 (A.s2 β)).symm.trans
            (congrArg B.s1 (map_s2 β)).symm))))

/-- Identity strict `2`-functor. -/
def Strict2Functor.id (A : Strict2Cat.{u}) : Strict2Functor A A where
  map0 a := a
  map1 f := f
  map2 α := α
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl

/-- Composition of strict `2`-functors (diagrammatic order: `F` then `G`). -/
def Strict2Functor.comp {A B C : Strict2Cat.{u}}
    (F : Strict2Functor A B) (G : Strict2Functor B C) : Strict2Functor A C where
  map0 a := G.map0 (F.map0 a)
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map_s1 f := (G.map_s1 (F.map1 f)).trans (congrArg G.map0 (F.map_s1 f))
  map_t1 f := (G.map_t1 (F.map1 f)).trans (congrArg G.map0 (F.map_t1 f))
  map_s2 α := (G.map_s2 (F.map2 α)).trans (congrArg G.map1 (F.map_s2 α))
  map_t2 α := (G.map_t2 (F.map2 α)).trans (congrArg G.map1 (F.map_t2 α))
  map_id1 a := (congrArg G.map1 (F.map_id1 a)).trans (G.map_id1 (F.map0 a))
  map_comp1 f g h := (congrArg G.map1 (F.map_comp1 f g h)).trans (G.map_comp1 _ _ _)
  map_id2 f := (congrArg G.map2 (F.map_id2 f)).trans (G.map_id2 (F.map1 f))
  map_vcomp α β h := (congrArg G.map2 (F.map_vcomp α β h)).trans (G.map_vcomp _ _ _)
  map_hcomp α β h := (congrArg G.map2 (F.map_hcomp α β h)).trans (G.map_hcomp _ _ _)

/-- Cartesian product `A × B` of two strict `2`-categories in `2Cat`. -/
def Strict2Cat.prod (A B : Strict2Cat.{u}) : Strict2Cat.{u} where
  Cell0 := A.Cell0 × B.Cell0
  Cell1 := A.Cell1 × B.Cell1
  Cell2 := A.Cell2 × B.Cell2
  s1 f := (A.s1 f.1, B.s1 f.2)
  t1 f := (A.t1 f.1, B.t1 f.2)
  s2 α := (A.s2 α.1, B.s2 α.2)
  t2 α := (A.t2 α.1, B.t2 α.2)
  s1_s2 α := Prod.ext (A.s1_s2 α.1) (B.s1_s2 α.2)
  t1_s2 α := Prod.ext (A.t1_s2 α.1) (B.t1_s2 α.2)
  id1 x := (A.id1 x.1, B.id1 x.2)
  s1_id1 x := Prod.ext (A.s1_id1 x.1) (B.s1_id1 x.2)
  t1_id1 x := Prod.ext (A.t1_id1 x.1) (B.t1_id1 x.2)
  comp1 f g h := (A.comp1 f.1 g.1 (congrArg Prod.fst h), B.comp1 f.2 g.2 (congrArg Prod.snd h))
  s1_comp1 f g _ := Prod.ext (A.s1_comp1 f.1 g.1 _) (B.s1_comp1 f.2 g.2 _)
  t1_comp1 f g _ := Prod.ext (A.t1_comp1 f.1 g.1 _) (B.t1_comp1 f.2 g.2 _)
  id1_comp1 a f h :=
    Prod.ext (A.id1_comp1 a.1 f.1 (congrArg Prod.fst h))
      (B.id1_comp1 a.2 f.2 (congrArg Prod.snd h))
  comp1_id1 f b h :=
    Prod.ext (A.comp1_id1 f.1 b.1 (congrArg Prod.fst h))
      (B.comp1_id1 f.2 b.2 (congrArg Prod.snd h))
  comp1_assoc f g k _ _ :=
    Prod.ext (A.comp1_assoc f.1 g.1 k.1 _ _) (B.comp1_assoc f.2 g.2 k.2 _ _)
  id2 f := (A.id2 f.1, B.id2 f.2)
  s2_id2 f := Prod.ext (A.s2_id2 f.1) (B.s2_id2 f.2)
  t2_id2 f := Prod.ext (A.t2_id2 f.1) (B.t2_id2 f.2)
  vcomp α β h := (A.vcomp α.1 β.1 (congrArg Prod.fst h), B.vcomp α.2 β.2 (congrArg Prod.snd h))
  s2_vcomp α β _ := Prod.ext (A.s2_vcomp α.1 β.1 _) (B.s2_vcomp α.2 β.2 _)
  t2_vcomp α β _ := Prod.ext (A.t2_vcomp α.1 β.1 _) (B.t2_vcomp α.2 β.2 _)
  id2_vcomp f α h :=
    Prod.ext (A.id2_vcomp f.1 α.1 (congrArg Prod.fst h))
      (B.id2_vcomp f.2 α.2 (congrArg Prod.snd h))
  vcomp_id2 α g h :=
    Prod.ext (A.vcomp_id2 α.1 g.1 (congrArg Prod.fst h))
      (B.vcomp_id2 α.2 g.2 (congrArg Prod.snd h))
  vcomp_assoc α β γ _ _ :=
    Prod.ext (A.vcomp_assoc α.1 β.1 γ.1 _ _) (B.vcomp_assoc α.2 β.2 γ.2 _ _)
  hcomp α β h := (A.hcomp α.1 β.1 (congrArg Prod.fst h), B.hcomp α.2 β.2 (congrArg Prod.snd h))
  s2_hcomp α β _ := Prod.ext (A.s2_hcomp α.1 β.1 _) (B.s2_hcomp α.2 β.2 _)
  t2_hcomp α β _ := Prod.ext (A.t2_hcomp α.1 β.1 _) (B.t2_hcomp α.2 β.2 _)
  hcomp_id2 f g h h' :=
    Prod.ext (A.hcomp_id2 f.1 g.1 (congrArg Prod.fst h) (congrArg Prod.fst h'))
      (B.hcomp_id2 f.2 g.2 (congrArg Prod.snd h) (congrArg Prod.snd h'))
  id1_hcomp a α h :=
    Prod.ext (A.id1_hcomp a.1 α.1 (congrArg Prod.fst h))
      (B.id1_hcomp a.2 α.2 (congrArg Prod.snd h))
  hcomp_id1 α b h :=
    Prod.ext (A.hcomp_id1 α.1 b.1 (congrArg Prod.fst h))
      (B.hcomp_id1 α.2 b.2 (congrArg Prod.snd h))
  hcomp_assoc α β γ _ _ :=
    Prod.ext (A.hcomp_assoc α.1 β.1 γ.1 _ _) (B.hcomp_assoc α.2 β.2 γ.2 _ _)
  hcomp_vcomp α1 α2 β1 β2 hα hβ h1 h2 hl hv :=
    Prod.ext
      (A.hcomp_vcomp α1.1 α2.1 β1.1 β2.1 (congrArg Prod.fst hα) (congrArg Prod.fst hβ)
        (congrArg Prod.fst h1) (congrArg Prod.fst h2) (congrArg Prod.fst hl)
        (congrArg Prod.fst hv))
      (B.hcomp_vcomp α1.2 α2.2 β1.2 β2.2 (congrArg Prod.snd hα) (congrArg Prod.snd hβ)
        (congrArg Prod.snd h1) (congrArg Prod.snd h2) (congrArg Prod.snd hl)
        (congrArg Prod.snd hv))

/-- Left slice inclusion `A → A × B` at a fixed `0`-cell `b : B.Cell0`. -/
def Strict2Functor.inl (A B : Strict2Cat.{u}) (b : B.Cell0) : Strict2Functor A (A.prod B) where
  map0 a := (a, b)
  map1 f := (f, B.id1 b)
  map2 α := (α, B.id2 (B.id1 b))
  map_s1 _ := Prod.ext rfl (B.s1_id1 b)
  map_t1 _ := Prod.ext rfl (B.t1_id1 b)
  map_s2 _ := Prod.ext rfl (B.s2_id2 (B.id1 b))
  map_t2 _ := Prod.ext rfl (B.t2_id2 (B.id1 b))
  map_id1 _ := rfl
  map_comp1 _ _ _ := Prod.ext rfl (B.id1_comp1 b (B.id1 b) _).symm
  map_id2 _ := rfl
  map_vcomp _ _ _ := Prod.ext rfl (B.id2_vcomp (B.id1 b) (B.id2 (B.id1 b)) _).symm
  map_hcomp _ _ _ := Prod.ext rfl (B.id1_hcomp b (B.id2 (B.id1 b)) _).symm

/-- Right slice inclusion `B → A × B` at a fixed `0`-cell `a : A.Cell0`. -/
def Strict2Functor.inr (A B : Strict2Cat.{u}) (a : A.Cell0) : Strict2Functor B (A.prod B) where
  map0 b := (a, b)
  map1 g := (A.id1 a, g)
  map2 β := (A.id2 (A.id1 a), β)
  map_s1 _ := Prod.ext (A.s1_id1 a) rfl
  map_t1 _ := Prod.ext (A.t1_id1 a) rfl
  map_s2 _ := Prod.ext (A.s2_id2 (A.id1 a)) rfl
  map_t2 _ := Prod.ext (A.t2_id2 (A.id1 a)) rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := Prod.ext (A.id1_comp1 a (A.id1 a) _).symm rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := Prod.ext (A.id2_vcomp (A.id1 a) (A.id2 (A.id1 a)) _).symm rfl
  map_hcomp _ _ _ := Prod.ext (A.id1_hcomp a (A.id2 (A.id1 a)) _).symm rfl

/-- Cartesian product `F × G : A × B → A' × B'` of two strict `2`-functors. -/
def Strict2Functor.prodMap {A A' B B' : Strict2Cat.{u}}
    (F : Strict2Functor A A') (G : Strict2Functor B B') :
    Strict2Functor (A.prod B) (A'.prod B') where
  map0 x := (F.map0 x.1, G.map0 x.2)
  map1 f := (F.map1 f.1, G.map1 f.2)
  map2 α := (F.map2 α.1, G.map2 α.2)
  map_s1 f := Prod.ext (F.map_s1 f.1) (G.map_s1 f.2)
  map_t1 f := Prod.ext (F.map_t1 f.1) (G.map_t1 f.2)
  map_s2 α := Prod.ext (F.map_s2 α.1) (G.map_s2 α.2)
  map_t2 α := Prod.ext (F.map_t2 α.1) (G.map_t2 α.2)
  map_id1 x := Prod.ext (F.map_id1 x.1) (G.map_id1 x.2)
  map_comp1 f g h :=
    Prod.ext (F.map_comp1 f.1 g.1 (congrArg Prod.fst h))
      (G.map_comp1 f.2 g.2 (congrArg Prod.snd h))
  map_id2 f := Prod.ext (F.map_id2 f.1) (G.map_id2 f.2)
  map_vcomp α β h :=
    Prod.ext (F.map_vcomp α.1 β.1 (congrArg Prod.fst h))
      (G.map_vcomp α.2 β.2 (congrArg Prod.snd h))
  map_hcomp α β h :=
    Prod.ext (F.map_hcomp α.1 β.1 (congrArg Prod.fst h))
      (G.map_hcomp α.2 β.2 (congrArg Prod.snd h))

/-- Associator `(A × B) × C → A × (B × C)` for the cartesian product on `2Cat`. -/
def Strict2Cat.prodAssoc (A B C : Strict2Cat.{u}) :
    Strict2Functor ((A.prod B).prod C) (A.prod (B.prod C)) where
  map0 x := (x.1.1, (x.1.2, x.2))
  map1 f := (f.1.1, (f.1.2, f.2))
  map2 α := (α.1.1, (α.1.2, α.2))
  map_s1 _ := rfl
  map_t1 _ := rfl
  map_s2 _ := rfl
  map_t2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl

/-- Universal representation of a strict `2`-functor `A ⊗ B → C` out of the lax Gray tensor product
`A ⊗ B` on `2Cat`: strict `2`-functors `left b : A → C` (`- ⊗ b`) and `right a : B → C` (`a ⊗ -`)
agreeing on `0`-cells `obj a b`, together with lax interchanger `2`-cells
`swap f g : (s1 f ⊗ g) ≫₁ (f ⊗ t1 g) ⇒ (f ⊗ s1 g) ≫₁ (t1 f ⊗ g)` satisfying unitality, `1`-cell
pasting, and `2`-cell naturality in both arguments. -/
structure LaxGrayBilinear (A B C : Strict2Cat.{u}) where
  obj : A.Cell0 → B.Cell0 → C.Cell0
  left : B.Cell0 → Strict2Functor A C
  right : A.Cell0 → Strict2Functor B C
  left_obj : ∀ (a : A.Cell0) (b : B.Cell0), (left b).map0 a = obj a b
  right_obj : ∀ (a : A.Cell0) (b : B.Cell0), (right a).map0 b = obj a b
  swap : A.Cell1 → B.Cell1 → C.Cell2
  s2_swap : ∀ (f : A.Cell1) (g : B.Cell1),
    C.s2 (swap f g) =
      C.comp1 ((right (A.s1 f)).map1 g) ((left (B.t1 g)).map1 f)
        (((right (A.s1 f)).map_t1 g).trans ((right_obj (A.s1 f) (B.t1 g)).trans
          ((left_obj (A.s1 f) (B.t1 g)).symm.trans ((left (B.t1 g)).map_s1 f).symm)))
  t2_swap : ∀ (f : A.Cell1) (g : B.Cell1),
    C.t2 (swap f g) =
      C.comp1 ((left (B.s1 g)).map1 f) ((right (A.t1 f)).map1 g)
        (((left (B.s1 g)).map_t1 f).trans ((left_obj (A.t1 f) (B.s1 g)).trans
          ((right_obj (A.t1 f) (B.s1 g)).symm.trans ((right (A.t1 f)).map_s1 g).symm)))
  swap_id_left : ∀ (a : A.Cell0) (g : B.Cell1),
    swap (A.id1 a) g = C.id2 ((right a).map1 g)
  swap_id_right : ∀ (f : A.Cell1) (b : B.Cell0),
    swap f (B.id1 b) = C.id2 ((left b).map1 f)
  swap_comp_left : ∀ (f1 f2 : A.Cell1) (hf : A.t1 f1 = A.s1 f2) (g : B.Cell1)
      (h1 : C.t1 (C.s2 (swap f1 g)) = C.s1 ((left (B.t1 g)).map1 f2))
      (h2 : C.t1 ((left (B.s1 g)).map1 f1) = C.s1 (C.s2 (swap f2 g)))
      (hv : C.t2 (C.whiskerR (swap f1 g) ((left (B.t1 g)).map1 f2) h1) =
        C.s2 (C.whiskerL ((left (B.s1 g)).map1 f1) (swap f2 g) h2)),
    swap (A.comp1 f1 f2 hf) g =
      C.vcomp (C.whiskerR (swap f1 g) ((left (B.t1 g)).map1 f2) h1)
        (C.whiskerL ((left (B.s1 g)).map1 f1) (swap f2 g) h2) hv
  swap_comp_right : ∀ (f : A.Cell1) (g1 g2 : B.Cell1) (hg : B.t1 g1 = B.s1 g2)
      (h1 : C.t1 ((right (A.s1 f)).map1 g1) = C.s1 (C.s2 (swap f g2)))
      (h2 : C.t1 (C.s2 (swap f g1)) = C.s1 ((right (A.t1 f)).map1 g2))
      (hv : C.t2 (C.whiskerL ((right (A.s1 f)).map1 g1) (swap f g2) h1) =
        C.s2 (C.whiskerR (swap f g1) ((right (A.t1 f)).map1 g2) h2)),
    swap f (B.comp1 g1 g2 hg) =
      C.vcomp (C.whiskerL ((right (A.s1 f)).map1 g1) (swap f g2) h1)
        (C.whiskerR (swap f g1) ((right (A.t1 f)).map1 g2) h2) hv
  swap_nat_left : ∀ (α : A.Cell2) (g : B.Cell1)
      (h1 : C.t1 ((right (A.s1 (A.s2 α))).map1 g) = C.s1 (C.s2 ((left (B.t1 g)).map2 α)))
      (hv1 : C.t2 (C.whiskerL ((right (A.s1 (A.s2 α))).map1 g) ((left (B.t1 g)).map2 α) h1) =
        C.s2 (swap (A.t2 α) g))
      (h2 : C.t1 (C.s2 ((left (B.s1 g)).map2 α)) = C.s1 ((right (A.t1 (A.s2 α))).map1 g))
      (hv2 : C.t2 (swap (A.s2 α) g) =
        C.s2 (C.whiskerR ((left (B.s1 g)).map2 α) ((right (A.t1 (A.s2 α))).map1 g) h2)),
    C.vcomp (C.whiskerL ((right (A.s1 (A.s2 α))).map1 g) ((left (B.t1 g)).map2 α) h1)
        (swap (A.t2 α) g) hv1 =
      C.vcomp (swap (A.s2 α) g)
        (C.whiskerR ((left (B.s1 g)).map2 α) ((right (A.t1 (A.s2 α))).map1 g) h2) hv2
  swap_nat_right : ∀ (f : A.Cell1) (β : B.Cell2)
      (h1 : C.t1 (C.s2 ((right (A.s1 f)).map2 β)) = C.s1 ((left (B.t1 (B.s2 β))).map1 f))
      (hv1 : C.t2 (C.whiskerR ((right (A.s1 f)).map2 β) ((left (B.t1 (B.s2 β))).map1 f) h1) =
        C.s2 (swap f (B.t2 β)))
      (h2 : C.t1 ((left (B.s1 (B.s2 β))).map1 f) = C.s1 (C.s2 ((right (A.t1 f)).map2 β)))
      (hv2 : C.t2 (swap f (B.s2 β)) =
        C.s2 (C.whiskerL ((left (B.s1 (B.s2 β))).map1 f) ((right (A.t1 f)).map2 β) h2)),
    C.vcomp (C.whiskerR ((right (A.s1 f)).map2 β) ((left (B.t1 (B.s2 β))).map1 f) h1)
        (swap f (B.t2 β)) hv1 =
      C.vcomp (swap f (B.s2 β))
        (C.whiskerL ((left (B.s1 (B.s2 β))).map1 f) ((right (A.t1 f)).map2 β) h2) hv2

/-- Precomposition of a strict `2`-functor `M : A × B → C` with the canonical lax monoidal
comparison `A ⊗ B → A × B` from `(2Cat, ⊗)` to `(2Cat, ×)`. -/
def LaxGrayBilinear.ofProd {A B C : Strict2Cat.{u}} (M : Strict2Functor (A.prod B) C) :
    LaxGrayBilinear A B C where
  obj a b := M.map0 (a, b)
  left b := (Strict2Functor.inl A B b).comp M
  right a := (Strict2Functor.inr A B a).comp M
  left_obj _ _ := rfl
  right_obj _ _ := rfl
  swap f g := C.id2 (M.map1 (f, g))
  s2_swap f g :=
    (C.s2_id2 (M.map1 (f, g))).trans
      ((congrArg M.map1 (Prod.ext
        (A.id1_comp1 (A.s1 f) f (A.t1_id1 (A.s1 f))).symm
        (B.comp1_id1 g (B.t1 g) (B.s1_id1 (B.t1 g)).symm).symm)).trans
        (M.map_comp1 (A.id1 (A.s1 f), g) (f, B.id1 (B.t1 g))
          (Prod.ext (A.t1_id1 (A.s1 f)) (B.s1_id1 (B.t1 g)).symm)))
  t2_swap f g :=
    (C.t2_id2 (M.map1 (f, g))).trans
      ((congrArg M.map1 (Prod.ext
        (A.comp1_id1 f (A.t1 f) (A.s1_id1 (A.t1 f)).symm).symm
        (B.id1_comp1 (B.s1 g) g (B.t1_id1 (B.s1 g))).symm)).trans
        (M.map_comp1 (f, B.id1 (B.s1 g)) (A.id1 (A.t1 f), g)
          (Prod.ext (A.s1_id1 (A.t1 f)).symm (B.t1_id1 (B.s1 g)))))
  swap_id_left _ _ := rfl
  swap_id_right _ _ := rfl
  swap_comp_left f1 f2 hf g h1 h2 hv :=
    have vcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t2 u1 = C.s2 v1) (k2 : C.t2 u2 = C.s2 v2),
        C.vcomp u1 v1 k1 = C.vcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    let e := M.map1 (A.comp1 f1 f2 hf, g)
    have hp1 : (A.prod B).t1 (f1, g) = (A.prod B).s1 (f2, B.id1 (B.t1 g)) :=
      Prod.ext hf (B.s1_id1 (B.t1 g)).symm
    have hp2 : (A.prod B).t1 (f1, B.id1 (B.s1 g)) = (A.prod B).s1 (f2, g) :=
      Prod.ext hf (B.t1_id1 (B.s1 g))
    have hw1 : C.whiskerR (C.id2 (M.map1 (f1, g))) (M.map1 (f2, B.id1 (B.t1 g))) h1 =
        C.id2 e :=
      (C.hcomp_id2 _ _ ((M.map_t1 _).trans ((congrArg M.map0 hp1).trans (M.map_s1 _).symm))
        _).trans (congrArg C.id2 ((M.map_comp1 (f1, g) (f2, B.id1 (B.t1 g)) hp1).symm.trans
          (congrArg M.map1 (Prod.ext rfl (B.comp1_id1 g (B.t1 g) (B.s1_id1 (B.t1 g)).symm)))))
    have hw2 : C.whiskerL (M.map1 (f1, B.id1 (B.s1 g))) (C.id2 (M.map1 (f2, g))) h2 =
        C.id2 e :=
      (C.hcomp_id2 _ _ ((M.map_t1 _).trans ((congrArg M.map0 hp2).trans (M.map_s1 _).symm))
        _).trans (congrArg C.id2 ((M.map_comp1 (f1, B.id1 (B.s1 g)) (f2, g) hp2).symm.trans
          (congrArg M.map1 (Prod.ext rfl (B.id1_comp1 (B.s1 g) g (B.t1_id1 (B.s1 g)))))))
    ((vcEq hw1 hw2 hv ((C.t2_id2 e).trans (C.s2_id2 e).symm)).trans (C.id2_vcomp e _ _)).symm
  swap_comp_right f g1 g2 hg h1 h2 hv :=
    have vcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t2 u1 = C.s2 v1) (k2 : C.t2 u2 = C.s2 v2),
        C.vcomp u1 v1 k1 = C.vcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    let e := M.map1 (f, B.comp1 g1 g2 hg)
    have hp1 : (A.prod B).t1 (A.id1 (A.s1 f), g1) = (A.prod B).s1 (f, g2) :=
      Prod.ext (A.t1_id1 (A.s1 f)) hg
    have hp2 : (A.prod B).t1 (f, g1) = (A.prod B).s1 (A.id1 (A.t1 f), g2) :=
      Prod.ext (A.s1_id1 (A.t1 f)).symm hg
    have hw1 : C.whiskerL (M.map1 (A.id1 (A.s1 f), g1)) (C.id2 (M.map1 (f, g2))) h1 =
        C.id2 e :=
      (C.hcomp_id2 _ _ ((M.map_t1 _).trans ((congrArg M.map0 hp1).trans (M.map_s1 _).symm))
        _).trans (congrArg C.id2 ((M.map_comp1 (A.id1 (A.s1 f), g1) (f, g2) hp1).symm.trans
          (congrArg M.map1 (Prod.ext (A.id1_comp1 (A.s1 f) f (A.t1_id1 (A.s1 f))) rfl))))
    have hw2 : C.whiskerR (C.id2 (M.map1 (f, g1))) (M.map1 (A.id1 (A.t1 f), g2)) h2 =
        C.id2 e :=
      (C.hcomp_id2 _ _ ((M.map_t1 _).trans ((congrArg M.map0 hp2).trans (M.map_s1 _).symm))
        _).trans (congrArg C.id2 ((M.map_comp1 (f, g1) (A.id1 (A.t1 f), g2) hp2).symm.trans
          (congrArg M.map1 (Prod.ext (A.comp1_id1 f (A.t1 f) (A.s1_id1 (A.t1 f)).symm) rfl))))
    ((vcEq hw1 hw2 hv ((C.t2_id2 e).trans (C.s2_id2 e).symm)).trans (C.id2_vcomp e _ _)).symm
  swap_nat_left α g h1 hv1 h2 hv2 :=
    have vcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t2 u1 = C.s2 v1) (k2 : C.t2 u2 = C.s2 v2),
        C.vcomp u1 v1 k1 = C.vcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    have hcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t1 (C.s2 u1) = C.s1 (C.s2 v1)) (k2 : C.t1 (C.s2 u2) = C.s1 (C.s2 v2)),
        C.hcomp u1 v1 k1 = C.hcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    have hp1 : ((A.prod B).t1 ((A.prod B).s2 (A.id2 (A.id1 (A.s1 (A.s2 α))), B.id2 g))) =
        (A.prod B).s1 ((A.prod B).s2 (α, B.id2 (B.id1 (B.t1 g)))) :=
      Prod.ext ((congrArg A.t1 (A.s2_id2 _)).trans (A.t1_id1 _))
        ((congrArg B.t1 (B.s2_id2 g)).trans
          ((B.s1_id1 _).symm.trans (congrArg B.s1 (B.s2_id2 _)).symm))
    have hp2 : ((A.prod B).t1 ((A.prod B).s2 (α, B.id2 (B.id1 (B.s1 g))))) =
        (A.prod B).s1 ((A.prod B).s2 (A.id2 (A.id1 (A.t1 (A.s2 α))), B.id2 g)) :=
      Prod.ext ((A.s1_id1 _).symm.trans (congrArg A.s1 (A.s2_id2 _)).symm)
        ((congrArg B.t1 (B.s2_id2 _)).trans
          ((B.t1_id1 _).trans (congrArg B.s1 (B.s2_id2 g)).symm))
    have hL : C.whiskerL (M.map1 (A.id1 (A.s1 (A.s2 α)), g))
        (M.map2 (α, B.id2 (B.id1 (B.t1 g)))) h1 = M.map2 (α, B.id2 g) :=
      (hcEq (M.map_id2 (A.id1 (A.s1 (A.s2 α)), g)).symm rfl _ _).trans
        ((M.map_hcomp _ _ hp1).symm.trans
          (congrArg M.map2 (Prod.ext (A.id1_hcomp _ α _) (B.hcomp_id1 (B.id2 g) _ _))))
    have hR : C.whiskerR (M.map2 (α, B.id2 (B.id1 (B.s1 g))))
        (M.map1 (A.id1 (A.t1 (A.s2 α)), g)) h2 = M.map2 (α, B.id2 g) :=
      (hcEq rfl (M.map_id2 (A.id1 (A.t1 (A.s2 α)), g)).symm _ _).trans
        ((M.map_hcomp _ _ hp2).symm.trans
          (congrArg M.map2 (Prod.ext (A.hcomp_id1 α _ _) (B.id1_hcomp _ (B.id2 g) _))))
    (vcEq hL rfl hv1 ((M.map_t2 (α, B.id2 g)).trans
        ((congrArg (fun y => M.map1 (A.t2 α, y)) (B.t2_id2 g)).trans (C.s2_id2 _).symm))).trans
      ((C.vcomp_id2 _ _ _).trans ((C.id2_vcomp _ _
        ((C.t2_id2 _).trans ((congrArg (fun y => M.map1 (A.s2 α, y)) (B.s2_id2 g)).symm.trans
          (M.map_s2 (α, B.id2 g)).symm))).symm.trans (vcEq rfl hR.symm _ hv2)))
  swap_nat_right f β h1 hv1 h2 hv2 :=
    have vcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t2 u1 = C.s2 v1) (k2 : C.t2 u2 = C.s2 v2),
        C.vcomp u1 v1 k1 = C.vcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    have hcEq : ∀ {u1 u2 v1 v2 : C.Cell2}, u1 = u2 → v1 = v2 →
        ∀ (k1 : C.t1 (C.s2 u1) = C.s1 (C.s2 v1)) (k2 : C.t1 (C.s2 u2) = C.s1 (C.s2 v2)),
        C.hcomp u1 v1 k1 = C.hcomp u2 v2 k2 :=
      fun hu hv => Eq.casesOn hu (Eq.casesOn hv (fun _ _ => rfl))
    have hp1 : ((A.prod B).t1 ((A.prod B).s2 (A.id2 (A.id1 (A.s1 f)), β))) =
        (A.prod B).s1 ((A.prod B).s2 (A.id2 f, B.id2 (B.id1 (B.t1 (B.s2 β))))) :=
      Prod.ext ((congrArg A.t1 (A.s2_id2 _)).trans
          ((A.t1_id1 _).trans (congrArg A.s1 (A.s2_id2 f)).symm))
        ((B.s1_id1 _).symm.trans (congrArg B.s1 (B.s2_id2 _)).symm)
    have hp2 : ((A.prod B).t1 ((A.prod B).s2 (A.id2 f, B.id2 (B.id1 (B.s1 (B.s2 β)))))) =
        (A.prod B).s1 ((A.prod B).s2 (A.id2 (A.id1 (A.t1 f)), β)) :=
      Prod.ext ((congrArg A.t1 (A.s2_id2 f)).trans
          ((A.s1_id1 _).symm.trans (congrArg A.s1 (A.s2_id2 _)).symm))
        ((congrArg B.t1 (B.s2_id2 _)).trans (B.t1_id1 _))
    have hL : C.whiskerR (M.map2 (A.id2 (A.id1 (A.s1 f)), β))
        (M.map1 (f, B.id1 (B.t1 (B.s2 β)))) h1 = M.map2 (A.id2 f, β) :=
      (hcEq rfl (M.map_id2 (f, B.id1 (B.t1 (B.s2 β)))).symm _ _).trans
        ((M.map_hcomp _ _ hp1).symm.trans
          (congrArg M.map2 (Prod.ext (A.id1_hcomp _ (A.id2 f) _) (B.hcomp_id1 β _ _))))
    have hR : C.whiskerL (M.map1 (f, B.id1 (B.s1 (B.s2 β))))
        (M.map2 (A.id2 (A.id1 (A.t1 f)), β)) h2 = M.map2 (A.id2 f, β) :=
      (hcEq (M.map_id2 (f, B.id1 (B.s1 (B.s2 β)))).symm rfl _ _).trans
        ((M.map_hcomp _ _ hp2).symm.trans
          (congrArg M.map2 (Prod.ext (A.hcomp_id1 (A.id2 f) _ _) (B.id1_hcomp _ β _))))
    (vcEq hL rfl hv1 ((M.map_t2 (A.id2 f, β)).trans
        ((congrArg (fun x => M.map1 (x, B.t2 β)) (A.t2_id2 f)).trans (C.s2_id2 _).symm))).trans
      ((C.vcomp_id2 _ _ _).trans ((C.id2_vcomp _ _
        ((C.t2_id2 _).trans ((congrArg (fun x => M.map1 (x, B.s2 β)) (A.s2_id2 f)).symm.trans
          (M.map_s2 (A.id2 f, β)).symm))).symm.trans (vcEq rfl hR.symm _ hv2)))

/-- A small strict `3`-category (an object of `3Cat`): a category enriched in `(2Cat, ×)`. -/
structure Strict3Cat where
  Obj : Type u
  hom : Obj → Obj → Strict2Cat.{u}
  id : ∀ X : Obj, (hom X X).Cell0
  comp : ∀ X Y Z : Obj, Strict2Functor ((hom X Y).prod (hom Y Z)) (hom X Z)
  id_comp : ∀ X Y : Obj,
    (Strict2Functor.inr (hom X X) (hom X Y) (id X)).comp (comp X X Y) =
      Strict2Functor.id (hom X Y)
  comp_id : ∀ X Y : Obj,
    (Strict2Functor.inl (hom X Y) (hom Y Y) (id Y)).comp (comp X Y Y) =
      Strict2Functor.id (hom X Y)
  assoc : ∀ W X Y Z : Obj,
    ((comp W X Y).prodMap (Strict2Functor.id (hom Y Z))).comp (comp W Y Z) =
      (Strict2Cat.prodAssoc (hom W X) (hom X Y) (hom Y Z)).comp
        (((Strict2Functor.id (hom W X)).prodMap (comp X Y Z)).comp (comp W X Z))

/-- A strict `3`-functor between small strict `3`-categories (a morphism in `3Cat`). -/
structure Strict3Functor (C D : Strict3Cat.{u}) where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ X Y : C.Obj, Strict2Functor (C.hom X Y) (D.hom (mapObj X) (mapObj Y))
  map_id : ∀ X : C.Obj, (mapHom X X).map0 (C.id X) = D.id (mapObj X)
  map_comp : ∀ X Y Z : C.Obj,
    (C.comp X Y Z).comp (mapHom X Z) =
      ((mapHom X Y).prodMap (mapHom Y Z)).comp (D.comp (mapObj X) (mapObj Y) (mapObj Z))

/-- The category `3Cat` of small strict `3`-categories and strict `3`-functors. -/
instance instCategoryStrict3Cat : Category Strict3Cat.{u} where
  Hom := Strict3Functor
  id C :=
    { mapObj := fun X => X
      mapHom := fun X Y => Strict2Functor.id (C.hom X Y)
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  comp F G :=
    { mapObj := fun X => G.mapObj (F.mapObj X)
      mapHom := fun X Y => (F.mapHom X Y).comp (G.mapHom (F.mapObj X) (F.mapObj Y))
      map_id := fun X =>
        (congrArg (G.mapHom _ _).map0 (F.map_id X)).trans (G.map_id (F.mapObj X))
      map_comp := fun X Y Z =>
        (congrArg (fun H => H.comp (G.mapHom (F.mapObj X) (F.mapObj Z))) (F.map_comp X Y Z)).trans
          (congrArg (fun H => ((F.mapHom X Y).prodMap (F.mapHom Y Z)).comp H)
            (G.map_comp (F.mapObj X) (F.mapObj Y) (F.mapObj Z))) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A small `Gray`-category (an object of `GrayCat`): a category enriched in `(2Cat, ⊗)` where
`⊗` is the lax Gray tensor product on `2Cat`. -/
structure LaxGrayCat where
  Obj : Type u
  hom : Obj → Obj → Strict2Cat.{u}
  id : ∀ X : Obj, (hom X X).Cell0
  comp : ∀ X Y Z : Obj, LaxGrayBilinear (hom X Y) (hom Y Z) (hom X Z)
  id_comp : ∀ X Y : Obj, (comp X X Y).right (id X) = Strict2Functor.id (hom X Y)
  comp_id : ∀ X Y : Obj, (comp X Y Y).left (id Y) = Strict2Functor.id (hom X Y)
  assoc_left_left : ∀ (W X Y Z : Obj) (g : (hom X Y).Cell0) (k : (hom Y Z).Cell0),
    ((comp W X Y).left g).comp ((comp W Y Z).left k) =
      (comp W X Z).left ((comp X Y Z).obj g k)
  assoc_right_left : ∀ (W X Y Z : Obj) (f : (hom W X).Cell0) (k : (hom Y Z).Cell0),
    ((comp W X Y).right f).comp ((comp W Y Z).left k) =
      ((comp X Y Z).left k).comp ((comp W X Z).right f)
  assoc_right_right : ∀ (W X Y Z : Obj) (f : (hom W X).Cell0) (g : (hom X Y).Cell0),
    ((comp X Y Z).right g).comp ((comp W X Z).right f) =
      (comp W Y Z).right ((comp W X Y).obj f g)
  assoc_swap_left : ∀ (W X Y Z : Obj) (α : (hom W X).Cell1) (β : (hom X Y).Cell1)
      (k : (hom Y Z).Cell0),
    ((comp W Y Z).left k).map2 ((comp W X Y).swap α β) =
      (comp W X Z).swap α (((comp X Y Z).left k).map1 β)
  assoc_swap_right : ∀ (W X Y Z : Obj) (f : (hom W X).Cell0) (β : (hom X Y).Cell1)
      (γ : (hom Y Z).Cell1),
    ((comp W X Z).right f).map2 ((comp X Y Z).swap β γ) =
      (comp W Y Z).swap (((comp W X Y).right f).map1 β) γ
  assoc_swap_mid : ∀ (W X Y Z : Obj) (α : (hom W X).Cell1) (g : (hom X Y).Cell0)
      (γ : (hom Y Z).Cell1),
    (comp W Y Z).swap (((comp W X Y).left g).map1 α) γ =
      (comp W X Z).swap α (((comp X Y Z).right g).map1 γ)

/-- A `Gray`-functor between small `Gray`-categories (a `(2Cat, ⊗)`-enriched functor, i.e., a
morphism in `GrayCat`). -/
structure LaxGrayFunctor (G H : LaxGrayCat.{u}) where
  mapObj : G.Obj → H.Obj
  mapHom : ∀ X Y : G.Obj, Strict2Functor (G.hom X Y) (H.hom (mapObj X) (mapObj Y))
  map_id : ∀ X : G.Obj, (mapHom X X).map0 (G.id X) = H.id (mapObj X)
  map_comp_left : ∀ (X Y Z : G.Obj) (g : (G.hom Y Z).Cell0),
    ((G.comp X Y Z).left g).comp (mapHom X Z) =
      (mapHom X Y).comp ((H.comp (mapObj X) (mapObj Y) (mapObj Z)).left ((mapHom Y Z).map0 g))
  map_comp_right : ∀ (X Y Z : G.Obj) (f : (G.hom X Y).Cell0),
    ((G.comp X Y Z).right f).comp (mapHom X Z) =
      (mapHom Y Z).comp ((H.comp (mapObj X) (mapObj Y) (mapObj Z)).right ((mapHom X Y).map0 f))
  map_swap : ∀ (X Y Z : G.Obj) (α : (G.hom X Y).Cell1) (β : (G.hom Y Z).Cell1),
    (mapHom X Z).map2 ((G.comp X Y Z).swap α β) =
      (H.comp (mapObj X) (mapObj Y) (mapObj Z)).swap ((mapHom X Y).map1 α) ((mapHom Y Z).map1 β)

/-- The category `GrayCat` of small `Gray`-categories and `Gray`-functors. -/
instance instCategoryLaxGrayCat : Category LaxGrayCat.{u} where
  Hom := LaxGrayFunctor
  id G :=
    { mapObj := fun X => X
      mapHom := fun X Y => Strict2Functor.id (G.hom X Y)
      map_id := fun _ => rfl
      map_comp_left := fun _ _ _ _ => rfl
      map_comp_right := fun _ _ _ _ => rfl
      map_swap := fun _ _ _ _ _ => rfl }
  comp F E :=
    { mapObj := fun X => E.mapObj (F.mapObj X)
      mapHom := fun X Y => (F.mapHom X Y).comp (E.mapHom (F.mapObj X) (F.mapObj Y))
      map_id := fun X =>
        (congrArg (E.mapHom _ _).map0 (F.map_id X)).trans (E.map_id (F.mapObj X))
      map_comp_left := fun X Y Z g =>
        (congrArg (fun M => M.comp (E.mapHom (F.mapObj X) (F.mapObj Z)))
          (F.map_comp_left X Y Z g)).trans
          (congrArg (fun M => (F.mapHom X Y).comp M)
            (E.map_comp_left (F.mapObj X) (F.mapObj Y) (F.mapObj Z) ((F.mapHom Y Z).map0 g)))
      map_comp_right := fun X Y Z f =>
        (congrArg (fun M => M.comp (E.mapHom (F.mapObj X) (F.mapObj Z)))
          (F.map_comp_right X Y Z f)).trans
          (congrArg (fun M => (F.mapHom Y Z).comp M)
            (E.map_comp_right (F.mapObj X) (F.mapObj Y) (F.mapObj Z) ((F.mapHom X Y).map0 f)))
      map_swap := fun X Y Z α β =>
        (congrArg (E.mapHom _ _).map2 (F.map_swap X Y Z α β)).trans
          (E.map_swap _ _ _ ((F.mapHom X Y).map1 α) ((F.mapHom Y Z).map1 β)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The canonical change-of-enrichment functor `3Cat ⥤ GrayCat` induced by the canonical lax
monoidal functor `(2Cat, ⊗) → (2Cat, ×)`. -/
def strict3CatToGrayCat : Strict3Cat.{u} ⥤ LaxGrayCat.{u} where
  obj C :=
    have mkEq : ∀ {A B : Strict2Cat.{u}} {F G : Strict2Functor A B},
        (∀ a, F.map0 a = G.map0 a) → (∀ f, F.map1 f = G.map1 f) →
        (∀ α, F.map2 α = G.map2 α) → F = G :=
      fun {_ _ H K} h0 h1 h2 =>
        match H, K, funext h0, funext h1, funext h2 with
        | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩,
          rfl, rfl, rfl => rfl
    { Obj := C.Obj
      hom := C.hom
      id := C.id
      comp := fun X Y Z => LaxGrayBilinear.ofProd (C.comp X Y Z)
      id_comp := C.id_comp
      comp_id := C.comp_id
      assoc_left_left := fun W X Y Z g k =>
        let hA := C.assoc W X Y Z
        mkEq
          (fun f => congrFun (congrArg Strict2Functor.map0 hA) ((f, g), k))
          (fun α => (congrFun (congrArg Strict2Functor.map1 hA)
              ((α, (C.hom X Y).id1 g), (C.hom Y Z).id1 k)).trans
            (congrArg (fun u => (C.comp W X Z).map1 (α, u)) ((C.comp X Y Z).map_id1 (g, k))))
          (fun θ => (congrFun (congrArg Strict2Functor.map2 hA)
              ((θ, (C.hom X Y).id2 ((C.hom X Y).id1 g)),
                (C.hom Y Z).id2 ((C.hom Y Z).id1 k))).trans
            (congrArg (fun u => (C.comp W X Z).map2 (θ, u))
              (((C.comp X Y Z).map_id2 ((C.hom X Y).id1 g, (C.hom Y Z).id1 k)).trans
                (congrArg (C.hom X Z).id2 ((C.comp X Y Z).map_id1 (g, k))))))
      assoc_right_left := fun W X Y Z f k =>
        let hA := C.assoc W X Y Z
        mkEq
          (fun g => congrFun (congrArg Strict2Functor.map0 hA) ((f, g), k))
          (fun β => congrFun (congrArg Strict2Functor.map1 hA)
            (((C.hom W X).id1 f, β), (C.hom Y Z).id1 k))
          (fun ψ => congrFun (congrArg Strict2Functor.map2 hA)
            (((C.hom W X).id2 ((C.hom W X).id1 f), ψ),
              (C.hom Y Z).id2 ((C.hom Y Z).id1 k)))
      assoc_right_right := fun W X Y Z f g =>
        let hA := (C.assoc W X Y Z).symm
        mkEq
          (fun k => congrFun (congrArg Strict2Functor.map0 hA) ((f, g), k))
          (fun γ => (congrFun (congrArg Strict2Functor.map1 hA)
              (((C.hom W X).id1 f, (C.hom X Y).id1 g), γ)).trans
            (congrArg (fun u => (C.comp W Y Z).map1 (u, γ)) ((C.comp W X Y).map_id1 (f, g))))
          (fun ω => (congrFun (congrArg Strict2Functor.map2 hA)
              (((C.hom W X).id2 ((C.hom W X).id1 f),
                (C.hom X Y).id2 ((C.hom X Y).id1 g)), ω)).trans
            (congrArg (fun u => (C.comp W Y Z).map2 (u, ω))
              (((C.comp W X Y).map_id2 ((C.hom W X).id1 f, (C.hom X Y).id1 g)).trans
                (congrArg (C.hom W Y).id2 ((C.comp W X Y).map_id1 (f, g))))))
      assoc_swap_left := fun W X Y Z α β k =>
        have h1 : (C.comp W Y Z).map1 ((C.comp W X Y).map1 (α, β), (C.hom Y Z).id1 k) =
            (C.comp W X Z).map1 (α, (C.comp X Y Z).map1 (β, (C.hom Y Z).id1 k)) :=
          congrFun (congrArg Strict2Functor.map1 (C.assoc W X Y Z))
            ((α, β), (C.hom Y Z).id1 k)
        ((C.comp W Y Z).map_id2 ((C.comp W X Y).map1 (α, β), (C.hom Y Z).id1 k)).trans
          (congrArg (C.hom W Z).id2 h1)
      assoc_swap_right := fun W X Y Z f β γ =>
        have h1 : (C.comp W X Z).map1 ((C.hom W X).id1 f, (C.comp X Y Z).map1 (β, γ)) =
            (C.comp W Y Z).map1 ((C.comp W X Y).map1 ((C.hom W X).id1 f, β), γ) :=
          congrFun (congrArg Strict2Functor.map1 (C.assoc W X Y Z).symm)
            (((C.hom W X).id1 f, β), γ)
        ((C.comp W X Z).map_id2 ((C.hom W X).id1 f, (C.comp X Y Z).map1 (β, γ))).trans
          (congrArg (C.hom W Z).id2 h1)
      assoc_swap_mid := fun W X Y Z α g γ =>
        have h1 : (C.comp W Y Z).map1 ((C.comp W X Y).map1 (α, (C.hom X Y).id1 g), γ) =
            (C.comp W X Z).map1 (α, (C.comp X Y Z).map1 ((C.hom X Y).id1 g, γ)) :=
          congrFun (congrArg Strict2Functor.map1 (C.assoc W X Y Z))
            ((α, (C.hom X Y).id1 g), γ)
        congrArg (C.hom W Z).id2 h1 }
  map {C D} F :=
    have mkEq : ∀ {A B : Strict2Cat.{u}} {H K : Strict2Functor A B},
        (∀ a, H.map0 a = K.map0 a) → (∀ f, H.map1 f = K.map1 f) →
        (∀ α, H.map2 α = K.map2 α) → H = K :=
      fun {_ _ H K} h0 h1 h2 =>
        match H, K, funext h0, funext h1, funext h2 with
        | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩,
          rfl, rfl, rfl => rfl
    { mapObj := F.mapObj
      mapHom := F.mapHom
      map_id := F.map_id
      map_comp_left := fun X Y Z g =>
        let hF := F.map_comp X Y Z
        mkEq
          (fun f => congrFun (congrArg Strict2Functor.map0 hF) (f, g))
          (fun α => (congrFun (congrArg Strict2Functor.map1 hF) (α, (C.hom Y Z).id1 g)).trans
            (congrArg (fun v => (D.comp _ _ _).map1 ((F.mapHom X Y).map1 α, v))
              ((F.mapHom Y Z).map_id1 g)))
          (fun θ => (congrFun (congrArg Strict2Functor.map2 hF)
              (θ, (C.hom Y Z).id2 ((C.hom Y Z).id1 g))).trans
            (congrArg (fun v => (D.comp _ _ _).map2 ((F.mapHom X Y).map2 θ, v))
              (((F.mapHom Y Z).map_id2 ((C.hom Y Z).id1 g)).trans
                (congrArg (D.hom _ _).id2 ((F.mapHom Y Z).map_id1 g)))))
      map_comp_right := fun X Y Z f =>
        let hF := F.map_comp X Y Z
        mkEq
          (fun g => congrFun (congrArg Strict2Functor.map0 hF) (f, g))
          (fun β => (congrFun (congrArg Strict2Functor.map1 hF) ((C.hom X Y).id1 f, β)).trans
            (congrArg (fun u => (D.comp _ _ _).map1 (u, (F.mapHom Y Z).map1 β))
              ((F.mapHom X Y).map_id1 f)))
          (fun ψ => (congrFun (congrArg Strict2Functor.map2 hF)
              ((C.hom X Y).id2 ((C.hom X Y).id1 f), ψ)).trans
            (congrArg (fun u => (D.comp _ _ _).map2 (u, (F.mapHom Y Z).map2 ψ))
              (((F.mapHom X Y).map_id2 ((C.hom X Y).id1 f)).trans
                (congrArg (D.hom _ _).id2 ((F.mapHom X Y).map_id1 f)))))
      map_swap := fun X Y Z α β =>
        ((F.mapHom X Z).map_id2 ((C.comp X Y Z).map1 (α, β))).trans
          (congrArg (D.hom _ _).id2
            (congrFun (congrArg Strict2Functor.map1 (F.map_comp X Y Z)) (α, β))) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Is `3Cat` a dense full subcategory of `GrayCat` via the canonical change-of-enrichment functor
induced by `(2Cat, ⊗) → (2Cat, ×)`? -/
theorem main : (strict3CatToGrayCat.{u}).IsDense := by
  sorry

end OMA.S_mo_492406
