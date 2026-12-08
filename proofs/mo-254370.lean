import OMAStatements.S_mo_254370

open CategoryTheory Bicategory OMA.S_mo_254370
namespace OMA.PullbackExample

structure Tagged.{w,v,u} (V : Type v) (W : Type w) (T : Type u) where
  val : T

abbrev NBox.{w,v,u} := Tagged PUnit.{v+1} PUnit.{w+1} PUnit.{u+1}
abbrev Line.{w,v,u} := Tagged PUnit.{v+1} PUnit.{w+1} (ULift.{u} (Fin 2))

universe w v u
instance natStruct : CategoryStruct.{v} NBox.{w,v,u} where
  Hom _ _ := ULift.{v} Nat
  id _ := ⟨0⟩
  comp f g := ⟨f.down + g.down⟩

abbrev wt {a b : NBox.{w,v,u}} (f : a ⟶ b) : Nat := f.down

instance natHom (a b : NBox.{w,v,u}) : Category.{w} (a ⟶ b) where
  Hom f g := ULift.{w} (PLift (wt f ≤ wt g))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance natThin {a b : NBox.{w,v,u}} (f g : a ⟶ b) : Subsingleton (f ⟶ g) := inferInstanceAs (Subsingleton (ULift.{w} (PLift (wt f ≤ wt g))))

instance natBicat : Bicategory.{w,v} NBox.{w,v,u} where
  toCategoryStruct := natStruct
  homCategory := natHom
  whiskerLeft f _ _ η := ⟨⟨Nat.add_le_add_left η.down.down (wt f)⟩⟩
  whiskerRight η h := ⟨⟨Nat.add_le_add_right η.down.down (wt h)⟩⟩
  associator f g h := eqToIso (congrArg ULift.up (Nat.add_assoc (wt f) (wt g) (wt h)))
  leftUnitor f := eqToIso (congrArg ULift.up (Nat.zero_add (wt f)))
  rightUnitor f := eqToIso (congrArg ULift.up (Nat.add_zero (wt f)))
  whiskerLeft_id := by intros; apply Subsingleton.elim
  whiskerLeft_comp := by intros; apply Subsingleton.elim
  id_whiskerLeft := by intros; apply Subsingleton.elim
  comp_whiskerLeft := by intros; apply Subsingleton.elim
  id_whiskerRight := by intros; apply Subsingleton.elim
  comp_whiskerRight := by intros; apply Subsingleton.elim
  whiskerRight_id := by intros; apply Subsingleton.elim
  whiskerRight_comp := by intros; apply Subsingleton.elim
  whisker_assoc := by intros; apply Subsingleton.elim
  whisker_exchange := by intros; apply Subsingleton.elim
  pentagon := by intros; apply Subsingleton.elim
  triangle := by intros; apply Subsingleton.elim

instance natStrict : Bicategory.Strict NBox.{w,v,u} where
  id_comp f := congrArg ULift.up (Nat.zero_add (wt f))
  comp_id f := congrArg ULift.up (Nat.add_zero (wt f))
  assoc f g h := congrArg ULift.up (Nat.add_assoc (wt f) (wt g) (wt h))
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance natObjThin : Subsingleton NBox.{w,v,u} := ⟨fun ⟨a⟩ ⟨b⟩ => congrArg Tagged.mk (Subsingleton.elim a b)⟩

def star : NBox.{w,v,u} := ⟨PUnit.unit⟩
def leCell {a b : NBox.{w,v,u}} {f g : a ⟶ b} (h : wt f ≤ wt g) : f ⟶ g := ⟨⟨h⟩⟩
theorem cellLE {a b : NBox.{w,v,u}} {f g : a ⟶ b} (h : f ⟶ g) : wt f ≤ wt g := h.down.down

def thinIso {a b : NBox.{w,v,u}} {f g : a ⟶ b} (h : wt f = wt g) : f ≅ g where
  hom := leCell h.le
  inv := leCell h.ge
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

def half : LaxFunctor NBox.{w,v,u} NBox.{w,v,u} where
  obj _ := star
  map f := ⟨wt f / 2⟩
  map₂ η := leCell (by have := cellLE η; change _ / 2 ≤ _ / 2; omega)
  map₂_id := by intros; apply Subsingleton.elim
  map₂_comp := by intros; apply Subsingleton.elim
  mapId _ := leCell (by change 0 ≤ 0 / 2; omega)
  mapComp f g := leCell (by change wt f / 2 + wt g / 2 ≤ (wt f + wt g) / 2; omega)
  mapComp_naturality_left := by intros; apply Subsingleton.elim
  mapComp_naturality_right := by intros; apply Subsingleton.elim
  map₂_associator := by intros; apply Subsingleton.elim
  map₂_leftUnitor := by intros; apply Subsingleton.elim
  map₂_rightUnitor := by intros; apply Subsingleton.elim

def zeroFun {A : Type u} [Bicategory.{w,v} A] : LaxFunctor A NBox.{w,v,u} where
  obj _ := star
  map _ := ⟨0⟩
  map₂ _ := leCell le_rfl
  map₂_id := by intros; apply Subsingleton.elim
  map₂_comp := by intros; apply Subsingleton.elim
  mapId _ := leCell le_rfl
  mapComp _ _ := leCell le_rfl
  mapComp_naturality_left := by intros; apply Subsingleton.elim
  mapComp_naturality_right := by intros; apply Subsingleton.elim
  map₂_associator := by intros; apply Subsingleton.elim
  map₂_leftUnitor := by intros; apply Subsingleton.elim
  map₂_rightUnitor := by intros; apply Subsingleton.elim

abbrev zLeg := zeroFun (A := NBox.{w,v,u})

theorem half_not_pseudo : ¬ Nonempty half.{w,v,u}.PseudoCore := by
  rintro ⟨h⟩
  let one : (star.{w,v,u} ⟶ star.{w,v,u}) := ⟨1⟩
  have hh := cellLE (h.mapCompIso one one).hom
  change (1 + 1) / 2 ≤ 1 / 2 + 1 / 2 at hh
  omega

theorem zero_pseudo : Nonempty zLeg.{w,v,u}.PseudoCore := by
  refine ⟨{ mapIdIso := fun _ => thinIso rfl, mapCompIso := fun _ _ => thinIso rfl,
            mapIdIso_inv := by intros; apply Subsingleton.elim,
            mapCompIso_inv := by intros; apply Subsingleton.elim }⟩

instance cellThin {a b a' b' : NBox.{w,v,u}} (f : a ⟶ b) (g : a' ⟶ b') :
    Subsingleton (CellOver f g) := by
  constructor
  rintro ⟨rfl,rfl,h⟩ ⟨p,q,k⟩
  exact congrArg (fun h : f ⟶ g => CellOver.ofHom h) (Subsingleton.elim h k)

def cellOfLE {a b a' b' : NBox.{w,v,u}} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : wt f ≤ wt g) : CellOver f g := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim b b'
  exact CellOver.ofHom (leCell h)

theorem cellInvEq {a b a' b' : NBox.{w,v,u}} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : CellOver f g) (hi : h.IsInvertible) : wt f = wt g := by
  rcases h with ⟨rfl,rfl,h⟩
  change IsIso h at hi
  obtain ⟨k, -⟩ := hi.out
  exact Nat.le_antisymm (cellLE h) (cellLE k)

theorem cellInvOfEq {a b a' b' : NBox.{w,v,u}} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : CellOver f g) (e : wt f = wt g) : h.IsInvertible := by
  rcases h with ⟨rfl,rfl,h⟩
  change IsIso h
  have hh : h = (thinIso e).hom := Subsingleton.elim _ _
  rw [hh]
  exact (thinIso e).isIso_hom

theorem thinIcon {A : Type u} [Bicategory.{w,v} A] {F G : LaxFunctor A NBox.{w,v,u}}
    (α : IconCells F G) : IsIcon F G α := by
  exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ _ _ _ _ => Subsingleton.elim _ _⟩

def iconOfLE {A : Type u} [Bicategory.{w,v} A] {F G : LaxFunctor A NBox.{w,v,u}}
    (h : ∀ (a b : A) (f : a ⟶ b), wt (F.map f) ≤ wt (G.map f)) : Icon F G :=
  ⟨fun a b f => cellOfLE (h a b f), thinIcon _⟩

abbrev ix (a : Line.{w,v,u}) : Nat := a.val.down.val

instance lineStruct : CategoryStruct.{v} Line.{w,v,u} where
  Hom a b := ULift.{v} (PLift (ix a ≤ ix b))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

instance lineThin (a b : Line.{w,v,u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift.{v} (PLift (ix a ≤ ix b))))

instance lineHom (a b : Line.{w,v,u}) : Category.{w} (a ⟶ b) where
  Hom _ _ := PUnit.{w+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance lineBicat : Bicategory.{w,v} Line.{w,v,u} where
  toCategoryStruct := lineStruct
  homCategory := lineHom
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := eqToIso (Subsingleton.elim _ _)
  leftUnitor _ := eqToIso (Subsingleton.elim _ _)
  rightUnitor _ := eqToIso (Subsingleton.elim _ _)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

def lo : Line.{w,v,u} := ⟨⟨0⟩⟩
def up : Line.{w,v,u} := ⟨⟨1⟩⟩
def arrow : lo.{w,v,u} ⟶ up.{w,v,u} := ⟨⟨Nat.zero_le _⟩⟩

def walk : LaxFunctor Line.{w,v,u} NBox.{w,v,u} where
  obj _ := star
  map {a b} _ := ⟨ix b - ix a⟩
  map₂ _ := leCell le_rfl
  map₂_id := by intros; apply Subsingleton.elim
  map₂_comp := by intros; apply Subsingleton.elim
  mapId a := leCell (by change 0 ≤ ix a - ix a; omega)
  mapComp {a b c} f g := leCell (by
    have hf : ix a ≤ ix b := f.down.down
    have hg : ix b ≤ ix c := g.down.down
    change (ix b - ix a) + (ix c - ix b) ≤ ix c - ix a
    omega)
  mapComp_naturality_left := by intros; apply Subsingleton.elim
  mapComp_naturality_right := by intros; apply Subsingleton.elim
  map₂_associator := by intros; apply Subsingleton.elim
  map₂_leftUnitor := by intros; apply Subsingleton.elim
  map₂_rightUnitor := by intros; apply Subsingleton.elim

abbrev zWalk := zeroFun (A := Line.{w,v,u})

theorem walk_eq (a b : Line.{w,v,u}) (f : a ⟶ b) :
    wt ((walk.comp half).map f) = wt ((zWalk.comp zLeg).map f) := by
  have hb := b.val.down.isLt
  change (ix b - ix a) / 2 = 0
  change ix b < 2 at hb
  omega

def walkCone : ConeData half.{w,v,u} zLeg Line.{w,v,u} :=
  ⟨walk, zWalk, fun a b f => cellOfLE (walk_eq a b f).le⟩

theorem walkPseudo : IsPseudoCone half.{w,v,u} zLeg walkCone :=
  ⟨thinIcon _, fun a b f => cellInvOfEq _ (walk_eq a b f)⟩

def constAt {P : Type u} [Bicategory.{w,v} P] (x : P) : LaxFunctor Line.{w,v,u} P where
  obj _ := x
  map _ := 𝟙 x
  map₂ _ := 𝟙 (𝟙 x)
  map₂_id := by intros; rfl
  map₂_comp := by intros; simp
  mapId _ := 𝟙 (𝟙 x)
  mapComp _ _ := (λ_ (𝟙 x)).hom
  mapComp_naturality_left := by intros; simp
  mapComp_naturality_right := by intros; simp
  map₂_associator := by intros; bicategory
  map₂_leftUnitor := by intros; bicategory
  map₂_rightUnitor := by intros; bicategory

theorem id_zero {P : Type u} [Bicategory.{w,v} P] (p : LaxFunctor P NBox.{w,v,u}) (x : P) :
    wt (p.map (𝟙 x)) = 0 := by
  have h := cellLE (p.mapComp (𝟙 x) (𝟙 x) ≫ p.map₂ (λ_ (𝟙 x)).hom)
  change wt (p.map (𝟙 x)) + wt (p.map (𝟙 x)) ≤ wt (p.map (𝟙 x)) at h
  omega

theorem objects_eq {P : Type u} [Bicategory.{w,v} P] {s : ConeData half.{w,v,u} zLeg P}
    (hs : IsBipullback half zLeg s) (x y : P) : x = y := by
  let H := constAt x
  let K := constAt y
  let m : ConeHom half zLeg (precomposeCone half zLeg s H)
      (precomposeCone half zLeg s K) :=
    ⟨⟨iconOfLE (by intro a b f; change wt (s.1.map (𝟙 x)) ≤ wt (s.1.map (𝟙 y)); rw [id_zero, id_zero]),
      iconOfLE (by intro a b f; change wt (s.2.1.map (𝟙 x)) ≤ wt (s.2.1.map (𝟙 y)); rw [id_zero, id_zero])⟩,
      fun a b f => Subsingleton.elim _ _⟩
  obtain ⟨α, _, _⟩ := (hs.2 Line.{w,v,u} lineBicat).2 H K m
  exact (α.val lo lo (𝟙 lo)).1

theorem no_pullback : ¬ (∃ (P : Type u) (bP : Bicategory.{w,v} P),
    letI : Bicategory.{w,v} P := bP
    ∃ s : ConeData half.{w,v,u} zLeg P, IsBipullback half zLeg s) := by
  rintro ⟨P, bP, s, hs⟩
  letI : Bicategory.{w,v} P := bP
  obtain ⟨H, m, hm, _⟩ := (hs.2 Line.{w,v,u} lineBicat).1 walkCone walkPseudo
  have impossible (x : P) (g : x ⟶ x) (hg : wt (s.1.map g) = 1) : False := by
    have h₁ := cellLE (s.1.mapComp g g)
    change wt (s.1.map g) + wt (s.1.map g) ≤ wt (s.1.map (g ≫ g)) at h₁
    have h₂ := cellInvEq (s.2.2 x x (g ≫ g)) (hs.1.2 x x (g ≫ g))
    change wt (s.1.map (g ≫ g)) / 2 = 0 at h₂
    omega
  have h := cellInvEq (m.val.1.val lo up arrow) (hm lo up arrow)
  change wt (s.1.map (H.map arrow)) = wt (walk.map arrow.{w,v,u}) at h
  have hn : wt (walk.map arrow.{w,v,u}) = 1 := by change (1 : Nat) - 0 = 1; omega
  rw [hn] at h
  have e := objects_eq hs (H.obj lo) (H.obj up)
  have hEx : ∃ g : H.obj lo ⟶ H.obj up, wt (s.1.map g) = 1 := ⟨H.map arrow, h⟩
  rw [← e] at hEx
  obtain ⟨g, hg⟩ := hEx
  exact impossible _ g hg

end OMA.PullbackExample

open OMA.PullbackExample

theorem OMA.solution : type_of% @OMA.S_mo_254370.main := by
  exact ⟨NBox, NBox, NBox, natBicat, natBicat, natBicat, natStrict, natStrict, natStrict,
    half, zLeg, half_not_pseudo, zero_pseudo, no_pullback⟩