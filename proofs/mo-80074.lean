import OMAStatements.S_mo_80074

-- Credit: @i-kacba
-- The four-object category in the MathOverflow answer gives a counterexample.

namespace OMA.Mo80074

open CategoryTheory Opposite OMA.S_mo_80074

private inductive Obj where
  | a | b | c | d

private inductive Arr : Obj → Obj → Type where
  | id (X : Obj) : Arr X X
  | ab : Arr .a .b
  | ac : Arr .a .c
  | ad : Arr .a .d
  | bc (label : Bool) : Arr .b .c
  | bd : Arr .b .d
  | cd : Arr .c .d

private def compose : Arr X Y → Arr Y Z → Arr X Z
  | .id _, g => g
  | f, .id _ => f
  | .ab, .bc _ => .ac
  | .ab, .bd => .ad
  | .ac, .cd => .ad
  | .bc _, .cd => .bd

private instance : SmallCategory Obj where
  Hom := Arr
  id := Arr.id
  comp := compose
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by intro W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl

private def source (atB atD : Bool) : Obj → Obj
  | .a => .a
  | .b => if atB then .a else .b
  | .c => .c
  | .d => if atD then .c else .d

private def generator (atB atD : Bool) : (X : Obj) → source atB atD X ⟶ X
  | .a => Arr.id .a
  | .b => match atB with
    | true => Arr.ab
    | false => Arr.id .b
  | .c => Arr.id .c
  | .d => match atD with
    | true => Arr.cd
    | false => Arr.id .d

private theorem pullback_factors (atB atD : Bool) {X Y : Obj} (f : Y ⟶ X) :
    ∃ g : source atB atD Y ⟶ source atB atD X,
      g ≫ generator atB atD X = generator atB atD Y ≫ f := by
  change Arr Y X at f
  cases f with
  | id X =>
      exact ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | ab =>
      cases atB
      · exact ⟨Arr.ab, rfl⟩
      · exact ⟨Arr.id .a, rfl⟩
  | ac => exact ⟨Arr.ac, rfl⟩
  | ad =>
      cases atD
      · exact ⟨Arr.ad, rfl⟩
      · exact ⟨Arr.ac, rfl⟩
  | bc label =>
      cases atB
      · exact ⟨Arr.bc label, rfl⟩
      · exact ⟨Arr.ac, rfl⟩
  | bd =>
      cases atB <;> cases atD
      · exact ⟨Arr.bd, rfl⟩
      · exact ⟨Arr.bc false, rfl⟩
      · exact ⟨Arr.ad, rfl⟩
      · exact ⟨Arr.ac, rfl⟩
  | cd =>
      cases atD
      · exact ⟨Arr.cd, rfl⟩
      · exact ⟨Arr.id .c, rfl⟩

private def topology (atB atD : Bool) : GrothendieckTopology Obj where
  sieves X := {S | S (generator atB atD X)}
  top_mem' _ := trivial
  pullback_stable' := by
    intro X Y S f h
    change S (generator atB atD Y ≫ f)
    obtain ⟨g, hg⟩ := pullback_factors atB atD f
    rw [← hg]
    exact S.downward_closed h g
  transitive' := by
    intro X S h R localCover
    have hp := localCover (f := generator atB atD X) h
    change R (generator atB atD (source atB atD X) ≫ generator atB atD X) at hp
    cases X <;> cases atB <;> cases atD <;> exact hp

private abbrev J₁ := topology false true
private abbrev J₂ := topology true false

private theorem twoStage (X : Obj) (S : Sieve X) (h : S ∈ (J₁ ⊔ J₂) X) :
    TwoStage J₁ J₂ S := by
  have hj : J₁ ⊔ J₂ ≤ topology true true := by
    apply sup_le
    · intro Y R hR
      cases Y <;> first | exact hR | exact R.downward_closed hR Arr.ab
    · intro Y R hR
      cases Y <;> first | exact hR | exact R.downward_closed hR Arr.cd
  have hc := hj X h
  have fromFirst {Y : Obj} (R : Sieve Y) (hR : R ∈ J₁ Y) : TwoStage J₁ J₂ R :=
    ⟨⊤, J₂.top_mem _, fun _ f _ => J₁.pullback_stable f hR⟩
  cases X <;> try exact fromFirst S hc
  refine ⟨S, hc, ?_⟩
  intro Y f hf
  rw [S.pullback_eq_top_of_mem hf]
  exact J₁.top_mem _

private def sections (collapse : Bool) : Obj → Type
  | .a => Unit
  | .b => if collapse then Unit else Bool
  | .c => Unit
  | .d => Empty

private def restrict (collapse : Bool) : Arr X Y → sections collapse Y → sections collapse X
  | .id _, x => x
  | .ab, _ => ()
  | .ac, _ => ()
  | .ad, x => x.elim
  | .bc label, _ => match collapse with
    | true => ()
    | false => label
  | .bd, x => x.elim
  | .cd, x => x.elim

private theorem restrict_comp (collapse : Bool) (f : Arr X Y) (g : Arr Y Z)
    (x : sections collapse Z) :
    restrict collapse (compose f g) x = restrict collapse f (restrict collapse g x) := by
  cases f <;> cases g <;> first | rfl | exact x.elim

private def family (collapse : Bool) : Objᵒᵖ ⥤ Type where
  obj X := sections collapse X.unop
  map f := TypeCat.ofHom (restrict collapse f.unop)
  map_id := by intro X; rfl
  map_comp := by
    intro X Y Z f g
    apply TypeCat.homEquiv.injective
    funext x
    exact restrict_comp collapse g.unop f.unop x

private abbrev F := family false
private abbrev G := family true

private def collapseSection : (X : Obj) → sections false X → sections true X
  | .a, x => x
  | .b, _ => ()
  | .c, x => x
  | .d, x => x

private theorem collapse_restrict (f : Arr X Y) (x : sections false Y) :
    collapseSection X (restrict false f x) = restrict true f (collapseSection Y x) := by
  cases f <;> rfl

private def collapseNat : F ⟶ G where
  app X := TypeCat.ofHom (collapseSection X.unop)
  naturality := by
    intro X Y f
    apply TypeCat.homEquiv.injective
    funext x
    exact collapse_restrict f.unop x

private theorem F_sheaf : Presieve.IsSheaf J₁ F := by
  intro X S hs
  have topCase (ht : S = ⊤) : Presieve.IsSheafFor F (S : Presieve X) := by
    rw [ht, Sieve.arrows_top]
    exact Presieve.isSheafFor_top F
  cases X <;> try exact topCase (Sieve.id_mem_iff_eq_top.mp hs)
  intro x compatible
  have hc : S Arr.cd := hs
  have he := compatible (Arr.bc false) (Arr.bc true) hc hc rfl
  change false = true at he
  contradiction

private theorem G_sheaf : Presieve.IsSheaf J₂ G := by
  intro X S hs
  have topCase (ht : S = ⊤) : Presieve.IsSheafFor G (S : Presieve X) := by
    rw [ht, Sieve.arrows_top]
    exact Presieve.isSheafFor_top G
  cases X <;> try exact topCase (Sieve.id_mem_iff_eq_top.mp hs)
  intro x _
  refine ⟨(), ?_, ?_⟩
  · intro Y f hf
    change Arr Y Obj.b at f
    cases f <;> exact Subsingleton.elim (α := Unit) _ _
  · intro y hy
    exact Subsingleton.elim (α := Unit) y ()

private theorem ab_cover :
    Sieve.generate (Presieve.singleton Arr.ab) ∈ J₂ Obj.b :=
  ⟨_, 𝟙 _, Arr.ab, Presieve.singleton_self _, Category.id_comp _⟩

private theorem cd_cover :
    Sieve.generate (Presieve.singleton Arr.cd) ∈ J₁ Obj.d :=
  ⟨_, 𝟙 _, Arr.cd, Presieve.singleton_self _, Category.id_comp _⟩

private theorem sheafification_not_sheaf : ¬ Presheaf.IsSheaf J₁ (J₂.sheafify F) := by
  intro h
  let P := J₂.sheafify F
  have hP : Presieve.IsSheaf J₂ P :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (J₂.sheafify_isSheaf F)
  let coverB : Obj.a ⟶ Obj.b := Arr.ab
  let parallel (label : Bool) : Obj.b ⟶ Obj.c := Arr.bc label
  have hsep : Function.Injective (P.map coverB.op) :=
    Presieve.isSeparatedFor_singleton.mp
      (hP.isSheafFor (Presieve.singleton Arr.ab) ab_cover).isSeparatedFor
  let u : P.obj (op Obj.c) := (J₂.toSheafify F).app (op Obj.c) ()
  have hpair : P.map (parallel false).op u = P.map (parallel true).op u := by
    apply hsep
    simpa only [op_comp, Functor.map_comp, types_comp_apply] using
      congrArg (fun f : Obj.a ⟶ Obj.c => P.map f.op u)
        (rfl : Arr.ab ≫ Arr.bc false = Arr.ab ≫ Arr.bc true)
  have hD : Presieve.IsSheafFor P (Presieve.singleton Arr.cd) :=
    ((isSheaf_iff_isSheaf_of_type _ _).1 h).isSheafFor _ cd_cover
  have hcompat {Z : Obj} (p q : Z ⟶ Obj.c) (_ : p ≫ Arr.cd = q ≫ Arr.cd) :
      P.map p.op u = P.map q.op u := by
    change Arr Z Obj.c at p q
    cases p with
    | id => cases q; rfl
    | ac => cases q; rfl
    | bc b₁ =>
        cases q with
        | bc b₂ =>
            cases b₁ <;> cases b₂ <;> first | rfl | exact hpair | exact hpair.symm
  obtain ⟨v, _, _⟩ := Presieve.isSheafFor_singleton.mp hD u hcompat
  let collapseP : P ⟶ G := J₂.sheafifyLift collapseNat ((isSheaf_iff_isSheaf_of_type _ _).2 G_sheaf)
  exact (collapseP.app (op Obj.d) v : Empty).elim

end OMA.Mo80074

open OMA.Mo80074 CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80074.main) := by
  intro h
  exact sheafification_not_sheaf
    (h Obj J₁ J₂ twoStage F ((isSheaf_iff_isSheaf_of_type _ _).2 F_sheaf)).1
