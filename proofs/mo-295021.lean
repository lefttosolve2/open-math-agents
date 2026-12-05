import OMAStatements.S_mo_295021
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_295021
namespace Work
universe u
variable {C : Type u} [SmallCategory C] {F G H : C ⥤ Type u}
structure Mark (F : C ⥤ Type u) where
  a : C
  b : C
  c : C
  f : a ⟶ c
  g : b ⟶ c
  x : F.obj a
  y : F.obj b
  eqn : F.map f x = F.map g y

def Mark.send (k : F ⟶ G) (p : Mark F) : Mark G where
  a := p.a
  b := p.b
  c := p.c
  f := p.f
  g := p.g
  x := k.app _ p.x
  y := k.app _ p.y
  eqn := by rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, p.eqn]

def Good (Γ : Set (Test C)) (p : Mark F) := ∃ (M : C ⥤ Type u) (_ : Models Γ M) (k : M ⟶ F) (x : M.obj p.a) (y : M.obj p.b), M.map p.f x = M.map p.g y ∧ k.app _ x = p.x ∧ k.app _ y = p.y

theorem send_good {Γ : Set (Test C)} {p : Mark F} (k : F ⟶ G) : Good Γ p → Good Γ (p.send k) := by
  rintro ⟨M,h,l,x,y,e,r,s⟩
  exact ⟨M,h,l ≫ k,x,y,e,congrArg (k.app _) r,congrArg (k.app _) s⟩

variable (Γ : Set (Test C))
abbrev flags (F : C ⥤ Type u) := Option {p : Mark F // ¬ Good Γ p}
noncomputable def move (k : F ⟶ G) : flags Γ F → flags Γ G
  | none => none
  | some p => by classical exact if h : Good Γ (p.val.send k) then none else some ⟨_, h⟩

theorem move_id (z : flags Γ F) : move Γ (𝟙 F) z = z := by
  rcases z with _ | p
  · rfl
  · simp [move, show p.val.send (𝟙 F) = p.val from rfl,p.property]

theorem move_comp (k : F ⟶ G) (l : G ⟶ H) (z : flags Γ F) : move Γ (k ≫ l) z = move Γ l (move Γ k z) := by
  rcases z with _ | p
  · rfl
  · classical
    by_cases h : Good Γ (p.val.send k)
    · simp [move,h,show Good Γ (p.val.send (k ≫ l)) from send_good l h]
    · simp [move,h,show p.val.send (k ≫ l) = (p.val.send k).send l from rfl]

noncomputable def enlarge : (C ⥤ Type u) ⥤ C ⥤ Type u where
  obj F := { obj := fun c => F.obj c × flags Γ F
             map := fun f => ↾(fun z => (F.map f z.1,z.2))
             map_id := by intro c; apply ConcreteCategory.hom_ext; intro z; simp
             map_comp := by intros; apply ConcreteCategory.hom_ext; intro z; simp }
  map k := { app := fun c => ↾(fun z => (k.app c z.1,move Γ k z.2))
             naturality := by intros; apply ConcreteCategory.hom_ext; intro z; simp [NatTrans.naturality_apply] }
  map_id := by
    intro F; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro z
    exact Prod.ext rfl (move_id Γ z.2)
  map_comp := by
    intros; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro z
    exact Prod.ext rfl (move_comp Γ _ _ z.2)

noncomputable def point : 𝟭 _ ⟶ enlarge Γ where
  app F := { app := fun c => ↾(fun x => (x,none))
             naturality := by intros; rfl }
  naturality := by intros; rfl

theorem recover (all : ∀ p : Mark F, Good Γ p) : Models Γ F := by
  intro t ht
  letI := t.cat
  let D := t.diagram
  let s := t.cone
  apply (Types.isColimit_iff_coconeTypesIsColimit _).2
  constructor
  constructor
  · intro z w
    induction z using Quot.ind with | _ z =>
     induction w using Quot.ind with | _ w =>
      rcases z with ⟨i,x⟩; rcases w with ⟨j,y⟩
      intro e
      let p : Mark F := ⟨_,_,_,s.ι.app i,s.ι.app j,x,y,e⟩
      obtain ⟨M,hm,k,v,w,h,hv,hw⟩ := all p
      have hi := ((Types.isColimit_iff_coconeTypesIsColimit _).1 (hm t ht)).bijective.1
      have he : (D ⋙ M).ιColimitType i v = (D ⋙ M).ιColimitType j w := hi h
      let lift : (D ⋙ M).ColimitType → (D ⋙ F).ColimitType := Quot.lift (fun z => (D ⋙ F).ιColimitType z.1 (k.app _ z.2)) (by
        rintro ⟨i,v⟩ ⟨j,w⟩ ⟨f,hf⟩
        apply Quot.sound
        exact ⟨f,(congrArg (k.app (D.obj j)) hf).trans (NatTrans.naturality_apply k (D.map f) v)⟩)
      exact ((congrArg ((D ⋙ F).ιColimitType i) hv).symm.trans (congrArg lift he)).trans (congrArg ((D ⋙ F).ιColimitType j) hw)
  · intro x
    let p : Mark F := ⟨_,_,_,𝟙 s.pt,𝟙 s.pt,x,x,rfl⟩
    obtain ⟨M,hm,k,v,w,h,hv,hw⟩ := all p
    obtain ⟨j,y,hy⟩ := Types.jointly_surjective_of_isColimit (hm t ht).some v
    refine ⟨(D ⋙ F).ιColimitType j (k.app _ y), ?_⟩
    change F.map (s.ι.app j) (k.app _ y) = x
    rw [← NatTrans.naturality_apply]
    exact (congrArg (k.app _) hy).trans hv
end Work
open Work
theorem OMA.solution : type_of% @OMA.S_mo_295021.main := by
  intro C _ Γ
  refine ⟨enlarge Γ,point Γ,fun F => ⟨?_,?_⟩⟩
  · intro h
    apply recover
    intro p
    by_contra bad
    have hs := ((isIso_iff_bijective (((point Γ).app F).app p.a)).1 (by infer_instance)).2
    obtain ⟨z,hz⟩ := hs (p.x,some ⟨p,bad⟩)
    change (z,(none : flags Γ F)) = (p.x,some ⟨p,bad⟩) at hz
    cases hz
  · intro h
    let back : (enlarge Γ).obj F ⟶ F := { app := fun c => ↾(fun z => z.1), naturality := by intros; rfl }
    refine ⟨⟨back,rfl,?_⟩⟩
    apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext
    rintro ⟨x,_ | p⟩
    · rfl
    · exact False.elim (p.property ⟨F,h,𝟙 _,_,_,p.val.eqn,rfl,rfl⟩)
