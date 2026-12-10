import OMAStatements.S_mo_352830
import Mathlib

open OMA.S_mo_352830

namespace OMA.P_mo_352830

def Good (U : Prop) {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) : Prop :=
  ∀ u v, C.comp r u = C.comp v l → ∃ d, (C.comp d l = u ∧ C.comp r d = v) ∧
    (U → ∀ d', C.comp d' l = u → C.comp r d' = v → d' = d)

theorem good_weak {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) :
    Good False l r ↔ HasLift l r := by
  unfold Good HasLift
  simp

theorem good_strong {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) :
    Good True l r ↔ IsOrth l r := by
  unfold Good IsOrth
  simp

set_option maxHeartbeats 2000000 in
theorem right (C : SmallCat) (S : MorClass C) (U : Prop) :
    RightClosed (fun {_ _} r => ∀ {A B : C.Obj} (l : C.Hom A B), S l → Good U l r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f hf A B l hl u v e
    obtain ⟨g, hg, hg'⟩ := hf
    refine ⟨C.comp g v, ⟨?_, ?_⟩, ?_⟩
    · rw [C.assoc, ← e, ← C.assoc, hg, C.id_comp]
    · rw [← C.assoc, hg', C.id_comp]
    · intro _ d hd hd'
      rw [← hd', ← C.assoc, hg, C.id_comp]
  · intro X Y Z g f hg hf A B l hl u v e
    obtain ⟨a, ⟨ha, ha'⟩, ua⟩ := hg l hl (C.comp f u) v (by rw [← C.assoc, e])
    obtain ⟨d, ⟨hd, hd'⟩, ud⟩ := hf l hl u a ha.symm
    refine ⟨d, ⟨hd, by rw [C.assoc, hd', ha']⟩, ?_⟩
    intro h t ht ht'
    apply ud h t ht
    apply ua h
    · rw [C.assoc, ht]
    · rw [← C.assoc, ht']
  · intro A B X Y f g hf hg D E l hl u v e
    obtain ⟨i, j, k, m, ji, mk, gi, fj⟩ := hf
    obtain ⟨d, ⟨hd, hd'⟩, ud⟩ := hg l hl (C.comp i u) (C.comp k v)
      (by rw [← C.assoc, gi, C.assoc, e, ← C.assoc])
    refine ⟨C.comp j d, ⟨?_, ?_⟩, ?_⟩
    · rw [C.assoc, hd, ← C.assoc, ji, C.id_comp]
    · rw [← C.assoc, fj, C.assoc, hd', ← C.assoc, mk, C.id_comp]
    · intro h t ht ht'
      have eq := ud h (C.comp i t) (by rw [C.assoc, ht])
        (by rw [← C.assoc, gi, C.assoc, ht'])
      rw [← eq, ← C.assoc, ji, C.id_comp]
  · intro P X Y Z p q r g hp hr A B l hl u v e
    obtain ⟨comm, pb⟩ := hp
    obtain ⟨d, ⟨hd, hd'⟩, ud⟩ := hr l hl (C.comp p u) (C.comp g v)
      (by rw [← C.assoc, comm, C.assoc, e, ← C.assoc])
    obtain ⟨t, ⟨ht, ht'⟩, ut⟩ := pb d v hd'
    refine ⟨t, ⟨?_, ht'⟩, ?_⟩
    · obtain ⟨a, _, ua⟩ := pb (C.comp p u) (C.comp q u)
        (by rw [← C.assoc, comm, C.assoc])
      exact (ua (C.comp t l) (by rw [← C.assoc, ht, hd])
        (by rw [← C.assoc, ht', e])).trans (ua u rfl rfl).symm
    · intro h s hs hs'
      apply ut s ?_ hs'
      apply ud h
      · rw [C.assoc, hs]
      · rw [← C.assoc, comm, C.assoc, hs']

def op (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id := C.id
  comp g f := C.comp f g
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc h g f := (C.assoc f g h).symm

def opClass {C : SmallCat} (S : MorClass C) : MorClass (op C) := fun f => S f

theorem good_op (U : Prop) {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) :
    @Good U (op C) Y X B A r l ↔ Good U l r := by
  constructor <;> intro h u v e
  · obtain ⟨d, ⟨h1,h2⟩, hu⟩ := h v u e.symm
    exact ⟨d, ⟨h2,h1⟩, fun t d' h3 h4 => hu t d' h4 h3⟩
  · obtain ⟨d, ⟨h1,h2⟩, hu⟩ := h v u e.symm
    exact ⟨d, ⟨h2,h1⟩, fun t d' h3 h4 => hu t d' h4 h3⟩

theorem left (C : SmallCat) (S : MorClass C) (U : Prop) :
    LeftClosed (fun {_ _} l => ∀ {X Y : C.Obj} (r : C.Hom X Y), S r → Good U l r) := by
  obtain ⟨hi, hc, hr, hp⟩ := right (op C) (opClass S) U
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f hf A B r h
    obtain ⟨g, h1, h2⟩ := hf
    exact (good_op U f r).mp (hi (X := Y) (Y := X) f ⟨g,h2,h1⟩ r h)
  · intro X Y Z g f hg hf A B r h
    exact (good_op U (C.comp g f) r).mp (hc (X := Z) (Y := Y) (Z := X) f g
      (fun r h => (good_op U f r).mpr (hf r h)) (fun r h => (good_op U g r).mpr (hg r h)) r h)
  · intro A B X Y f g hf hg D E r h
    obtain ⟨i,j,k,m,h1,h2,h3,h4⟩ := hf
    exact (good_op U f r).mp (hr (A := B) (B := A) (X := Y) (Y := X) f g
      ⟨m,k,j,i,h2,h1,h4.symm,h3.symm⟩ (fun r h => (good_op U g r).mpr (hg r h)) r h)
  · intro X Y Z Q l g a b hp' hl D E r h
    obtain ⟨e, pu⟩ := hp'
    apply (good_op U b r).mp
    exact hp (P := Q) (X := Y) (Y := X) (Z := Z) a b l g
      ⟨e, fun u v e' => pu u v e'⟩ (fun r h => (good_op U l r).mpr (hl r h)) r h

theorem transferR {C : SmallCat} {S T : MorClass C} (h : ∀ {X Y} (f : C.Hom X Y), S f ↔ T f)
    (hs : RightClosed S) : RightClosed T := by
  exact ⟨fun f hf => (h f).mp (hs.1 f hf),
    fun g f hg hf => (h _).mp (hs.2.1 g f ((h g).mpr hg) ((h f).mpr hf)),
    fun f g hfg hg => (h f).mp (hs.2.2.1 f g hfg ((h g).mpr hg)),
    fun p q r g hp hr => (h q).mp (hs.2.2.2 p q r g hp ((h r).mpr hr))⟩

theorem transferL {C : SmallCat} {S T : MorClass C} (h : ∀ {X Y} (f : C.Hom X Y), S f ↔ T f)
    (hs : LeftClosed S) : LeftClosed T := by
  exact ⟨fun f hf => (h f).mp (hs.1 f hf),
    fun g f hg hf => (h _).mp (hs.2.1 g f ((h g).mpr hg) ((h f).mpr hf)),
    fun f g hfg hg => (h f).mp (hs.2.2.1 f g hfg ((h g).mpr hg)),
    fun l g p q hp hl => (h q).mp (hs.2.2.2 l g p q hp ((h l).mpr hl))⟩

theorem closure (C : SmallCat) (S : MorClass C) :
    RightClosed (RLP S) ∧ RightClosed (ROrth S) ∧ LeftClosed (LLP S) ∧ LeftClosed (LOrth S) := by
  refine ⟨transferR ?_ (right C S False), transferR ?_ (right C S True),
    transferL ?_ (left C S False), transferL ?_ (left C S True)⟩
  · intro X Y f; simp only [RLP, good_weak]
  · intro X Y f; simp only [ROrth, good_strong]
  · intro X Y f; simp only [LLP, good_weak]
  · intro X Y f; simp only [LOrth, good_strong]

theorem reflective (C : SmallCat) (M : MorClass C) (hc : RightClosed M) (hp : HasMPullbacks M)
    (hf : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), IsCodomainReflection M f l r) :
    IsOFS (LOrth M) M := by
  have fac : ∀ {X Y : C.Obj} (f : C.Hom X Y), ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), LOrth M l ∧ M r ∧ C.comp r l = f := by
    intro X Y f
    obtain ⟨E, l, r, hr, he, hu⟩ := hf f
    refine ⟨E,l,r,?_,hr,he⟩
    intro A B m hm u v eq
    obtain ⟨P,p,q,hpb⟩ := hp m v hm
    have hq := hc.2.2.2 p q m v hpb hm
    obtain ⟨comm,pb⟩ := hpb
    obtain ⟨s,⟨hs,hs'⟩,_⟩ := pb u l eq
    obtain ⟨t,⟨ht,ht'⟩,ut⟩ := hu (C.comp r q) s (hc.2.1 r q hr hq)
      (by rw [C.assoc, hs', he])
    have hqt : C.comp q t = C.id E := by
      obtain ⟨a,_,ua⟩ := hu r l hr he
      exact (ua (C.comp q t) (by rw [C.assoc,ht,hs'])
        (by rw [← C.assoc,ht'])).trans (ua (C.id E) (C.id_comp l) (C.comp_id r)).symm
    refine ⟨C.comp p t, ⟨by rw [C.assoc,ht,hs], by rw [← C.assoc,comm,C.assoc,hqt,C.comp_id]⟩, ?_⟩
    intro d hd hd'
    obtain ⟨k,⟨hk,hk'⟩,uk⟩ := pb d (C.id E) (by rw [hd', C.comp_id])
    obtain ⟨s',_,us'⟩ := pb u l eq
    have hkl : C.comp k l = s :=
      (us' _ (by rw [← C.assoc,hk,hd]) (by rw [← C.assoc,hk',C.id_comp])).trans
        (us' s hs hs').symm
    have hkt := ut k hkl (by rw [C.assoc,hk',C.comp_id])
    rw [← hkt,hk]
  refine ⟨fac,fun _ => Iff.rfl,?_⟩
  intro X Y f
  constructor
  · intro h A B l hl; exact hl f h
  · intro h
    obtain ⟨E,l,r,hl,hr,he⟩ := fac f
    obtain ⟨d,⟨hd,hd'⟩,_⟩ := h l hl (C.id X) r (by rw [C.comp_id,he])
    exact hc.2.2.1 f r ⟨l,d,C.id Y,C.id Y,hd,C.id_comp _,by rw [he,C.id_comp],by rw [hd',C.id_comp]⟩ hr

abbrev pos : SmallCat where
  Obj := Fin 3
  Hom X Y := PLift (X ≤ Y)
  id X := ⟨le_refl X⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

abbrev L : MorClass pos := fun {X Y} _ => X = Y ∨ X = 0 ∧ Y = 1
abbrev R : MorClass pos := fun {X Y} _ => X = Y ∨ X = 1 ∧ Y = 2

abbrev rel (A B X Y : Fin 3) : Prop := A ≤ X → B ≤ Y → B ≤ X

theorem pos_lift {A B X Y : Fin 3} (l : pos.Hom A B) (r : pos.Hom X Y) :
    HasLift l r ↔ rel A B X Y := by
  constructor
  · intro h u v
    exact (h ⟨u⟩ ⟨v⟩ (Subsingleton.elim _ _)).choose.down
  · intro h u v _
    exact ⟨⟨h u.down v.down⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem pos_orth {A B X Y : Fin 3} (l : pos.Hom A B) (r : pos.Hom X Y) :
    IsOrth l r ↔ HasLift l r := by
  constructor
  · intro h u v e
    obtain ⟨d,hd,_⟩ := h u v e
    exact ⟨d,hd⟩
  · intro h u v e
    obtain ⟨d,hd⟩ := h u v e
    exact ⟨d,hd,fun _ _ _ => Subsingleton.elim _ _⟩

theorem pos_llp (A B : Fin 3) (hab : A ≤ B) :
    (A = B ∨ A = 0 ∧ B = 1) ↔ ∀ X Y : Fin 3, X ≤ Y → (X = Y ∨ X = 1 ∧ Y = 2) → rel A B X Y := by
  revert A B
  decide

theorem pos_rlp (X Y : Fin 3) (hxy : X ≤ Y) :
    (X = Y ∨ X = 1 ∧ Y = 2) ↔ ∀ A B : Fin 3, A ≤ B → (A = B ∨ A = 0 ∧ B = 1) → rel A B X Y := by
  revert X Y
  decide

theorem pos_wfs : IsWFS L R := by
  refine ⟨?_,?_,?_⟩
  · intro X Y f
    have h : ∀ X Y : Fin 3, X ≤ Y → ∃ E : Fin 3, X ≤ E ∧ E ≤ Y ∧
        (X = E ∨ X = 0 ∧ E = 1) ∧ (E = Y ∨ E = 1 ∧ Y = 2) := by decide
    obtain ⟨E,h1,h2,hl,hr⟩ := h X Y f.down
    exact ⟨E,⟨h1⟩,⟨h2⟩,hl,hr,Subsingleton.elim _ _⟩
  · intro A B f
    change (A = B ∨ A = 0 ∧ B = 1) ↔ LLP R f
    rw [pos_llp A B f.down]
    constructor
    · intro h X Y r hr
      exact (pos_lift f r).mpr (h X Y r.down hr)
    · intro h X Y hxy hr
      exact (pos_lift f (⟨hxy⟩ : pos.Hom X Y)).mp (h ⟨hxy⟩ hr)
  · intro X Y f
    change (X = Y ∨ X = 1 ∧ Y = 2) ↔ RLP L f
    rw [pos_rlp X Y f.down]
    constructor
    · intro h A B l hl
      exact (pos_lift l f).mpr (h A B l.down hl)
    · intro h A B hab hl
      exact (pos_lift (⟨hab⟩ : pos.Hom A B) f).mp (h ⟨hab⟩ hl)

theorem pos_ofs : IsOFS L R := by
  obtain ⟨hf,hl,hr⟩ := pos_wfs
  refine ⟨hf, ?_, ?_⟩
  · intro A B f
    apply (hl f).trans
    constructor
    · intro h X Y r hR; exact (pos_orth f r).mpr (h r hR)
    · intro h X Y r hR; exact (pos_orth f r).mp (h r hR)
  · intro X Y f
    apply (hr f).trans
    constructor
    · intro h A B l hL; exact (pos_orth l f).mpr (h l hL)
    · intro h A B l hL; exact (pos_orth l f).mp (h l hL)

abbrev Bad : MorClass pos := fun {X Y} _ => ¬ (X = 0 ∧ Y = 2)

theorem bad_not_closed : ¬ RightClosed Bad := by
  intro h
  have hn := h.2.1 (X := (0 : Fin 3)) (Y := (1 : Fin 3)) (Z := (2 : Fin 3))
    ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide)
  exact hn ⟨rfl,rfl⟩

end OMA.P_mo_352830

open OMA.P_mo_352830

theorem OMA.solution : type_of% @OMA.S_mo_352830.main := by
  refine ⟨closure,reflective,?_,?_⟩
  · refine ⟨pos,L,R,0,1,1,2,0,2,⟨by decide⟩,⟨by decide⟩,⟨by decide⟩,pos_ofs,pos_wfs,?_,?_,?_⟩ <;> decide
  · refine ⟨pos,Bad,?_,?_,?_⟩
    · intro X Y f hi
      obtain ⟨g,_,_⟩ := hi
      have h : X = Y := le_antisymm f.down g.down
      subst Y
      intro ⟨h1,h2⟩
      exact (by decide : (0 : Fin 3) ≠ 2) (h1.symm.trans h2)
    · intro L h
      exact bad_not_closed (transferR (fun f => (h.2.2 f).symm) (closure pos L).1)
    · intro L h
      exact bad_not_closed (transferR (fun f => (h.2.2 f).symm) (closure pos L).2.1)
