import OMAStatements.S_mo_301951

namespace OMA.P_mo_301951

open OMA.S_mo_301951

/-! ### Part 0: Cast Helpers and Functor Extensionality -/

private def castHom {C : SmallCat} {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

private lemma castHom_id {C : SmallCat} {X X' : C.Obj} (hX : X = X') :
    castHom hX hX (C.id X) = C.id X' := by
  subst hX; rfl

private lemma castHom_comp {C : SmallCat} {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    castHom hX hZ (C.comp g f) = C.comp (castHom hY hZ g) (castHom hX hY f) := by
  subst hX; subst hY; subst hZ; rfl

private lemma catFunctor_ext {C D : SmallCat} {F1 F2 : CatFunctor C D}
    (hobj : F1.obj = F2.obj)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      castHom (congrFun hobj X) (congrFun hobj Y) (F1.map f) = F2.map f) :
    F1 = F2 := by
  cases F1 with | mk o1 m1 id1 comp1 =>
  cases F2 with | mk o2 m2 id2 comp2 =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @m1 = @m2 := by
    funext X Y f
    exact hmap f
  subst hm
  rfl

/-! ### Part 1: Homotopy Rectification / Transport Theorem -/

private lemma part1_rectification :
    ∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B)
      (F : CatFunctor A M) (Gbar : CatFunctor B M),
      IsBijectiveOnObj i →
      LevelwiseHtpyEquiv H i F Gbar →
      ∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F := by
  intro A B M H i F Gbar ⟨iInv, hleft, hright⟩ eta
  let mk {X Y : M.Obj} (f : M.Hom X Y) : (HoCat M H).Hom X Y :=
    Quotient.mk (htpySetoid M H X Y) f
  let Fbar' : CatFunctor B (HoCat M H) :=
    { obj := fun b => F.obj (iInv b)
      map := fun {b1 b2} g =>
        let g' : B.Hom (i.obj (iInv b1)) (i.obj (iInv b2)) :=
          castHom (hright b1).symm (hright b2).symm g
        (HoCat M H).comp (mk (eta.invHom (iInv b2)))
          ((HoCat M H).comp (mk (Gbar.map g')) (mk (eta.toHom (iInv b1))))
      map_id := fun b => by
        dsimp only
        rw [castHom_id (hright b).symm, Gbar.map_id]
        change mk (M.comp (eta.invHom (iInv b)) (M.comp (M.id _) (eta.toHom (iInv b)))) =
               mk (M.id (F.obj (iInv b)))
        rw [M.id_comp]
        exact Quotient.sound (eta.inv_comp_to (iInv b))
      map_comp := fun {b1 b2 b3} g f => by
        dsimp only
        rw [castHom_comp (hright b1).symm (hright b2).symm (hright b3).symm g f, Gbar.map_comp]
        change mk (M.comp (eta.invHom (iInv b3))
                    (M.comp (M.comp (Gbar.map (castHom (hright b2).symm (hright b3).symm g))
                                    (Gbar.map (castHom (hright b1).symm (hright b2).symm f)))
                            (eta.toHom (iInv b1)))) =
               mk (M.comp (M.comp (eta.invHom (iInv b3))
                            (M.comp (Gbar.map (castHom (hright b2).symm (hright b3).symm g))
                                    (eta.toHom (iInv b2))))
                          (M.comp (eta.invHom (iInv b2))
                            (M.comp (Gbar.map (castHom (hright b1).symm (hright b2).symm f))
                                    (eta.toHom (iInv b1)))))
        apply Quotient.sound
        let g1 := Gbar.map (castHom (hright b2).symm (hright b3).symm g)
        let f1 := Gbar.map (castHom (hright b1).symm (hright b2).symm f)
        have hmid : H.rel
            (M.comp g1 f1)
            (M.comp g1 (M.comp (M.comp (eta.toHom (iInv b2)) (eta.invHom (iInv b2))) f1)) := by
          have h1 : M.comp g1 f1 = M.comp g1 (M.comp (M.id _) f1) := by rw [M.id_comp]
          rw [h1]
          exact H.comp_compat (H.refl g1)
            (H.comp_compat (H.symm (eta.to_comp_inv (iInv b2))) (H.refl f1))
        have hstep := H.comp_compat (H.refl (eta.invHom (iInv b3)))
          (H.comp_compat hmid (H.refl (eta.toHom (iInv b1))))
        have hassoc :
            M.comp (eta.invHom (iInv b3))
              (M.comp (M.comp g1 (M.comp (M.comp (eta.toHom (iInv b2)) (eta.invHom (iInv b2))) f1))
                      (eta.toHom (iInv b1))) =
            M.comp (M.comp (eta.invHom (iInv b3)) (M.comp g1 (eta.toHom (iInv b2))))
                   (M.comp (eta.invHom (iInv b2)) (M.comp f1 (eta.toHom (iInv b1)))) := by
          simp only [M.comp_assoc]
        rw [hassoc] at hstep
        exact hstep }
  refine ⟨Fbar', ?_⟩
  have hobj : (funComp Fbar' i).obj = (funComp (hoProj M H) F).obj := by
    funext a
    exact congrArg F.obj (hleft a)
  refine catFunctor_ext hobj (fun {a1 a2} f => ?_)
  have h1 : iInv (i.obj a1) = a1 := hleft a1
  have h2 : iInv (i.obj a2) = a2 := hleft a2
  dsimp only [funComp, Fbar', hoProj]
  have hgen : ∀ (x1 x2 : A.Obj) (hx1 : x1 = a1) (hx2 : x2 = a2)
      (hr1 : i.obj x1 = i.obj a1) (hr2 : i.obj x2 = i.obj a2),
      castHom (C := HoCat M H) (congrArg F.obj hx1) (congrArg F.obj hx2)
        ((HoCat M H).comp (mk (eta.invHom x2))
          ((HoCat M H).comp (mk (Gbar.map (castHom hr1.symm hr2.symm (i.map f)))) (mk (eta.toHom x1)))) =
      mk (F.map f) := by
    intro x1 x2 hx1 hx2 hr1 hr2
    subst hx1; subst hx2
    dsimp only [castHom]
    change mk (M.comp (eta.invHom x2) (M.comp (Gbar.map (i.map f)) (eta.toHom x1))) = mk (F.map f)
    apply Quotient.sound
    have hnat := H.comp_compat (H.refl (eta.invHom x2)) (H.symm (eta.natural_ho f))
    have hcancel : H.rel (M.comp (eta.invHom x2) (M.comp (eta.toHom x2) (F.map f))) (F.map f) := by
      rw [← M.comp_assoc]
      have hid := H.comp_compat (eta.inv_comp_to x2) (H.refl (F.map f))
      rw [M.id_comp] at hid
      exact hid
    exact H.trans hnat hcancel
  exact hgen (iInv (i.obj a1)) (iInv (i.obj a2)) h1 h2 (hright (i.obj a1)) (hright (i.obj a2))

/-! ### Part 2: Strict-Extension Functoriality and Square-Root Obstruction -/

private lemma part2_obstruction :
    ∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      (∀ Fbar : CatFunctor B M, funComp Fbar i = F →
        funComp (funComp (hoProj M H) Fbar) i = funComp (hoProj M H) F) ∧
      (∀ (Fbar : CatFunctor B M), funComp Fbar i = F →
        ∀ (a : A.Obj) (f : A.Hom a a) (g : B.Hom (i.obj a) (i.obj a)),
          B.comp g g = i.map f →
          ∃ h : M.Hom (F.obj a) (F.obj a), M.comp h h = F.map f) := by
  intro A B M H i F
  constructor
  · intro Fbar hExt
    subst hExt
    rfl
  · intro Fbar hExt a f g hgg
    subst hExt
    refine ⟨Fbar.map g, ?_⟩
    dsimp only [funComp]
    rw [← Fbar.map_comp, hgg]

/-! ### Part 3 & 4: Concrete Categories B(Z/2), B(Z/4), B(Z/2 x Z/2) -/

private def catZ2 : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

private inductive Z4 : Type
  | z0 | z1 | z2 | z3

private def z4Add : Z4 → Z4 → Z4
  | .z0, x => x
  | .z1, .z0 => .z1
  | .z1, .z1 => .z2
  | .z1, .z2 => .z3
  | .z1, .z3 => .z0
  | .z2, .z0 => .z2
  | .z2, .z1 => .z3
  | .z2, .z2 => .z0
  | .z2, .z3 => .z1
  | .z3, .z0 => .z3
  | .z3, .z1 => .z0
  | .z3, .z2 => .z1
  | .z3, .z3 => .z2

private def catZ4 : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Z4
  id := fun _ => .z0
  comp := z4Add
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

private def inclZ2Z4 : CatFunctor catZ2 catZ4 where
  obj := fun x => x
  map := fun (b : Bool) => match b with | true => .z2 | false => .z0
  map_id := fun _ => rfl
  map_comp := fun a b => by cases a <;> cases b <;> rfl

private lemma inclZ2Z4_faithful : IsFaithful inclZ2Z4 := by
  intro _ _ f g h
  cases f <;> cases g
  · rfl
  · exact Z4.noConfusion h
  · exact Z4.noConfusion h
  · rfl

private lemma inclZ2Z4_not_full : ¬ IsFull inclZ2Z4 := by
  intro hfull
  obtain ⟨f, hf⟩ := hfull (X := ()) (Y := ()) Z4.z1
  cases f
  · exact Z4.noConfusion hf
  · exact Z4.noConfusion hf

private lemma inclZ2Z4_bij_obj : IsBijectiveOnObj inclZ2Z4 :=
  ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩

private def catZ2xZ2 : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool × Bool
  id := fun _ => (false, false)
  comp := fun p q => (xor p.1 q.1, xor p.2 q.2)
  id_comp := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  comp_id := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  comp_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def htpyProj1 : HomotopyRel catZ2xZ2 where
  rel := fun p q => p.1 = q.1
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  comp_compat := fun hg hf => by dsimp only [catZ2xZ2]; rw [hg, hf]

private lemma htpyProj1_nontrivial : IsNonTrivialHtpyCat catZ2xZ2 htpyProj1 := by
  constructor
  · refine ⟨(), (), (false, false), (false, true), ?_, rfl⟩
    intro h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · refine ⟨(), (), (false, false), (true, false), ?_⟩
    intro h
    exact Bool.noConfusion h

private def hoProj1Val : (HoCat catZ2xZ2 htpyProj1).Hom () () → Bool :=
  Quotient.lift Prod.fst (fun _ _ h => h)

private lemma hoProj1Val_comp (x y : (HoCat catZ2xZ2 htpyProj1).Hom () ()) :
    hoProj1Val ((HoCat catZ2xZ2 htpyProj1).comp x y) = xor (hoProj1Val x) (hoProj1Val y) :=
  Quotient.inductionOn₂ x y (fun _ _ => rfl)

private def funF : CatFunctor catZ2 catZ2xZ2 where
  obj := fun x => x
  map := fun b => (false, b)
  map_id := fun _ => rfl
  map_comp := fun a b => by cases a <;> cases b <;> rfl

private def z4Parity : Z4 → Bool
  | .z0 => false
  | .z1 => true
  | .z2 => false
  | .z3 => true

private def funFbar' : CatFunctor catZ4 (HoCat catZ2xZ2 htpyProj1) where
  obj := fun x => x
  map := fun k => Quotient.mk (htpySetoid catZ2xZ2 htpyProj1 () ()) (z4Parity k, false)
  map_id := fun _ => rfl
  map_comp := fun {X Y Z} a b => by
    cases X; cases Y; cases Z
    apply Quotient.sound
    cases a <;> cases b <;> rfl

private lemma part3_positive :
    ∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Fbar : CatFunctor B M, funComp Fbar i = F) ∧
      (∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F ∧
        ∃ (X Y : B.Obj) (g1 g2 : B.Hom X Y), Fbar'.map g1 ≠ Fbar'.map g2) := by
  refine ⟨catZ2, catZ4, catZ2xZ2, htpyProj1, inclZ2Z4, funF,
    inclZ2Z4_faithful, inclZ2Z4_not_full, inclZ2Z4_bij_obj, htpyProj1_nontrivial, ?_, ?_⟩
  · -- No strict extension Fbar : catZ4 -> catZ2xZ2 with Fbar o inclZ2Z4 = funF
    rintro ⟨Fbar, hExt⟩
    have hsq := (part2_obstruction catZ2 catZ4 catZ2xZ2 htpyProj1 inclZ2Z4 funF).2
      Fbar hExt () true Z4.z1 rfl
    obtain ⟨⟨u, v⟩, huv⟩ := hsq
    have hfalse : (xor u u, xor v v) = (false, true) := huv
    have hv : xor v v = true := congrArg Prod.snd hfalse
    cases v <;> exact Bool.noConfusion hv
  · -- Non-constant homotopy extension funFbar' : catZ4 -> Ho(catZ2xZ2)
    refine ⟨funFbar', ?_, (), (), Z4.z0, Z4.z1, ?_⟩
    · refine catFunctor_ext rfl (fun {X Y} f => ?_)
      cases X; cases Y; cases f
      · exact Quotient.sound rfl
      · exact Quotient.sound rfl
    · intro h
      have hv := congrArg hoProj1Val h
      exact Bool.noConfusion hv

private def funG : CatFunctor catZ2 catZ2xZ2 where
  obj := fun x => x
  map := fun b => (b, false)
  map_id := fun _ => rfl
  map_comp := fun a b => by cases a <;> cases b <;> rfl

private lemma part4_negative :
    ∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (G : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Gbar' : CatFunctor B (HoCat M H),
        funComp Gbar' i = funComp (hoProj M H) G) := by
  refine ⟨catZ2, catZ4, catZ2xZ2, htpyProj1, inclZ2Z4, funG,
    inclZ2Z4_faithful, inclZ2Z4_not_full, inclZ2Z4_bij_obj, htpyProj1_nontrivial, ?_⟩
  rintro ⟨Gbar', hExt⟩
  have h11 : catZ4.comp (X := ()) (Y := ()) (Z := ()) Z4.z1 Z4.z1 =
             inclZ2Z4.map (X := ()) (Y := ()) true := rfl
  have hsq : ∃ h : (HoCat catZ2xZ2 htpyProj1).Hom () (),
      (HoCat catZ2xZ2 htpyProj1).comp h h =
      (funComp (hoProj catZ2xZ2 htpyProj1) funG).map (X := ()) (Y := ()) true := by
    have hgen : ∀ (F0 : CatFunctor catZ2 (HoCat catZ2xZ2 htpyProj1)),
        funComp Gbar' inclZ2Z4 = F0 →
        ∃ h : (HoCat catZ2xZ2 htpyProj1).Hom (F0.obj ()) (F0.obj ()),
          (HoCat catZ2xZ2 htpyProj1).comp h h = F0.map (X := ()) (Y := ()) true := by
      intro F0 h0
      subst h0
      refine ⟨Gbar'.map (X := ()) (Y := ()) Z4.z1, ?_⟩
      exact (Gbar'.map_comp (X := ()) (Y := ()) (Z := ()) Z4.z1 Z4.z1).symm.trans (congrArg (Gbar'.map (X := ()) (Y := ())) h11)
    exact hgen (funComp (hoProj catZ2xZ2 htpyProj1) funG) hExt
  obtain ⟨h, hh⟩ := hsq
  have hv := congrArg hoProj1Val hh
  rw [hoProj1Val_comp] at hv
  cases hb : hoProj1Val h <;> rw [hb] at hv <;> exact Bool.noConfusion hv

theorem main_proof :
    (∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B)
      (F : CatFunctor A M) (Gbar : CatFunctor B M),
      IsBijectiveOnObj i →
      LevelwiseHtpyEquiv H i F Gbar →
      ∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F) ∧
    (∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      (∀ Fbar : CatFunctor B M, funComp Fbar i = F →
        funComp (funComp (hoProj M H) Fbar) i = funComp (hoProj M H) F) ∧
      (∀ (Fbar : CatFunctor B M), funComp Fbar i = F →
        ∀ (a : A.Obj) (f : A.Hom a a) (g : B.Hom (i.obj a) (i.obj a)),
          B.comp g g = i.map f →
          ∃ h : M.Hom (F.obj a) (F.obj a), M.comp h h = F.map f)) ∧
    (∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Fbar : CatFunctor B M, funComp Fbar i = F) ∧
      (∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F ∧
        ∃ (X Y : B.Obj) (g1 g2 : B.Hom X Y), Fbar'.map g1 ≠ Fbar'.map g2)) ∧
    (∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (G : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Gbar' : CatFunctor B (HoCat M H),
        funComp Gbar' i = funComp (hoProj M H) G)) :=
  ⟨part1_rectification, part2_obstruction, part3_positive, part4_negative⟩

end OMA.P_mo_301951

theorem OMA.solution : type_of% @OMA.S_mo_301951.main :=
  OMA.P_mo_301951.main_proof
