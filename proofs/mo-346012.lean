import OMAStatements.S_mo_346012

open OMA.S_mo_346012

theorem mo346012_sig_cast {α : Type} {β : α → Type} {A B : α} (h : A = B) {s : β A} {t : β B}
    (H : (⟨A, s⟩ : Σ a, β a) = ⟨B, t⟩) : h ▸ s = t := by
  subst h
  exact eq_of_heq (Sigma.mk.inj H).2

theorem mo346012_sig_of_cast {α : Type} {β : α → Type} {A B : α} (h : A = B) {s : β A} {t : β B}
    (H : h ▸ s = t) : (⟨A, s⟩ : Σ a, β a) = ⟨B, t⟩ := by
  subst h
  exact congrArg (Sigma.mk A) H

def mo346012_toLax (M : StrictMonCat) (F : Presheaf M) (L : StrictMonoidalFibLift M F) :
    LaxMonoidalPresheaf M F where
  e := L.unitElem
  μ := fun _ _ x y => L.tensorObj x y
  μ_nat := fun f g _ _ => L.tensorMor_closed f g rfl rfl
  μ_assoc := fun X Y Z x y z => mo346012_sig_cast _ (L.tensor_assoc_obj X Y Z x y z)
  μ_left_unit := fun X x => mo346012_sig_cast _ (L.unit_tensor_obj X x)
  μ_right_unit := fun X x => mo346012_sig_cast _ (L.tensor_unit_obj X x)

def mo346012_ofLax (M : StrictMonCat) (F : Presheaf M) (L : LaxMonoidalPresheaf M F) :
    StrictMonoidalFibLift M F where
  unitElem := L.e
  tensorObj := fun x y => L.μ _ _ x y
  tensorMor_closed := fun f g h1 h2 => by
    subst h1
    subst h2
    exact L.μ_nat f g _ _
  tensor_assoc_obj := fun X Y Z x y z =>
    mo346012_sig_of_cast _ (L.μ_assoc X Y Z x y z)
  unit_tensor_obj := fun X x => mo346012_sig_of_cast _ (L.μ_left_unit X x)
  tensor_unit_obj := fun X x => mo346012_sig_of_cast _ (L.μ_right_unit X x)

def mo346012_toLaxCo (M : StrictMonCat) (F : CoPresheaf M)
    (L : StrictMonoidalOpFibLift M F) : LaxMonoidalCoPresheaf M F where
  e := L.unitElem
  μ := fun _ _ x y => L.tensorObj x y
  μ_nat := fun f g _ _ => L.tensorMor_closed f g rfl rfl
  μ_assoc := fun X Y Z x y z => mo346012_sig_cast _ (L.tensor_assoc_obj X Y Z x y z)
  μ_left_unit := fun X x => mo346012_sig_cast _ (L.unit_tensor_obj X x)
  μ_right_unit := fun X x => mo346012_sig_cast _ (L.tensor_unit_obj X x)

def mo346012_ofLaxCo (M : StrictMonCat) (F : CoPresheaf M)
    (L : LaxMonoidalCoPresheaf M F) : StrictMonoidalOpFibLift M F where
  unitElem := L.e
  tensorObj := fun x y => L.μ _ _ x y
  tensorMor_closed := fun f g h1 h2 => by
    subst h1
    subst h2
    exact L.μ_nat f g _ _
  tensor_assoc_obj := fun X Y Z x y z =>
    mo346012_sig_of_cast _ (L.μ_assoc X Y Z x y z)
  unit_tensor_obj := fun X x => mo346012_sig_of_cast _ (L.μ_left_unit X x)
  tensor_unit_obj := fun X x => mo346012_sig_of_cast _ (L.μ_right_unit X x)

theorem mo346012_part1 (M : StrictMonCat) (F : Presheaf M) :
    Nonempty (StrictMonoidalFibLift M F ≃ LaxMonoidalPresheaf M F) :=
  ⟨{ toFun := mo346012_toLax M F
     invFun := mo346012_ofLax M F
     left_inv := fun L => by cases L; rfl
     right_inv := fun L => by cases L; rfl }⟩

theorem mo346012_part2 (M : StrictMonCat) (F : CoPresheaf M) :
    Nonempty (StrictMonoidalOpFibLift M F ≃ LaxMonoidalCoPresheaf M F) :=
  ⟨{ toFun := mo346012_toLaxCo M F
     invFun := mo346012_ofLaxCo M F
     left_inv := fun L => by cases L; rfl
     right_inv := fun L => by cases L; rfl }⟩

theorem mo346012_part3 (C : SmallCat) (F : CoPresheaf (EndMonCat C))
    (L : StrictMonoidalOpFibLift (EndMonCat C) F) (T : MonadOn C) :
    Nonempty (MonoidData (F.obj T.T)) := by
  refine ⟨{ one := F.map (X := (EndMonCat C).unit) (Y := T.T) T.η L.unitElem
            mul := fun a b => F.map (X := (EndMonCat C).tensor T.T T.T) (Y := T.T) T.m
              (L.tensorObj a b)
            mul_assoc := ?_, one_mul := ?_, mul_one := ?_ }⟩
  · intro a b c
    have e1 := L.tensorMor_closed (x' := L.tensorObj a b) (y' := c) T.m
      ((EndMonCat C).id T.T) rfl (F.map_id _ c)
    have e2 := L.tensorMor_closed (x' := a) (y' := L.tensorObj b c) ((EndMonCat C).id T.T)
      T.m (F.map_id _ a) rfl
    have hz := mo346012_sig_cast ((EndMonCat C).tensor_assoc T.T T.T T.T)
      (L.tensor_assoc_obj T.T T.T T.T a b c)
    have hz' : L.tensorObj (L.tensorObj a b) c = L.tensorObj a (L.tensorObj b c) := hz
    have s1 : F.map T.m (L.tensorObj (F.map T.m (L.tensorObj a b)) c) =
        F.map (endoNatComp (endoNatHComp T.m (endoNatId T.T)) T.m)
          (L.tensorObj (L.tensorObj a b) c) :=
      (congrArg (F.map T.m) e1.symm).trans (F.map_comp _ _ _).symm
    have s2 : F.map T.m (L.tensorObj a (F.map T.m (L.tensorObj b c))) =
        F.map (endoNatComp (endoNatHComp (endoNatId T.T) T.m) T.m)
          (L.tensorObj a (L.tensorObj b c)) :=
      (congrArg (F.map T.m) e2.symm).trans (F.map_comp _ _ _).symm
    have mid : F.map (endoNatComp (endoNatHComp T.m (endoNatId T.T)) T.m)
          (L.tensorObj (L.tensorObj a b) c) =
        F.map (endoNatComp (endoNatHComp (endoNatId T.T) T.m) T.m)
          (L.tensorObj a (L.tensorObj b c)) :=
      (congrArg (fun φ => F.map φ (L.tensorObj (L.tensorObj a b) c)) T.assoc).trans
        (congrArg (F.map (endoNatComp (endoNatHComp (endoNatId T.T) T.m) T.m)) hz')
    exact s1.trans (mid.trans s2.symm)
  · intro a
    have e1 := L.tensorMor_closed (x' := L.unitElem) (y' := a) T.η
      ((EndMonCat C).id T.T) rfl (F.map_id _ a)
    have hu : L.tensorObj L.unitElem a = a :=
      mo346012_sig_cast ((EndMonCat C).unit_tensor T.T) (L.unit_tensor_obj _ a)
    have s1 : F.map T.m (L.tensorObj (F.map T.η L.unitElem) a) =
        F.map (endoNatComp (endoNatHComp T.η (endoNatId T.T)) T.m)
          (L.tensorObj L.unitElem a) :=
      (congrArg (F.map T.m) e1.symm).trans (F.map_comp _ _ _).symm
    have h3 : F.map (endoNatComp (endoNatHComp T.η (endoNatId T.T)) T.m)
        (L.tensorObj L.unitElem a) = F.map (endoNatId T.T) (L.tensorObj L.unitElem a) :=
      congrArg (fun φ => F.map φ (L.tensorObj L.unitElem a)) T.left_unit
    exact s1.trans (h3.trans ((F.map_id _ _).trans hu))
  · intro a
    have e1 := L.tensorMor_closed (x' := a) (y' := L.unitElem) ((EndMonCat C).id T.T) T.η
      (F.map_id _ a) rfl
    have hu : L.tensorObj a L.unitElem = a :=
      mo346012_sig_cast ((EndMonCat C).tensor_unit T.T) (L.tensor_unit_obj _ a)
    have s1 : F.map T.m (L.tensorObj a (F.map T.η L.unitElem)) =
        F.map (endoNatComp (endoNatHComp (endoNatId T.T) T.η) T.m)
          (L.tensorObj a L.unitElem) :=
      (congrArg (F.map T.m) e1.symm).trans (F.map_comp _ _ _).symm
    have h3 : F.map (endoNatComp (endoNatHComp (endoNatId T.T) T.η) T.m)
        (L.tensorObj a L.unitElem) = F.map (endoNatId T.T) (L.tensorObj a L.unitElem) :=
      congrArg (fun φ => F.map φ (L.tensorObj a L.unitElem)) T.right_unit
    exact s1.trans (h3.trans ((F.map_id _ _).trans hu))

theorem mo346012_part4 (C : SmallCat) (F : Presheaf (EndMonCat C))
    (L : StrictMonoidalFibLift (EndMonCat C) F) (W : ComonadOn C) :
    Nonempty (MonoidData (F.obj W.W)) := by
  refine ⟨{ one := F.map (X := W.W) (Y := (EndMonCat C).unit) W.ε L.unitElem
            mul := fun a b => F.map (X := W.W) (Y := (EndMonCat C).tensor W.W W.W) W.δ
              (L.tensorObj a b)
            mul_assoc := ?_, one_mul := ?_, mul_one := ?_ }⟩
  · intro a b c
    have e1 := L.tensorMor_closed (x := L.tensorObj a b) (y := c) W.δ
      ((EndMonCat C).id W.W) rfl (F.map_id _ c)
    have e2 := L.tensorMor_closed (x := a) (y := L.tensorObj b c) ((EndMonCat C).id W.W)
      W.δ (F.map_id _ a) rfl
    have hz := mo346012_sig_cast ((EndMonCat C).tensor_assoc W.W W.W W.W)
      (L.tensor_assoc_obj W.W W.W W.W a b c)
    have hz' : L.tensorObj (L.tensorObj a b) c = L.tensorObj a (L.tensorObj b c) := hz
    have s1 : F.map W.δ (L.tensorObj (F.map W.δ (L.tensorObj a b)) c) =
        F.map (endoNatComp W.δ (endoNatHComp W.δ (endoNatId W.W)))
          (L.tensorObj (L.tensorObj a b) c) :=
      (congrArg (F.map W.δ) e1.symm).trans (F.map_comp _ _ _).symm
    have s2 : F.map W.δ (L.tensorObj a (F.map W.δ (L.tensorObj b c))) =
        F.map (endoNatComp W.δ (endoNatHComp (endoNatId W.W) W.δ))
          (L.tensorObj a (L.tensorObj b c)) :=
      (congrArg (F.map W.δ) e2.symm).trans (F.map_comp _ _ _).symm
    have mid : F.map (endoNatComp W.δ (endoNatHComp W.δ (endoNatId W.W)))
          (L.tensorObj (L.tensorObj a b) c) =
        F.map (endoNatComp W.δ (endoNatHComp (endoNatId W.W) W.δ))
          (L.tensorObj a (L.tensorObj b c)) :=
      (congrArg (fun φ => F.map φ (L.tensorObj (L.tensorObj a b) c)) W.coassoc).trans
        (congrArg (F.map (endoNatComp W.δ (endoNatHComp (endoNatId W.W) W.δ))) hz')
    exact s1.trans (mid.trans s2.symm)
  · intro a
    have e1 := L.tensorMor_closed (x := L.unitElem) (y := a) W.ε
      ((EndMonCat C).id W.W) rfl (F.map_id _ a)
    have hu : L.tensorObj L.unitElem a = a :=
      mo346012_sig_cast ((EndMonCat C).unit_tensor W.W) (L.unit_tensor_obj _ a)
    have s1 : F.map W.δ (L.tensorObj (F.map W.ε L.unitElem) a) =
        F.map (endoNatComp W.δ (endoNatHComp W.ε (endoNatId W.W)))
          (L.tensorObj L.unitElem a) :=
      (congrArg (F.map W.δ) e1.symm).trans (F.map_comp _ _ _).symm
    have h3 : F.map (endoNatComp W.δ (endoNatHComp W.ε (endoNatId W.W)))
        (L.tensorObj L.unitElem a) = F.map (endoNatId W.W) (L.tensorObj L.unitElem a) :=
      congrArg (fun φ => F.map φ (L.tensorObj L.unitElem a)) W.left_counit
    exact s1.trans (h3.trans ((F.map_id _ _).trans hu))
  · intro a
    have e1 := L.tensorMor_closed (x := a) (y := L.unitElem) ((EndMonCat C).id W.W) W.ε
      (F.map_id _ a) rfl
    have hu : L.tensorObj a L.unitElem = a :=
      mo346012_sig_cast ((EndMonCat C).tensor_unit W.W) (L.tensor_unit_obj _ a)
    have s1 : F.map W.δ (L.tensorObj a (F.map W.ε L.unitElem)) =
        F.map (endoNatComp W.δ (endoNatHComp (endoNatId W.W) W.ε))
          (L.tensorObj a L.unitElem) :=
      (congrArg (F.map W.δ) e1.symm).trans (F.map_comp _ _ _).symm
    have h3 : F.map (endoNatComp W.δ (endoNatHComp (endoNatId W.W) W.ε))
        (L.tensorObj a L.unitElem) = F.map (endoNatId W.W) (L.tensorObj a L.unitElem) :=
      congrArg (fun φ => F.map φ (L.tensorObj a L.unitElem)) W.right_counit
    exact s1.trans (h3.trans ((F.map_id _ _).trans hu))

def mo346012_notE : EndoFunctor boolCat where
  obj := fun b => !b
  map := fun f => ⟨congrArg (fun b => !b) f.down⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def mo346012_constF : EndoFunctor boolCat where
  obj := fun _ => false
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem mo346012_xconst : Nonempty (brokenPresheaf.obj mo346012_constF) :=
  ⟨⟨fun h => Bool.false_ne_true h.2⟩⟩

theorem mo346012_xnot : Nonempty (brokenPresheaf.obj mo346012_notE) :=
  ⟨⟨fun h => Bool.false_ne_true h.2⟩⟩

theorem mo346012_part5 :
    (constTrueMonad.T.obj false ≠ false ∧
      constFalseComonad.W.obj true ≠ true ∧
      ∃ (_ : StrictMonoidalOpFibLift (EndMonCat arrowCat) natCoPresheaf)
        (M : MonoidData (natCoPresheaf.obj constTrueMonad.T)),
        M.one ≠ (1 : Nat) ∧ M.mul (1 : Nat) (1 : Nat) ≠ (1 : Nat)) ∧
     (Nonempty (brokenPresheaf.obj (endoId boolCat)) ∧
      (StrictMonoidalFibLift (EndMonCat boolCat) brokenPresheaf → False) ∧
      (LaxMonoidalPresheaf (EndMonCat boolCat) brokenPresheaf → False)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Bool.noConfusion
  · exact Bool.noConfusion
  · refine ⟨{ unitElem := (0 : Nat)
              tensorObj := fun x y => Nat.add x y
              tensorMor_closed := ?_
              tensor_assoc_obj := ?_
              unit_tensor_obj := ?_
              tensor_unit_obj := ?_ },
            { one := (0 : Nat), mul := fun a b => Nat.add a b,
              mul_assoc := ?_, one_mul := ?_, mul_one := ?_ }, ?_, ?_⟩
    · intro X' X Y' Y x' x y' y f g h1 h2
      have h1' : x' = x := h1
      have h2' : y' = y := h2
      subst h1'
      subst h2'
      rfl
    · intro X Y Z x y z
      exact Sigma.ext rfl (heq_of_eq (Nat.add_assoc x y z))
    · intro X x
      exact Sigma.ext rfl (heq_of_eq (Nat.zero_add x))
    · intro X x
      exact Sigma.ext rfl (heq_of_eq (Nat.add_zero x))
    · intro a b c
      exact Nat.add_assoc a b c
    · intro a
      exact Nat.zero_add a
    · intro a
      exact Nat.add_zero a
    · intro h
      exact Nat.zero_ne_one h
    · intro h
      have h' : (1 : Nat) + 1 = 1 := h
      omega
  · exact ⟨⟨fun h => Bool.false_ne_true h.1⟩⟩
  · intro L
    obtain ⟨x⟩ := mo346012_xconst
    obtain ⟨y⟩ := mo346012_xnot
    have z := L.tensorObj (X := mo346012_notE) (Y := mo346012_constF) y x
    exact z.down ⟨rfl, rfl⟩
  · intro L
    obtain ⟨x⟩ := mo346012_xconst
    obtain ⟨y⟩ := mo346012_xnot
    have z := L.μ mo346012_notE mo346012_constF y x
    exact z.down ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_346012.main :=
  ⟨fun M F => mo346012_part1 M F, fun M F => mo346012_part2 M F,
    fun C F L T => mo346012_part3 C F L T, fun C F L W => mo346012_part4 C F L W,
    mo346012_part5⟩
