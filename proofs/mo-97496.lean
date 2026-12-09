import OMAStatements.S_mo_97496

open OMA.S_mo_97496

theorem part1 (C D : SmallCat.{0}) (L : CatFunctor C D) (R : CatFunctor D C)
    (A1 : Adjunction L R) (A2 : Adjunction R L) :
    ∃ M : FrobeniusMonad C, M.F = L.comp R :=
  ⟨{ F := L.comp R
     η := A1.unit
     η_nat := A1.unit_nat
     μ := fun x => R.map (A1.counit (L.obj x))
     μ_nat := fun {x y} f => by
       show C.comp (R.map (L.map (R.map (L.map f)))) (R.map (A1.counit (L.obj y))) =
         C.comp (R.map (A1.counit (L.obj x))) (R.map (L.map f))
       simp only [← R.map_comp]
       exact congrArg R.map (A1.counit_nat (L.map f))
     μ_η_left := fun x => A1.triangle_right (L.obj x)
     μ_η_right := fun x => by
       show C.comp (R.map (L.map (A1.unit x))) (R.map (A1.counit (L.obj x))) =
         C.id (R.obj (L.obj x))
       rw [← R.map_comp, A1.triangle_left, R.map_id]
     μ_assoc := fun x => by
       show C.comp (R.map (L.map (R.map (A1.counit (L.obj x))))) (R.map (A1.counit (L.obj x))) =
         C.comp (R.map (A1.counit (L.obj (R.obj (L.obj x))))) (R.map (A1.counit (L.obj x)))
       simp only [← R.map_comp]
       exact congrArg R.map (A1.counit_nat (A1.counit (L.obj x)))
     ε := A2.counit
     ε_nat := A2.counit_nat
     δ := fun x => R.map (A2.unit (L.obj x))
     δ_nat := fun {x y} f => by
       show C.comp (R.map (L.map f)) (R.map (A2.unit (L.obj y))) =
         C.comp (R.map (A2.unit (L.obj x))) (R.map (L.map (R.map (L.map f))))
       simp only [← R.map_comp]
       exact congrArg R.map (A2.unit_nat (L.map f))
     δ_ε_left := fun x => A2.triangle_left (L.obj x)
     δ_ε_right := fun x => by
       show C.comp (R.map (A2.unit (L.obj x))) (R.map (L.map (A2.counit x))) =
         C.id (R.obj (L.obj x))
       rw [← R.map_comp, A2.triangle_right x, R.map_id]
     δ_coassoc := fun x => by
       show C.comp (R.map (A2.unit (L.obj x))) (R.map (L.map (R.map (A2.unit (L.obj x))))) =
         C.comp (R.map (A2.unit (L.obj x))) (R.map (A2.unit (L.obj (R.obj (L.obj x)))))
       simp only [← R.map_comp]
       exact congrArg R.map (A2.unit_nat (A2.unit (L.obj x))).symm
     frob_left := fun x => by
       show C.comp (R.map (L.map (R.map (A2.unit (L.obj x)))))
           (R.map (A1.counit (L.obj (R.obj (L.obj x))))) =
         C.comp (R.map (A1.counit (L.obj x))) (R.map (A2.unit (L.obj x)))
       simp only [← R.map_comp]
       exact congrArg R.map (A1.counit_nat (A2.unit (L.obj x)))
     frob_right := fun x => by
       show C.comp (R.map (A2.unit (L.obj (R.obj (L.obj x)))))
           (R.map (L.map (R.map (A1.counit (L.obj x))))) =
         C.comp (R.map (A1.counit (L.obj x))) (R.map (A2.unit (L.obj x)))
       simp only [← R.map_comp]
       exact congrArg R.map (A2.unit_nat (A1.counit (L.obj x))).symm }, rfl⟩

def toAlg (C : SmallCat.{0}) (M : FrobeniusMonad C) : EndFrobeniusAlg C where
  carrier := M.F
  unit := ⟨M.η, M.η_nat⟩
  mul := ⟨M.μ, M.μ_nat⟩
  counit := ⟨M.ε, M.ε_nat⟩
  comul := ⟨M.δ, M.δ_nat⟩
  mul_unit_left := M.μ_η_left
  mul_unit_right := M.μ_η_right
  mul_assoc := M.μ_assoc
  comul_counit_left := M.δ_ε_left
  comul_counit_right := M.δ_ε_right
  comul_coassoc := M.δ_coassoc
  frob_left := M.frob_left
  frob_right := M.frob_right

def ofAlg (C : SmallCat.{0}) (A : EndFrobeniusAlg C) : FrobeniusMonad C where
  F := A.carrier
  η := A.unit.app
  η_nat := A.unit.nat
  μ := A.mul.app
  μ_nat := A.mul.nat
  μ_η_left := A.mul_unit_left
  μ_η_right := A.mul_unit_right
  μ_assoc := A.mul_assoc
  ε := A.counit.app
  ε_nat := A.counit.nat
  δ := A.comul.app
  δ_nat := A.comul.nat
  δ_ε_left := A.comul_counit_left
  δ_ε_right := A.comul_counit_right
  δ_coassoc := A.comul_coassoc
  frob_left := A.frob_left
  frob_right := A.frob_right

theorem part3 (C : SmallCat.{0}) : Nonempty (FrobeniusMonad C ≃ EndFrobeniusAlg C) :=
  ⟨{ toFun := toAlg C
     invFun := ofAlg C
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

theorem part4 (W : Type) (R : W → W → Prop)
    (hr : ∀ w, R w w) (hs : ∀ w v, R w v → R v w) (ht : ∀ u v w, R u v → R v w → R u w) :
    (∀ P w, P w → modalDiamond R P w) ∧
    (∀ P w, modalDiamond R (modalDiamond R P) w → modalDiamond R P w) ∧
    (∀ P w, modalBox R P w → P w) ∧
    (∀ P w, modalBox R P w → modalBox R (modalBox R P) w) ∧
    (∀ P Q, (∀ w, modalDiamond R P w → Q w) ↔ (∀ w, P w → modalBox R Q w)) ∧
    (∀ P Q w, modalDiamond R (fun v => P v ∧ modalBox R Q v) w ↔
      modalDiamond R P w ∧ modalBox R Q w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P w h
    exact ⟨w, hr w, h⟩
  · rintro P w ⟨v, hwv, u, hvu, hu⟩
    exact ⟨u, ht _ _ _ hwv hvu, hu⟩
  · intro P w h
    exact h w (hr w)
  · intro P w h v hwv u hvu
    exact h u (ht _ _ _ hwv hvu)
  · intro P Q
    constructor
    · intro h w hw v hwv
      exact h v ⟨w, hs _ _ hwv, hw⟩
    · rintro h w ⟨v, hwv, hv⟩
      exact h v hv w (hs _ _ hwv)
  · intro P Q w
    constructor
    · rintro ⟨v, hwv, hv, hq⟩
      refine ⟨⟨v, hwv, hv⟩, fun u hwu => hq u (ht _ _ _ (hs _ _ hwv) hwu)⟩
    · rintro ⟨⟨v, hwv, hv⟩, hq⟩
      exact ⟨v, hwv, hv, fun u hvu => hq u (ht _ _ _ hwv hvu)⟩

def gmap {X Y : Type} (r : X → Y → Prop) : Bool × X → Bool × Y → Prop :=
  fun p q => p.1 = q.1 ∧ r p.2 q.2

def gη (X : Type) : X → Bool × X → Prop := fun x q => q.1 = false ∧ x = q.2

def gμ (X : Type) : Bool × (Bool × X) → Bool × X → Prop :=
  fun p q => q.1 = Bool.xor p.1 p.2.1 ∧ p.2.2 = q.2

def gε (X : Type) : Bool × X → X → Prop := fun p y => p.1 = false ∧ p.2 = y

def gδ (X : Type) : Bool × X → Bool × (Bool × X) → Prop :=
  fun p q => p.1 = Bool.xor q.1 q.2.1 ∧ p.2 = q.2.2

theorem l_map_id (X : Type) : gmap (fun (x y : X) => x = y) = fun p q => p = q := by
  funext p q
  apply propext
  rcases p with ⟨a, x⟩
  rcases q with ⟨c, y⟩
  simp [gmap]

theorem l_map_comp {X Y Z : Type} (f : X → Y → Prop) (g : Y → Z → Prop) :
    gmap (fun a c => ∃ b, f a b ∧ g b c) =
      fun p r => ∃ q, gmap f p q ∧ gmap g q r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, z⟩
  cases a <;> cases c <;> simp [gmap, Prod.exists]

theorem l_η_nat {X Y : Type} (f : X → Y → Prop) :
    (fun x q => ∃ y, f x y ∧ gη Y y q) = (fun x q => ∃ p, gη X x p ∧ gmap f p q) := by
  funext x q
  apply propext
  rcases q with ⟨c, y⟩
  simp [gη, gmap, Prod.exists]
  exact and_comm

theorem l_μ_nat {X Y : Type} (f : X → Y → Prop) :
    (fun p r => ∃ q, gmap (gmap f) p q ∧ gμ Y q r) =
      (fun p r => ∃ q, gμ X p q ∧ gmap f q r) := by
  funext p r
  apply propext
  rcases p with ⟨a, b, x⟩
  rcases r with ⟨c, y⟩
  cases a <;> cases b <;> cases c <;> simp [gμ, gmap, Prod.exists]

theorem l_μ_η_left (X : Type) :
    (fun (p : Bool × X) r => ∃ q, gη (Bool × X) p q ∧ gμ X q r) = fun p r => p = r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, y⟩
  cases a <;> cases c <;> simp [gη, gμ, Prod.exists]

theorem l_μ_η_right (X : Type) :
    (fun (p : Bool × X) r => ∃ q, gmap (gη X) p q ∧ gμ X q r) = fun p r => p = r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, y⟩
  cases a <;> cases c <;> simp [gη, gμ, gmap, Prod.exists]

theorem l_μ_assoc (X : Type) :
    (fun (p : Bool × (Bool × (Bool × X))) r => ∃ q, gmap (gμ X) p q ∧ gμ X q r) =
      fun p r => ∃ q, gμ (Bool × X) p q ∧ gμ X q r := by
  funext p r
  apply propext
  rcases p with ⟨a, b, c, x⟩
  rcases r with ⟨d, y⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [gμ, gmap, Prod.exists]

theorem l_ε_nat {X Y : Type} (f : X → Y → Prop) :
    (fun p y' => ∃ q, gmap f p q ∧ gε Y q y') = fun p y' => ∃ q, gε X p q ∧ f q y' := by
  funext p y'
  apply propext
  rcases p with ⟨a, x⟩
  cases a <;> simp [gε, gmap]

theorem l_δ_nat {X Y : Type} (f : X → Y → Prop) :
    (fun p r => ∃ q, gmap f p q ∧ gδ Y q r) =
      fun p r => ∃ q, gδ X p q ∧ gmap (gmap f) q r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, d, y⟩
  cases a <;> cases c <;> cases d <;> simp [gδ, gmap, Prod.exists]

theorem l_δ_ε_left (X : Type) :
    (fun (p : Bool × X) r => ∃ q, gδ X p q ∧ gε (Bool × X) q r) = fun p r => p = r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, y⟩
  cases a <;> cases c <;> simp [gδ, gε, Prod.exists]

theorem l_δ_ε_right (X : Type) :
    (fun (p : Bool × X) r => ∃ q, gδ X p q ∧ gmap (gε X) q r) = fun p r => p = r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, y⟩
  cases a <;> cases c <;> simp [gδ, gε, gmap, Prod.exists]

theorem l_δ_coassoc (X : Type) :
    (fun (p : Bool × X) r => ∃ q, gδ X p q ∧ gmap (gδ X) q r) =
      fun p r => ∃ q, gδ X p q ∧ gδ (Bool × X) q r := by
  funext p r
  apply propext
  rcases p with ⟨a, x⟩
  rcases r with ⟨c, d, e, y⟩
  cases a <;> cases c <;> cases d <;> cases e <;> simp [gδ, gmap, Prod.exists]

theorem l_frob_left (X : Type) :
    (fun (p : Bool × (Bool × X)) r => ∃ q, gmap (gδ X) p q ∧ gμ (Bool × X) q r) =
      fun p r => ∃ q, gμ X p q ∧ gδ X q r := by
  funext p r
  apply propext
  rcases p with ⟨a, b, x⟩
  rcases r with ⟨c, d, y⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [gδ, gμ, gmap, Prod.exists]

theorem l_frob_right (X : Type) :
    (fun (p : Bool × (Bool × X)) r => ∃ q, gδ (Bool × X) p q ∧ gmap (gμ X) q r) =
      fun p r => ∃ q, gμ X p q ∧ gδ X q r := by
  funext p r
  apply propext
  rcases p with ⟨a, b, x⟩
  rcases r with ⟨c, d, y⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [gδ, gμ, gmap, Prod.exists]

def gF : CatFunctor relCat relCat where
  obj X := Bool × X
  map r := gmap r
  map_id a := l_map_id a
  map_comp f g := l_map_comp f g

def gM : FrobeniusMonad relCat where
  F := gF
  η X := gη X
  η_nat f := l_η_nat f
  μ X := gμ X
  μ_nat f := l_μ_nat f
  μ_η_left X := l_μ_η_left X
  μ_η_right X := l_μ_η_right X
  μ_assoc X := l_μ_assoc X
  ε X := gε X
  ε_nat f := l_ε_nat f
  δ X := gδ X
  δ_nat f := l_δ_nat f
  δ_ε_left X := l_δ_ε_left X
  δ_ε_right X := l_δ_ε_right X
  δ_coassoc X := l_δ_coassoc X
  frob_left X := l_frob_left X
  frob_right X := l_frob_right X

theorem part2 : ∃ M : FrobeniusMonad relCat, ∃ x y : M.F.obj Unit, x ≠ y :=
  ⟨gM, ((false, ()) : Bool × Unit), ((true, ()) : Bool × Unit), by
    intro h
    have h' : ((false, ()) : Bool × Unit) = ((true, ()) : Bool × Unit) := h
    simp at h'⟩

theorem OMA.solution : type_of% @OMA.S_mo_97496.main := by
  refine ⟨fun C D L R A1 A2 => part1 C D L R A1 A2, part2, part3, ?_⟩
  · intro W R hr hs ht
    exact part4 W R hr hs ht
