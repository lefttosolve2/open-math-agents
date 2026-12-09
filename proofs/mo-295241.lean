import OMAStatements.S_mo_295241

namespace OMA.P_mo_295241

open OMA.S_mo_295241

/-! ### Helper extensionality & congruence lemmas -/

private lemma starQuiverHom_ext {Q R : StarQuiver} {φ ψ : StarQuiverHom Q R}
    (hV : φ.onV = ψ.onV)
    (hE : ∀ (a b : Q.V) (e : Q.E a b), HEq (φ.onE e) (ψ.onE e)) :
    φ = ψ := by
  cases φ with
  | mk onV₁ onE₁ _ _ =>
    cases ψ with
    | mk onV₂ onE₂ _ _ =>
      dsimp only at hV hE
      cases hV
      have hE' : @onE₁ = @onE₂ := by
        funext a b e
        exact eq_of_heq (hE a b e)
      cases hE'
      rfl

private lemma starCatHom_ext {C D : StarCat} {F G : StarCatHom C D}
    (hObj : F.obj = G.obj)
    (hMap : ∀ (a b : C.Obj) (f : C.Hom a b), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk obj₁ map₁ _ _ _ _ =>
    cases G with
    | mk obj₂ map₂ _ _ _ _ =>
      dsimp only at hObj hMap
      cases hObj
      have hMap' : @map₁ = @map₂ := by
        funext a b f
        exact eq_of_heq (hMap a b f)
      cases hMap'
      rfl

private lemma cat_id_heq (C : StarCat) {a b : C.Obj} (h : a = b) :
    HEq (C.id a) (C.id b) := by
  cases h
  exact HEq.rfl

private lemma cat_comp_heq (C : StarCat) {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : C.Hom b c) (g' : C.Hom b' c')
    (f : C.Hom a b) (f' : C.Hom a' b')
    (hg : HEq g g') (hf : HEq f f') :
    HEq (C.comp g f) (C.comp g' f') := by
  cases ha; cases hb; cases hc; cases hg; cases hf
  exact HEq.rfl

/-! ### Part 1: Free-forgetful adjunction (`*`-quivers ⊣ `*`-categories) -/

private def evalPath {Q : StarQuiver} {C : StarCat}
    (φ : StarQuiverHom Q (forgetStarCat C)) :
    ∀ {a b : Q.V}, Path Q a b → C.Hom (φ.onV a) (φ.onV b)
  | _, _, Path.nil a => C.id (φ.onV a)
  | _, _, Path.cons e p => C.comp (evalPath φ p) (φ.onE e)

private lemma evalPath_append {Q : StarQuiver} {C : StarCat}
    (φ : StarQuiverHom Q (forgetStarCat C)) :
    ∀ {a b c : Q.V} (p : Path Q a b) (q : Path Q b c),
      evalPath φ (Path.append p q) = C.comp (evalPath φ q) (evalPath φ p)
  | _, _, _, Path.nil _, q => (C.comp_id (evalPath φ q)).symm
  | _, _, _, Path.cons e p, q => by
    show C.comp (evalPath φ (Path.append p q)) (φ.onE e) =
      C.comp (evalPath φ q) (C.comp (evalPath φ p) (φ.onE e))
    rw [evalPath_append φ p q]
    exact C.comp_assoc (evalPath φ q) (evalPath φ p) (φ.onE e)

private lemma evalPath_star {Q : StarQuiver} {C : StarCat}
    (φ : StarQuiverHom Q (forgetStarCat C)) :
    ∀ {a b : Q.V} (p : Path Q a b),
      HEq (evalPath φ (Path.star p)) (C.starHom (evalPath φ p))
  | _, _, Path.nil a => by
    show HEq (C.id (φ.onV (Q.starV a))) (C.starHom (C.id (φ.onV a)))
    rw [C.starHom_id (φ.onV a)]
    exact cat_id_heq C (φ.onV_star a)
  | _, _, Path.cons e p => by
    show HEq (evalPath φ (Path.append (Path.star p) (Path.cons (Q.starE e) (Path.nil _))))
      (C.starHom (C.comp (evalPath φ p) (φ.onE e)))
    rw [evalPath_append φ]
    have hsc : C.starHom (C.comp (evalPath φ p) (φ.onE e)) =
        C.comp (C.starHom (φ.onE e)) (C.starHom (evalPath φ p)) :=
      C.starHom_comp (evalPath φ p) (φ.onE e)
    rw [hsc]
    have hsingle : evalPath φ (Path.cons (Q.starE e) (Path.nil _)) = φ.onE (Q.starE e) := by
      show C.comp (C.id _) (φ.onE (Q.starE e)) = φ.onE (Q.starE e)
      exact C.id_comp _
    rw [hsingle]
    exact cat_comp_heq C (φ.onV_star _) (φ.onV_star _) (φ.onV_star _)
      (φ.onE (Q.starE e)) (C.starHom (φ.onE e))
      (evalPath φ (Path.star p)) (C.starHom (evalPath φ p))
      (φ.onE_star e) (evalPath_star φ p)

private def liftStarQuiverHom (Q : StarQuiver) (C : StarCat)
    (φ : StarQuiverHom Q (forgetStarCat C)) : StarCatHom (freeStarCat Q) C where
  obj := φ.onV
  map := evalPath φ
  map_id _ := rfl
  map_comp g f := evalPath_append φ f g
  obj_star := φ.onV_star
  map_star := evalPath_star φ

private lemma evalPath_eq_map {Q : StarQuiver} {C : StarCat}
    (F : StarCatHom (freeStarCat Q) C) :
    ∀ {a b : Q.V} (p : Path Q a b),
      evalPath (restrictStarCatHom Q C F) p = F.map p
  | _, _, Path.nil a => (F.map_id a).symm
  | _, _, Path.cons e p => by
    show C.comp (evalPath (restrictStarCatHom Q C F) p) (F.map (singlePath Q e)) =
      F.map (Path.cons e p)
    rw [evalPath_eq_map F p]
    have hcomp : Path.cons e p = (freeStarCat Q).comp p (singlePath Q e) := rfl
    rw [hcomp, F.map_comp p (singlePath Q e)]
    rfl

private def adjEquiv (Q : StarQuiver) (C : StarCat) :
    StarCatHom (freeStarCat Q) C ≃ StarQuiverHom Q (forgetStarCat C) where
  toFun := restrictStarCatHom Q C
  invFun := liftStarQuiverHom Q C
  left_inv F := by
    apply starCatHom_ext
    · rfl
    intro a b p
    exact heq_of_eq (evalPath_eq_map F p)
  right_inv φ := by
    apply starQuiverHom_ext
    · rfl
    intro a b e
    apply heq_of_eq
    show C.comp (C.id (φ.onV b)) (φ.onE e) = φ.onE e
    exact C.id_comp (φ.onE e)

private lemma part1 (Q : StarQuiver) (C : StarCat) :
    ∃ e : StarCatHom (freeStarCat Q) C ≃ StarQuiverHom Q (forgetStarCat C),
      ∀ F : StarCatHom (freeStarCat Q) C, e F = restrictStarCatHom Q C F :=
  ⟨adjEquiv Q C, fun _ => rfl⟩

/-! ### Part 2: Naturality of restriction -/

private lemma part2 (Q : StarQuiver) (C D : StarCat)
    (G : StarCatHom C D) (F : StarCatHom (freeStarCat Q) C) :
    restrictStarCatHom Q D (compStarCatHom G F) =
      compStarQuiverHom (forgetStarCatHom G) (restrictStarCatHom Q C F) :=
  rfl

/-! ### Part 3: Bijection between `StarCat` structures on `C` and `PeriodTwoContraFunctor C` -/

private def starCatEquivContra (C : Cat) :
    { S : StarCat // S.toCat = C } ≃ PeriodTwoContraFunctor C where
  toFun := fun ⟨S, h⟩ => by
    cases h
    exact
      { mapObj := S.starObj
        mapObj_inv := S.starObj_starObj
        mapHom := S.starHom
        map_id := S.starHom_id
        map_comp := S.starHom_comp
        map_inv := S.starHom_starHom }
  invFun := fun F =>
    ⟨{ toCat := C
       starObj := F.mapObj
       starObj_starObj := F.mapObj_inv
       starHom := F.mapHom
       starHom_id := F.map_id
       starHom_comp := F.map_comp
       starHom_starHom := F.map_inv }, rfl⟩
  left_inv := fun ⟨S, h⟩ => by
    cases h
    rfl
  right_inv := fun _ => rfl

private lemma part3 (C : Cat) :
    Nonempty ({ S : StarCat // S.toCat = C } ≃ PeriodTwoContraFunctor C) :=
  ⟨starCatEquivContra C⟩

/-! ### Part 4 & 5: Dagger quivers/categories as the fixed-object special case -/

private lemma part4 (Q : StarQuiver) :
    IsDaggerQuiver Q ↔ IsDaggerCat (freeStarCat Q) :=
  Iff.rfl

private lemma part5 (C : StarCat) :
    IsDaggerCat (fixedDaggerCat C) :=
  fun _ => rfl

/-! ### Part 6: Non-dagger `*`-quiver & generated non-dagger `*`-category witness -/

private def nonDaggerQuiver : StarQuiver where
  V := Bool
  E _ _ := Unit
  starV := Bool.not
  starV_starV := Bool.not_not
  starE _ := ()
  starE_starE _ := HEq.rfl

private lemma part6 :
    ∃ (Q₀ : StarQuiver) (a b c : Q₀.V) (e₁ : Q₀.E a b) (e₂ : Q₀.E b c),
      ¬ IsDaggerQuiver Q₀ ∧
      ¬ IsDaggerCat (freeStarCat Q₀) ∧
      a ≠ Q₀.starV a ∧
      (freeStarCat Q₀).starHom ((freeStarCat Q₀).comp (singlePath Q₀ e₂) (singlePath Q₀ e₁)) =
        (freeStarCat Q₀).comp ((freeStarCat Q₀).starHom (singlePath Q₀ e₁))
          ((freeStarCat Q₀).starHom (singlePath Q₀ e₂)) :=
  ⟨nonDaggerQuiver, false, true, false, (), (),
    fun h => Bool.noConfusion (h false),
    fun h => Bool.noConfusion (h false),
    Bool.noConfusion,
    (freeStarCat nonDaggerQuiver).starHom_comp
      (singlePath nonDaggerQuiver (a := true) (b := false) ())
      (singlePath nonDaggerQuiver (a := false) (b := true) ())⟩

/-! ### Part 7: Non-trivial dagger `*`-quiver & generated dagger `*`-category witness -/

private def nontrivialDaggerQuiver : StarQuiver where
  V := Unit
  E _ _ := Bool
  starV _ := ()
  starV_starV _ := rfl
  starE := Bool.not
  starE_starE b := by rw [Bool.not_not]

private lemma part7 :
    ∃ (Q₁ : StarQuiver) (v : Q₁.V) (e₁ e₂ : Q₁.E v v),
      IsDaggerQuiver Q₁ ∧
      IsDaggerCat (freeStarCat Q₁) ∧
      e₁ ≠ e₂ ∧
      HEq (Q₁.starE e₁) e₂ :=
  ⟨nontrivialDaggerQuiver, (), false, true,
    fun _ => rfl,
    fun _ => rfl,
    Bool.noConfusion,
    HEq.rfl⟩

end OMA.P_mo_295241

open OMA.S_mo_295241 OMA.P_mo_295241 in
theorem OMA.solution : type_of% @OMA.S_mo_295241.main := by
  refine ⟨part1, part2, part3, part4, part5, part6, part7⟩
