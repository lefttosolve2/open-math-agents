import OMAStatements.S_mo_260168

open CategoryTheory CategoryTheory.Limits

namespace M260168

abbrev P (n : ℕ) : Type := Set.Iic (Set.Iio n)

abbrev Q : Type := {S : Set ℕ // S.Finite}

lemma incl_aux {n m : ℕ} (h : n ≤ m) (S : P n) : S.1 ⊆ Set.Iio m := by
  intro x hx
  exact Set.Iio_subset_Iio h ((S.2 : S.1 ⊆ Set.Iio n) hx)

def inclMap {n m : ℕ} (h : n ≤ m) (S : P n) : P m := ⟨S.1, incl_aux h S⟩

lemma inclMap_mono {n m : ℕ} (h : n ≤ m) : Monotone (inclMap h) := fun _ _ hST => hST

def inclFun {n m : ℕ} (h : n ≤ m) : P n ⥤ P m := (inclMap_mono h).functor

lemma functor_ext_thin {A B : Type} [Preorder A] [Preorder B] {G H : A ⥤ B}
    (h : ∀ x, G.obj x = H.obj x) : G = H :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

def Fseq : ℕ ⥤ Cat.{0, 0} where
  obj n := Cat.of (P n)
  map h := (inclFun (leOfHom h)).toCatHom
  map_id n := Cat.ext (functor_ext_thin (A := P n) (B := P n) (fun _ => rfl))
  map_comp {n _ k} _ _ := Cat.ext (functor_ext_thin (A := P n) (B := P k) (fun _ => rfl))

def legMap (n : ℕ) (S : P n) : Q := ⟨S.1, (Set.finite_Iio n).subset S.2⟩

lemma legMap_mono (n : ℕ) : Monotone (legMap n) := fun _ _ h => h

def legFun (n : ℕ) : P n ⥤ Q := (legMap_mono n).functor

def cocone : Cocone Fseq where
  pt := Cat.of Q
  ι :=
    { app := fun n => (legFun n).toCatHom
      naturality := fun n _ _ => Cat.ext (functor_ext_thin (A := P n) (B := Q) (fun _ => rfl)) }

lemma exists_bnd (S : Q) : ∃ n : ℕ, S.1 ⊆ Set.Iio n := by
  obtain ⟨M, hM⟩ := S.2.bddAbove
  exact ⟨M + 1, fun x hx => Nat.lt_succ_of_le (hM hx)⟩

noncomputable def bnd (S : Q) : ℕ := Classical.choose (exists_bnd S)

lemma bnd_spec (S : Q) : S.1 ⊆ Set.Iio (bnd S) := Classical.choose_spec (exists_bnd S)

lemma eq_of_legs {D : Type} [Category.{0} D] (A B : Q ⥤ D)
    (h : ∀ n, legFun n ⋙ A = legFun n ⋙ B) : A = B := by
  have hobj : ∀ S : Q, A.obj S = B.obj S := fun S =>
    Functor.congr_obj (h (bnd S)) ⟨S.1, bnd_spec S⟩
  refine CategoryTheory.Functor.ext hobj (fun S T f => ?_)
  have hS : S.1 ⊆ Set.Iio (max (bnd S) (bnd T)) :=
    (bnd_spec S).trans (Set.Iio_subset_Iio (le_max_left _ _))
  have hT : T.1 ⊆ Set.Iio (max (bnd S) (bnd T)) :=
    (bnd_spec T).trans (Set.Iio_subset_Iio (le_max_right _ _))
  exact Functor.congr_hom (h (max (bnd S) (bnd T)))
    (homOfLE (show (⟨S.1, hS⟩ : P (max (bnd S) (bnd T))) ≤ ⟨T.1, hT⟩ from leOfHom f))

section

variable (s : Cocone Fseq)

abbrev L (n : ℕ) : P n ⥤ s.pt := (s.ι.app n).toFunctor

lemma L_incl {n m : ℕ} (h : n ≤ m) : inclFun h ⋙ L s m = L s n :=
  congrArg Cat.Hom.toFunctor (s.w (homOfLE h))

abbrev val {n : ℕ} (S : Q) (h : S.1 ⊆ Set.Iio n) : s.pt := (L s n).obj ⟨S.1, h⟩

lemma val_irrel {n m : ℕ} (S : Q) (h : S.1 ⊆ Set.Iio n) (h' : S.1 ⊆ Set.Iio m) :
    val s S h = val s S h' := by
  rcases le_total n m with hnm | hnm
  · exact (Functor.congr_obj (L_incl s hnm) ⟨S.1, h⟩).symm
  · exact Functor.congr_obj (L_incl s hnm) ⟨S.1, h'⟩

def mapAt {n : ℕ} {S T : Q} (hS : S.1 ⊆ Set.Iio n) (hT : T.1 ⊆ Set.Iio n) (hST : S ≤ T) :
    val s S hS ⟶ val s T hT :=
  (L s n).map (homOfLE (show (⟨S.1, hS⟩ : P n) ≤ ⟨T.1, hT⟩ from hST))

lemma mapAt_incl {n m : ℕ} (h : n ≤ m) {S T : Q} (hS : S.1 ⊆ Set.Iio n) (hT : T.1 ⊆ Set.Iio n)
    (hS' : S.1 ⊆ Set.Iio m) (hT' : T.1 ⊆ Set.Iio m) (hST : S ≤ T) :
    mapAt s hS hT hST = eqToHom (val_irrel s S hS hS') ≫ mapAt s hS' hT' hST ≫
      eqToHom (val_irrel s T hT' hT) :=
  Functor.congr_hom (L_incl s h).symm (homOfLE (show (⟨S.1, hS⟩ : P n) ≤ ⟨T.1, hT⟩ from hST))

noncomputable abbrev dObj (S : Q) : s.pt := val s S (bnd_spec S)

noncomputable def mapAt' {n : ℕ} {S T : Q} (hS : S.1 ⊆ Set.Iio n) (hT : T.1 ⊆ Set.Iio n)
    (hST : S ≤ T) : dObj s S ⟶ dObj s T :=
  eqToHom (val_irrel s S (bnd_spec S) hS) ≫ mapAt s hS hT hST ≫
    eqToHom (val_irrel s T hT (bnd_spec T))

lemma mapAt'_indep_le {n m : ℕ} (h : n ≤ m) {S T : Q} (hS : S.1 ⊆ Set.Iio n)
    (hT : T.1 ⊆ Set.Iio n) (hS' : S.1 ⊆ Set.Iio m) (hT' : T.1 ⊆ Set.Iio m) (hST : S ≤ T) :
    mapAt' s hS hT hST = mapAt' s hS' hT' hST := by
  unfold mapAt'
  rw [mapAt_incl s h hS hT hS' hT' hST]
  simp

lemma mapAt'_indep {n m : ℕ} {S T : Q} (hS : S.1 ⊆ Set.Iio n)
    (hT : T.1 ⊆ Set.Iio n) (hS' : S.1 ⊆ Set.Iio m) (hT' : T.1 ⊆ Set.Iio m) (hST : S ≤ T) :
    mapAt' s hS hT hST = mapAt' s hS' hT' hST := by
  rcases le_total n m with h | h
  · exact mapAt'_indep_le s h hS hT hS' hT' hST
  · exact (mapAt'_indep_le s h hS' hT' hS hT hST).symm

lemma le_bnd2 (S T : Q) : S.1 ⊆ Set.Iio (max (bnd S) (bnd T)) :=
  (bnd_spec S).trans (Set.Iio_subset_Iio (le_max_left _ _))

lemma le_bnd2' (S T : Q) : T.1 ⊆ Set.Iio (max (bnd S) (bnd T)) :=
  (bnd_spec T).trans (Set.Iio_subset_Iio (le_max_right _ _))

noncomputable def dMap {S T : Q} (hST : S ≤ T) : dObj s S ⟶ dObj s T :=
  mapAt' s (le_bnd2 S T) (le_bnd2' S T) hST

lemma mapAt_refl {n : ℕ} {S : Q} (hS : S.1 ⊆ Set.Iio n) :
    mapAt s hS hS (le_refl S) = 𝟙 _ :=
  (L s n).map_id _

lemma mapAt_comp {n : ℕ} {S T U : Q} (hS : S.1 ⊆ Set.Iio n) (hT : T.1 ⊆ Set.Iio n)
    (hU : U.1 ⊆ Set.Iio n) (h1 : S ≤ T) (h2 : T ≤ U) :
    mapAt s hS hU (h1.trans h2) = mapAt s hS hT h1 ≫ mapAt s hT hU h2 :=
  (L s n).map_comp _ _

noncomputable def desc : Q ⥤ s.pt where
  obj := dObj s
  map {S T} f := dMap s (leOfHom f)
  map_id S := by
    have e : dMap s (le_refl S) = mapAt' s (bnd_spec S) (bnd_spec S) (le_refl S) :=
      mapAt'_indep s _ _ _ _ _
    show dMap s (le_refl S) = 𝟙 _
    rw [e]
    unfold mapAt'
    rw [mapAt_refl s]
    simp
  map_comp {S T U} f g := by
    show dMap s ((leOfHom f).trans (leOfHom g)) = dMap s (leOfHom f) ≫ dMap s (leOfHom g)
    set N := max (max (bnd S) (bnd T)) (bnd U) with hN
    have hSN : S.1 ⊆ Set.Iio N := (bnd_spec S).trans (Set.Iio_subset_Iio
      ((le_max_left _ _).trans (le_max_left _ _)))
    have hTN : T.1 ⊆ Set.Iio N := (bnd_spec T).trans (Set.Iio_subset_Iio
      ((le_max_right _ _).trans (le_max_left _ _)))
    have hUN : U.1 ⊆ Set.Iio N := (bnd_spec U).trans (Set.Iio_subset_Iio (le_max_right _ _))
    have e1 : dMap s ((leOfHom f).trans (leOfHom g)) =
        mapAt' s hSN hUN ((leOfHom f).trans (leOfHom g)) := mapAt'_indep s _ _ _ _ _
    have e2 : dMap s (leOfHom f) = mapAt' s hSN hTN (leOfHom f) := mapAt'_indep s _ _ _ _ _
    have e3 : dMap s (leOfHom g) = mapAt' s hTN hUN (leOfHom g) := mapAt'_indep s _ _ _ _ _
    rw [e1, e2, e3]
    unfold mapAt'
    rw [mapAt_comp s hSN hTN hUN (leOfHom f) (leOfHom g)]
    simp

lemma desc_fac (n : ℕ) : legFun n ⋙ desc s = L s n := by
  have hobj : ∀ x : P n, (legFun n ⋙ desc s).obj x = (L s n).obj x := fun x =>
    val_irrel s (legMap n x) (bnd_spec _) x.2
  refine CategoryTheory.Functor.ext hobj (fun x y f => ?_)
  have e : dMap s (leOfHom ((legFun n).map f)) =
      mapAt' s (n := n) (S := legMap n x) (T := legMap n y) x.2 y.2
        (leOfHom ((legFun n).map f)) := mapAt'_indep s _ _ _ _ _
  show dMap s (leOfHom ((legFun n).map f)) = _
  rw [e]
  rfl

end

noncomputable def isColimit : IsColimit cocone where
  desc s := (desc s).toCatHom
  fac s n := Cat.ext (desc_fac s n)
  uniq s _ hm := Cat.ext (eq_of_legs _ _ (fun n =>
    (congrArg Cat.Hom.toFunctor (hm n)).trans (desc_fac s n).symm))

lemma no_coprod : ¬ HasColimitsOfShape (Discrete ℕ) Q := by
  intro hc
  let G : Discrete ℕ ⥤ Q := Discrete.functor fun k : ℕ => (⟨{k}, Set.finite_singleton k⟩ : Q)
  have hG : HasColimit G := hc.has_colimit G
  have hk : ∀ k : ℕ, k ∈ (colimit G).1 := fun k => by
    have hle : G.obj ⟨k⟩ ≤ colimit G := leOfHom (colimit.ι G ⟨k⟩)
    exact hle (Set.mem_singleton k)
  exact (Set.infinite_univ.mono (fun k _ => hk k)) (colimit G).2

end M260168

open M260168 in
theorem OMA.solution : type_of% @OMA.S_mo_260168.main := by
  refine ⟨Fseq, cocone, ⟨isColimit⟩, ?_, ?_, ?_⟩
  · intro n
    exact (inferInstance : HasColimits (P n))
  · intro n m h
    show (inclFun (leOfHom h)).Full ∧ (inclFun (leOfHom h)).Faithful ∧
      Function.Injective (inclFun (leOfHom h)).obj
    refine ⟨⟨fun {X Y} f => ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩⟩,
      ⟨fun {X Y} f g _ => Subsingleton.elim _ _⟩, ?_⟩
    intro X Y hXY
    exact Subtype.ext (congrArg (fun S : P m => S.1) hXY)
  · intro hc
    exact no_coprod hc
