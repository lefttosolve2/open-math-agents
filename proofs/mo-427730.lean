import OMAStatements.S_mo_427730

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

private def reflect (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1
private def weakClass (x : Fin 3) : Bool := decide (x = 2)
private def incl (x : Fin 2) : Fin 3 := if x = 1 then 2 else 0

private theorem connection : GaloisConnection reflect incl := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

private def eqThrough {P : Type} [Preorder P] {Q : Type} (p : P → Q) :
    MorphismProperty P :=
  fun X Y _ => p X = p Y

private theorem twoOfThree {P Q : Type} [Preorder P] (p : P → Q) :
    (eqThrough p).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := hf.trans hg
  of_postcomp _ _ hg hfg := hfg.trans hg.symm
  of_precomp _ _ hf hfg := hf.symm.trans hfg

private theorem stableInPoset {P : Type} [PartialOrder P] (W : MorphismProperty P) :
    W.IsStableUnderRetracts := by
  constructor
  intro X Y Z T f g r hg
  have hx : X = Z := le_antisymm r.i.left.le r.r.left.le
  have hy : Y = T := le_antisymm r.i.right.le r.r.right.le
  subst Z
  subst T
  rw [Subsingleton.elim f g]
  exact hg

private theorem thinLift {P : Type} [Preorder P] {X Y A B : P}
    (i : X ⟶ Y) (p : A ⟶ B)
    (h : X ≤ A → Y ≤ B → Y ≤ A) : HasLiftingProperty i p := by
  constructor
  intro f g sq
  exact ⟨⟨⟨homOfLE (h f.le g.le), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

private def cofs : MorphismProperty (Fin 3) :=
  fun X Y _ => X = Y ∨ Y = 2

private theorem cofs_eq_of_weak {X Y : Fin 3} (f : X ⟶ Y)
    (hf : cofs f) (hw : eqThrough weakClass f) : X = Y := by
  change X = Y ∨ Y = 2 at hf
  change weakClass X = weakClass Y at hw
  rcases hf with h | rfl
  · exact h
  · by_contra h
    simp [weakClass, h] at hw

private theorem cofs_of_not_weak {X Y : Fin 3} (f : X ⟶ Y)
    (hw : ¬ eqThrough weakClass f) : cofs f := by
  right
  have hle := f.le
  change weakClass X ≠ weakClass Y at hw
  by_contra hY
  have hX : X ≠ 2 := by omega
  exact hw (by simp [weakClass, hX, hY])

private noncomputable abbrev model3 : ModelCategory (Fin 3) := by
  letI : CategoryWithWeakEquivalences (Fin 3) := ⟨eqThrough weakClass⟩
  letI : CategoryWithFibrations (Fin 3) := ⟨⊤⟩
  letI : CategoryWithCofibrations (Fin 3) := ⟨cofs⟩
  refine { categoryWithWeakEquivalences := ⟨eqThrough weakClass⟩
           categoryWithFibrations := ⟨⊤⟩
           categoryWithCofibrations := ⟨cofs⟩
           cm2 := twoOfThree weakClass
           cm3a := stableInPoset _
           cm3b := stableInPoset _
           cm3c := stableInPoset _
           cm4a := ?_, cm4b := ?_, cm5a := ?_, cm5b := ?_ }
  · intro X Y A B i p hi hw _
    have h : X = Y := cofs_eq_of_weak i hi.mem hw.mem
    subst Y
    exact thinLift i p (fun h _ => h)
  · intro X Y A B i p hi _ hw
    refine thinLift i p (fun h₁ h₂ => ?_)
    rcases hi.mem with h | rfl
    · exact h ▸ h₁
    · have hb : B = 2 := by omega
      subst B
      have h : A = 2 := by
        by_contra hne
        have hh : weakClass A = weakClass 2 := hw.mem
        simp [weakClass, hne] at hh
      simp [h]
  · constructor
    intro X Y f
    exact ⟨{ Z := X, i := 𝟙 X, p := f, fac := Subsingleton.elim _ _
             hi := ⟨Or.inl rfl, rfl⟩, hp := trivial }⟩
  · constructor
    intro X Y f
    by_cases hw : eqThrough weakClass f
    · exact ⟨{ Z := X, i := 𝟙 X, p := f, fac := Subsingleton.elim _ _
               hi := Or.inl rfl, hp := ⟨trivial, hw⟩ }⟩
    · exact ⟨{ Z := Y, i := f, p := 𝟙 Y, fac := Subsingleton.elim _ _
               hi := cofs_of_not_weak f hw, hp := ⟨trivial, rfl⟩ }⟩

private noncomputable abbrev model2 : ModelCategory (Fin 2) := by
  letI : CategoryWithWeakEquivalences (Fin 2) := ⟨eqThrough id⟩
  letI : CategoryWithFibrations (Fin 2) := ⟨⊤⟩
  letI : CategoryWithCofibrations (Fin 2) := ⟨⊤⟩
  refine { categoryWithWeakEquivalences := ⟨eqThrough id⟩
           categoryWithFibrations := ⟨⊤⟩
           categoryWithCofibrations := ⟨⊤⟩
           cm2 := twoOfThree id
           cm3a := stableInPoset _
           cm3b := stableInPoset _
           cm3c := stableInPoset _
           cm4a := ?_, cm4b := ?_, cm5a := ?_, cm5b := ?_ }
  · intro X Y A B i p _ hw _
    have h : X = Y := hw.mem
    subst Y
    exact thinLift i p (fun h _ => h)
  · intro X Y A B i p _ _ hw
    have h : A = B := hw.mem
    subst B
    exact thinLift i p (fun _ h => h)
  · constructor
    intro X Y f
    exact ⟨{ Z := X, i := 𝟙 X, p := f, fac := Subsingleton.elim _ _
             hi := ⟨trivial, rfl⟩, hp := trivial }⟩
  · constructor
    intro X Y f
    exact ⟨{ Z := Y, i := f, p := 𝟙 Y, fac := Subsingleton.elim _ _
             hi := trivial, hp := ⟨trivial, rfl⟩ }⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427730.main) := by
  intro h
  letI := model3
  letI := model2
  let L := connection.monotone_l.functor
  let R := connection.monotone_u.functor
  have hback : ∀ x : Fin 2, reflect (incl x) = x := by
    intro x
    fin_cases x <;> decide
  have hfull : R.Full := by
    constructor
    intro X Y f
    refine ⟨homOfLE ?_, Subsingleton.elim _ _⟩
    have hf : incl X ≤ incl Y := f.le
    simpa only [hback] using connection.monotone_l hf
  have hfaith : R.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hwR : ∀ ⦃X Y : Fin 2⦄ (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence (R.map f) := by
    intro X Y f hf
    have he : X = Y := hf.mem
    subst Y
    exact ⟨rfl⟩
  have hcR : ∀ ⦃X Y : Fin 2⦄ (f : X ⟶ Y),
      Cofibration (R.map f) := by
    intro X Y f
    constructor
    change (incl X = incl Y ∨ incl Y = 2)
    have hle := f.le
    fin_cases X <;> fin_cases Y <;> first | decide | exact (by decide : ¬ _ ≤ _ ) hle | contradiction
  have hwL : ∀ ⦃X Y : Fin 3⦄ (f : X ⟶ Y), Cofibration f →
      WeakEquivalence f →
      WeakEquivalence (L.map f) :=
    by
      intro X Y g hc hw
      have he : X = Y := cofs_eq_of_weak g hc.mem hw.mem
      subst Y
      exact ⟨rfl⟩
  let f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  have hcof : IsCofibrant (0 : Fin 3) := by
    have he : (⊥_ (Fin 3)) = 0 := le_antisymm (initial.to 0).le (Fin.zero_le _)
    exact ⟨Or.inl he⟩
  have hn : ¬ WeakEquivalence (L.map f) := by
    intro hw
    have he : reflect 0 = reflect 1 := hw.mem
    change (0 : Fin 2) = 1 at he
    exact (by decide : (0 : Fin 2) ≠ 1) he
  exact hn ((@h _ _ _ _ model3 model2 L R ⟨connection.adjunction⟩ hfull hfaith hwR
    (fun _ _ _ _ => ⟨trivial⟩) (fun _ _ f _ => hcR f)
    (fun _ _ _ _ => ⟨trivial⟩) (fun _ _ f hc hw => ⟨⟨trivial⟩, hwL f hc hw⟩)
    _ _ f hcof ⟨trivial⟩ ⟨rfl⟩).1)
