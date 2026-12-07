import OMAStatements.S_mo_255996

namespace Mo255996Proof

noncomputable section

open CategoryTheory MonoidalCategory

/-! ### Part 1: Symmetric monoidal localization and product universal property -/

private lemma part1 :
    ∀ {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative]
      (_ : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g))
      (L : C ⥤ D) [L.IsLocalization W],
      (L.prod L).IsLocalization (W.prod W) ∧
        (∃ M : MonoidalCategory D,
          letI : MonoidalCategory D := M
          ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided) := by
  intro C D _ _ _ _ W _ hW L _
  have : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W hW
  refine ⟨inferInstance, ?_⟩
  let ε : L.obj (𝟙_ C) ≅ L.obj (𝟙_ C) := Iso.refl _
  exact ⟨inferInstanceAs (MonoidalCategory (LocalizedMonoidal L W ε)),
    inferInstanceAs ((Localization.Monoidal.toMonoidalCategory L W ε).Monoidal),
    inferInstanceAs (SymmetricCategory (LocalizedMonoidal L W ε)),
    ⟨inferInstanceAs ((Localization.Monoidal.toMonoidalCategory L W ε).Braided)⟩⟩

/-! ### Part 2: Counterexample without identity condition in W -/

/-- The poset `ℕ × ℕ` ordered on the first coordinate within each fixed second-coordinate fiber. -/
private structure FiberPoset where
  x : ℕ
  y : ℕ

private instance : PartialOrder FiberPoset where
  le a b := a.x ≤ b.x ∧ a.y = b.y
  le_refl a := ⟨le_rfl, rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, h1.2.trans h2.2⟩
  le_antisymm a b h1 h2 := by
    cases a; cases b
    simp only [FiberPoset.mk.injEq]
    exact ⟨le_antisymm h1.1 h2.1, h1.2⟩

private abbrev CEx : Type := FiberPoset

private def tensorObjEx (a b : CEx) : CEx := ⟨a.x + b.x, a.y + b.y⟩

private def tensorHomEx {a₁ a₂ b₁ b₂ : CEx} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) :
    tensorObjEx a₁ b₁ ⟶ tensorObjEx a₂ b₂ :=
  homOfLE ⟨Nat.add_le_add (leOfHom f).1 (leOfHom g).1,
    congr_arg₂ (· + ·) (leOfHom f).2 (leOfHom g).2⟩

private def whiskerLeftEx (a : CEx) {b₁ b₂ : CEx} (g : b₁ ⟶ b₂) :
    tensorObjEx a b₁ ⟶ tensorObjEx a b₂ :=
  homOfLE ⟨Nat.add_le_add_left (leOfHom g).1 a.x, congr_arg (a.y + ·) (leOfHom g).2⟩

private def whiskerRightEx {a₁ a₂ : CEx} (f : a₁ ⟶ a₂) (b : CEx) :
    tensorObjEx a₁ b ⟶ tensorObjEx a₂ b :=
  homOfLE ⟨Nat.add_le_add_right (leOfHom f).1 b.x, congr_arg (· + b.y) (leOfHom f).2⟩

private local instance monoidalEx : MonoidalCategory CEx where
  tensorObj := tensorObjEx
  tensorHom := tensorHomEx
  whiskerLeft := whiskerLeftEx
  whiskerRight := whiskerRightEx
  tensorUnit := ⟨0, 0⟩
  associator a b c := eqToIso (by
    cases a; cases b; cases c
    simp [tensorObjEx, Nat.add_assoc])
  leftUnitor a := eqToIso (by
    cases a; simp [tensorObjEx])
  rightUnitor a := eqToIso (by
    cases a; simp [tensorObjEx])

private local instance symmetricEx : SymmetricCategory CEx where
  braiding a b := eqToIso (by
    cases a; cases b
    change FiberPoset.mk _ _ = FiberPoset.mk _ _
    simp [Nat.add_comm])

private def WEx : MorphismProperty CEx :=
  fun X Y _ => X.y = 0 ∧ Y.y = 0

/-- Target poset `Fin 2` used to detect that `(0, 1) ⟶ (1, 1)` is not inverted by `WEx.Q`. -/
private def FEx : CEx ⥤ Fin 2 where
  obj a := if a.y = 0 then 0 else if a.x = 0 then 0 else 1
  map {a b} f := homOfLE (by
    have hle1 : a.x ≤ b.x := (leOfHom f).1
    have hle2 : a.y = b.y := (leOfHom f).2
    change (if a.y = 0 then (0 : Fin 2) else if a.x = 0 then 0 else 1) ≤
      (if b.y = 0 then 0 else if b.x = 0 then 0 else 1)
    rw [← hle2]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; omega
    · exact le_rfl)

private lemma FEx_inverts_WEx : WEx.IsInvertedBy FEx := by
  intro X Y f hf
  have hFX : FEx.obj X = 0 := by simp [FEx, hf.1]
  have hFY : FEx.obj Y = 0 := by simp [FEx, hf.2]
  refine ⟨homOfLE (by rw [hFX, hFY]), ?_, ?_⟩ <;> exact Subsingleton.elim _ _

private lemma part2 :
    ∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z)) := by
  refine ⟨CEx, inferInstance, monoidalEx, symmetricEx, WEx, ?_, ?_⟩
  · intro X₁ X₂ Y₁ Y₂ f g hf hg
    exact ⟨by change X₁.y + Y₁.y = 0; rw [hf.1, hg.1],
           by change X₂.y + Y₂.y = 0; rw [hf.2, hg.2]⟩
  · let A : CEx := ⟨0, 0⟩
    let B : CEx := ⟨1, 0⟩
    let Z : CEx := ⟨0, 1⟩
    let f : A ⟶ B := homOfLE ⟨Nat.zero_le 1, rfl⟩
    refine ⟨A, B, Z, f, ⟨rfl, rfl⟩, ?_⟩
    intro hiso
    let G : WEx.Localization ⥤ Fin 2 := Localization.lift FEx FEx_inverts_WEx WEx.Q
    have hfac : WEx.Q ⋙ G ≅ FEx := Localization.fac FEx FEx_inverts_WEx WEx.Q
    have hisoG : IsIso (G.map (WEx.Q.map (f ▷ Z))) := inferInstance
    have hisoF : IsIso (FEx.map (f ▷ Z)) :=
      (NatIso.isIso_map_iff hfac (f ▷ Z)).mp hisoG
    have hinv : FEx.obj (B ⊗ Z) ≤ FEx.obj (A ⊗ Z) := leOfHom (inv (FEx.map (f ▷ Z)))
    have hBZ : FEx.obj (B ⊗ Z) = 1 := rfl
    have hAZ : FEx.obj (A ⊗ Z) = 0 := rfl
    rw [hBZ, hAZ] at hinv
    exact absurd hinv (by decide)

end

end Mo255996Proof

theorem OMA.solution : type_of% @OMA.S_mo_255996.main :=
  ⟨Mo255996Proof.part1, Mo255996Proof.part2⟩
