import OMAStatements.S_mo_429722

open CategoryTheory

/-!
# Equivalence between additive derivations and sections of the dual-number projection (MO 429722)

Proves `OMA.S_mo_429722.main` in a preadditive category `C`:
- Associativity and left/right units of `dualComp` follow directly from `Category.assoc`,
  `Preadditive.add_comp`, and `Preadditive.comp_add`.
- An additive Leibniz derivation `d` determines a section `f ↦ (f, d f)`, with `d (𝟙 X) = 0`
  forced by `d (𝟙 X ≫ 𝟙 X) = d (𝟙 X) ≫ 𝟙 X + 𝟙 X ≫ d (𝟙 X)`.
- Conversely, every section `s` determines a unique derivation `d f := (s f).2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429722.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W X Y Z f g h
    apply Prod.ext
    · simp [OMA.S_mo_429722.dualComp, Category.assoc]
    · simp [OMA.S_mo_429722.dualComp, Category.assoc, Preadditive.add_comp,
        Preadditive.comp_add, add_assoc]
  · intro X Y f
    exact ⟨Prod.ext (by simp [OMA.S_mo_429722.dualComp]) (by simp [OMA.S_mo_429722.dualComp]),
      Prod.ext (by simp [OMA.S_mo_429722.dualComp]) (by simp [OMA.S_mo_429722.dualComp])⟩
  · intro d
    constructor
    · rintro ⟨hadd, hzero, hcomp⟩
      refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro X Y f g
        exact Prod.ext rfl (hadd f g)
      · intro X Y
        exact Prod.ext rfl (hzero X Y)
      · intro X
        refine Prod.ext rfl ?_
        have hid : d (𝟙 X) = d (𝟙 X) + d (𝟙 X) := by
          simpa using hcomp (𝟙 X) (𝟙 X)
        have hcancel : d (𝟙 X) + 0 = d (𝟙 X) + d (𝟙 X) := by
          simpa using hid
        exact (add_left_cancel hcancel).symm
      · intro X Y Z f g
        exact Prod.ext rfl (hcomp f g)
    · rintro ⟨_, hadd, hzero, _, hcomp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro X Y f g
        exact congrArg Prod.snd (hadd f g)
      · intro X Y
        exact congrArg Prod.snd (hzero X Y)
      · intro X Y Z f g
        exact congrArg Prod.snd (hcomp f g)
  · intro s hs
    let d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) := fun f => (s f).2
    have hsec : ∀ {X Y : C} (f : X ⟶ Y), s f = (f, d f) := fun f => Prod.ext (hs.1 f) rfl
    have hder : OMA.S_mo_429722.IsDerivation d := by
      refine ⟨?_, ?_, ?_⟩
      · intro X Y f g
        exact congrArg Prod.snd (hs.2.1 f g)
      · intro X Y
        exact congrArg Prod.snd (hs.2.2.1 X Y)
      · intro X Y Z f g
        have hsg := congrArg Prod.snd (hs.2.2.2.2 f g)
        simpa [OMA.S_mo_429722.dualComp, d, hs.1 f, hs.1 g] using hsg
    refine ⟨d, ⟨hder, hsec⟩, ?_⟩
    rintro d' ⟨_, hd'⟩
    funext X Y f
    exact (congrArg Prod.snd (hd' f)).symm
