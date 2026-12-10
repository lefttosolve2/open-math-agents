import OMAStatements.S_mo_229859

namespace OMA.P_mo_229859

open OMA.S_mo_229859

private def extractDiag {C : SmallCat} {f g : Arrow C}
    (X : SolFiber (repPrederivator C) f g) : C.Hom f.cod g.dom :=
  match X with
  | ⟨⟨_, _, d⟩, ⟨hl, hr⟩⟩ =>
    hl ▸ hr ▸ d

private theorem extractDiag_uStar {C : SmallCat} {f g : Arrow C}
    (X : SolFiber (repPrederivator C) f g)
    (a : C.Hom f.dom g.dom) (b : C.Hom f.cod g.cod)
    (hab : C.comp f.mor b = C.comp a g.mor)
    (heq : uStarFiber (repPrederivator C) f g X = ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩) :
    C.comp f.mor (extractDiag X) = a ∧ C.comp (extractDiag X) g.mor = b := by
  rcases X with ⟨⟨l, r, d⟩, ⟨hl, hr⟩⟩
  dsimp only [repPrederivator] at hl hr
  subst hl
  subst hr
  dsimp only [extractDiag, uStarFiber, repPrederivator] at heq ⊢
  have hsq : LiftingSquare.mk l r (C.comp l.mor d) (C.comp d r.mor)
      (C.comp_assoc l.mor d r.mor).symm = LiftingSquare.mk l r a b hab :=
    congrArg Subtype.val heq
  cases hsq
  exact ⟨rfl, rfl⟩

private def mkSolFromProb {C : SmallCat} {f g : Arrow C}
    (lift : (a : C.Hom f.dom g.dom) → (b : C.Hom f.cod g.cod) →
      C.comp f.mor b = C.comp a g.mor → C.Hom f.cod g.dom) :
    ProbFiber (repPrederivator C) f g → SolFiber (repPrederivator C) f g
  | ⟨⟨l, r, a, b, hab⟩, ⟨hl, hr⟩⟩ => by
    dsimp only [repPrederivator] at hl hr
    subst hl
    subst hr
    exact ⟨⟨l, r, lift a b hab⟩, ⟨rfl, rfl⟩⟩

private theorem mkSolFromProb_eq {C : SmallCat} {f g : Arrow C}
    (lift : (a : C.Hom f.dom g.dom) → (b : C.Hom f.cod g.cod) →
      C.comp f.mor b = C.comp a g.mor → C.Hom f.cod g.dom)
    (a : C.Hom f.dom g.dom) (b : C.Hom f.cod g.cod)
    (hab : C.comp f.mor b = C.comp a g.mor)
    (hp : (repPrederivator C).pL ⟨f, g, a, b, hab⟩ = f ∧
          (repPrederivator C).pR ⟨f, g, a, b, hab⟩ = g) :
    mkSolFromProb lift ⟨⟨f, g, a, b, hab⟩, hp⟩ = ⟨⟨f, g, lift a b hab⟩, ⟨rfl, rfl⟩⟩ := by
  rcases hp with ⟨hl, hr⟩
  rfl

private theorem part1 (C : SmallCat) (f g : Arrow C) :
    DerivOrth (repPrederivator C) f g ↔ ClassicalOrth C f g := by
  constructor
  · rintro ⟨inv, hleft, hright⟩
    let lift : (a : C.Hom f.dom g.dom) → (b : C.Hom f.cod g.cod) →
        C.comp f.mor b = C.comp a g.mor → C.Hom f.cod g.dom :=
      fun a b hab => extractDiag (inv ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩)
    refine ⟨lift, ?_, ?_⟩
    · intro a b hab
      exact extractDiag_uStar (inv ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩) a b hab
        (hright ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩)
    · intro a b hab h htop hbot
      let X : SolFiber (repPrederivator C) f g := ⟨⟨f, g, h⟩, ⟨rfl, rfl⟩⟩
      have hu : uStarFiber (repPrederivator C) f g X = ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩ := by
        apply Subtype.ext
        dsimp only [uStarFiber, repPrederivator, X]
        congr 1
      have hX : X = inv ⟨⟨f, g, a, b, hab⟩, ⟨rfl, rfl⟩⟩ := by
        rw [← hu]
        exact (hleft X).symm
      exact congrArg extractDiag hX
  · rintro ⟨lift, hspec, huniq⟩
    refine ⟨mkSolFromProb lift, ?_, ?_⟩
    · intro X
      rcases X with ⟨⟨l, r, d⟩, ⟨hl, hr⟩⟩
      dsimp only [repPrederivator] at hl hr
      subst hl
      subst hr
      have hmk := mkSolFromProb_eq lift (C.comp l.mor d) (C.comp d r.mor)
        (C.comp_assoc l.mor d r.mor).symm ⟨rfl, rfl⟩
      exact hmk.trans (Subtype.ext (congrArg (LiftingSolution.mk l r)
        (huniq (C.comp l.mor d) (C.comp d r.mor) (C.comp_assoc l.mor d r.mor).symm
          d rfl rfl).symm))
    · intro Y
      rcases Y with ⟨⟨l, r, a, b, hab⟩, ⟨hl, hr⟩⟩
      dsimp only [repPrederivator] at hl hr
      subst hl
      subst hr
      have hmk := mkSolFromProb_eq lift a b hab ⟨rfl, rfl⟩
      change uStarFiber (repPrederivator C) l r (mkSolFromProb lift ⟨⟨l, r, a, b, hab⟩, ⟨rfl, rfl⟩⟩) = _
      rw [hmk]
      apply Subtype.ext
      have hs := hspec a b hab
      change LiftingSquare.mk l r (C.comp l.mor (lift a b hab)) (C.comp (lift a b hab) r.mor) _ =
        LiftingSquare.mk l r a b hab
      congr 1
      · exact hs.1
      · exact hs.2

private theorem part2 (C : SmallCat) (A : C.Obj) (f g : Arrow C) :
    ClassicalOrth C (idArrow C A) g ∧ ClassicalOrth C f (idArrow C A) := by
  dsimp only [ClassicalOrth, idArrow]
  refine ⟨?_, ?_⟩
  · refine ⟨fun a _ _ => a, ?_, ?_⟩
    · intro a b hab
      rw [C.id_comp] at hab ⊢
      exact ⟨rfl, hab.symm⟩
    · intro a _ _ h htop _
      rw [C.id_comp] at htop
      exact htop
  · refine ⟨fun _ b _ => b, ?_, ?_⟩
    · intro a b hab
      rw [C.comp_id] at hab ⊢
      exact ⟨hab, rfl⟩
    · intro _ b _ h _ hbot
      rw [C.comp_id] at hbot
      exact hbot

private theorem part3 (C : SmallCat) {A B D : C.Obj}
    (f₁ : C.Hom A B) (f₂ : C.Hom B D) (g : Arrow C)
    (h₁ : ClassicalOrth C ⟨A, B, f₁⟩ g) (h₂ : ClassicalOrth C ⟨B, D, f₂⟩ g) :
    ClassicalOrth C (compArrow C f₁ f₂) g := by
  dsimp only [ClassicalOrth, compArrow] at h₁ h₂ ⊢
  rcases h₁ with ⟨lift₁, spec₁, uniq₁⟩
  rcases h₂ with ⟨lift₂, spec₂, uniq₂⟩
  let mid : (a : C.Hom A g.dom) → (b : C.Hom D g.cod) →
      C.comp (C.comp f₁ f₂) b = C.comp a g.mor → C.Hom B g.dom :=
    fun a b hab => lift₁ a (C.comp f₂ b) (by rw [← C.comp_assoc]; exact hab)
  let lift : (a : C.Hom A g.dom) → (b : C.Hom D g.cod) →
      C.comp (C.comp f₁ f₂) b = C.comp a g.mor → C.Hom D g.dom :=
    fun a b hab => lift₂ (mid a b hab) b
      ((spec₁ a (C.comp f₂ b) (by rw [← C.comp_assoc]; exact hab)).2.symm)
  refine ⟨lift, ?_, ?_⟩
  · intro a b hab
    have hs₁ := spec₁ a (C.comp f₂ b) (by rw [← C.comp_assoc]; exact hab)
    have hs₂ := spec₂ (mid a b hab) b hs₁.2.symm
    refine ⟨?_, hs₂.2⟩
    dsimp only [lift]
    rw [C.comp_assoc, hs₂.1, hs₁.1]
  · intro a b hab h htop hbot
    have hs₁ := spec₁ a (C.comp f₂ b) (by rw [← C.comp_assoc]; exact hab)
    have hmid : C.comp f₂ h = mid a b hab := by
      apply uniq₁ a (C.comp f₂ b) (by rw [← C.comp_assoc]; exact hab) (C.comp f₂ h)
      · rw [← C.comp_assoc]; exact htop
      · rw [C.comp_assoc, hbot]
    exact uniq₂ (mid a b hab) b hs₁.2.symm h hmid hbot

private theorem part4 (C : SmallCat) {A B D : C.Obj}
    (f : Arrow C) (g₁ : C.Hom A B) (g₂ : C.Hom B D)
    (h₁ : ClassicalOrth C f ⟨A, B, g₁⟩) (h₂ : ClassicalOrth C f ⟨B, D, g₂⟩) :
    ClassicalOrth C f (compArrow C g₁ g₂) := by
  dsimp only [ClassicalOrth, compArrow] at h₁ h₂ ⊢
  rcases h₁ with ⟨lift₁, spec₁, uniq₁⟩
  rcases h₂ with ⟨lift₂, spec₂, uniq₂⟩
  let mid : (a : C.Hom f.dom A) → (b : C.Hom f.cod D) →
      C.comp f.mor b = C.comp a (C.comp g₁ g₂) → C.Hom f.cod B :=
    fun a b hab => lift₂ (C.comp a g₁) b (by rw [C.comp_assoc]; exact hab)
  let lift : (a : C.Hom f.dom A) → (b : C.Hom f.cod D) →
      C.comp f.mor b = C.comp a (C.comp g₁ g₂) → C.Hom f.cod A :=
    fun a b hab => lift₁ a (mid a b hab)
      ((spec₂ (C.comp a g₁) b (by rw [C.comp_assoc]; exact hab)).1)
  refine ⟨lift, ?_, ?_⟩
  · intro a b hab
    have hs₂ := spec₂ (C.comp a g₁) b (by rw [C.comp_assoc]; exact hab)
    have hs₁ := spec₁ a (mid a b hab) hs₂.1
    refine ⟨hs₁.1, ?_⟩
    dsimp only [lift]
    rw [← C.comp_assoc, hs₁.2, hs₂.2]
  · intro a b hab h htop hbot
    have hs₂ := spec₂ (C.comp a g₁) b (by rw [C.comp_assoc]; exact hab)
    have hmid : C.comp h g₁ = mid a b hab := by
      apply uniq₂ (C.comp a g₁) b (by rw [C.comp_assoc]; exact hab) (C.comp h g₁)
      · rw [← C.comp_assoc, htop]
      · rw [C.comp_assoc]; exact hbot
    exact uniq₁ a (mid a b hab) hs₂.1 h htop hmid

private theorem part5 (C : SmallCat) (f : Arrow C) (hf : ClassicalOrth C f f) :
    IsIso C f := by
  rcases hf with ⟨lift, hspec, _⟩
  have hcomm : C.comp f.mor (C.id f.cod) = C.comp (C.id f.dom) f.mor := by
    rw [C.comp_id, C.id_comp]
  exact ⟨lift (C.id f.dom) (C.id f.cod) hcomm, hspec (C.id f.dom) (C.id f.cod) hcomm⟩

private theorem part6_pos : DerivOrth (repPrederivator FinTypeCat) epiArr monoArr := by
  rw [part1]
  refine ⟨fun _ _ _ _ => (), ?_, ?_⟩
  · intro a b hab
    refine ⟨?_, ?_⟩
    · funext x
      cases a x
      rfl
    · funext u
      cases u
      have hfalse := congrFun hab false
      exact hfalse.symm
  · intro _ _ _ h _ _
    funext u
    cases h u
    rfl

private theorem part6_not_iso_epi : ¬ IsIso FinTypeCat epiArr := by
  rintro ⟨inv, h1, _⟩
  have hf := congrFun h1 false
  have ht := congrFun h1 true
  dsimp only [FinTypeCat, epiArr] at hf ht
  have heq : false = true := hf.symm.trans ht
  cases heq

private theorem part6_not_iso_mono : ¬ IsIso FinTypeCat monoArr := by
  rintro ⟨inv, _, h2⟩
  have ht := congrFun h2 true
  dsimp only [FinTypeCat, monoArr] at ht
  cases ht

private theorem part6_neg : ¬ DerivOrth (repPrederivator FinTypeCat) monoArr epiArr := by
  intro h
  rw [part1] at h
  rcases h with ⟨lift, _, huniq⟩
  let a : FinTypeCat.Hom monoArr.dom epiArr.dom := fun _ => false
  let b : FinTypeCat.Hom monoArr.cod epiArr.cod := fun _ => ()
  have hab : FinTypeCat.comp monoArr.mor b = FinTypeCat.comp a epiArr.mor := rfl
  let h₁ : FinTypeCat.Hom monoArr.cod epiArr.dom := fun _ => false
  let h₂ : FinTypeCat.Hom monoArr.cod epiArr.dom := fun x => x
  have e₁ : h₁ = lift a b hab := huniq a b hab h₁ rfl rfl
  have e₂ : h₂ = lift a b hab := huniq a b hab h₂ rfl rfl
  have heq := congrFun (e₁.trans e₂.symm) true
  cases heq

end OMA.P_mo_229859

theorem OMA.solution : type_of% @OMA.S_mo_229859.main :=
  ⟨OMA.P_mo_229859.part1,
   OMA.P_mo_229859.part2,
   OMA.P_mo_229859.part3,
   OMA.P_mo_229859.part4,
   OMA.P_mo_229859.part5,
   ⟨OMA.P_mo_229859.part6_pos,
    OMA.P_mo_229859.part6_not_iso_epi,
    OMA.P_mo_229859.part6_not_iso_mono,
    OMA.P_mo_229859.part6_neg⟩⟩
