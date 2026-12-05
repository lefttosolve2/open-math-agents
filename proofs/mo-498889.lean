import OMAStatements.S_mo_498889

open OMA.S_mo_498889

namespace OMA.P_mo_498889

open CategoryTheory CategoryTheory.Limits

theorem part1 {E B : Type*} [Category E] [Category B] (p : E ⥤ B)
    (a b c : E) (f : a ⟶ b) (g : b ⟶ c)
    (hg : p.IsStronglyCartesian (p.map g) g) :
    (p.IsStronglyCartesian (p.map f) f ↔
       p.IsStronglyCartesian (p.map (f ≫ g)) (f ≫ g)) := by
  constructor
  · intro hf
    rw [p.map_comp]
    infer_instance
  · intro hfg
    rw [p.map_comp] at hfg
    exact Functor.IsStronglyCartesian.of_comp p (g := p.map g) (ψ := g)

theorem right_eq {C : Type*} [Category C] {x y : Arrow C} (g : x.right ⟶ y.right) (χ : x ⟶ y)
    (h : Arrow.rightFunc.IsHomLift g χ) : χ.right = g :=
  (@CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc x y g χ h).symm

theorem lift_of {C : Type*} [Category C] {x y : Arrow C} (χ : x ⟶ y) :
    Arrow.rightFunc.IsHomLift χ.right χ :=
  Functor.IsHomLift.map χ

theorem lift_of' {C : Type*} [Category C] {x y : Arrow C} (χ : x ⟶ y) (g : x.right ⟶ y.right)
    (h : χ.right = g) : Arrow.rightFunc.IsHomLift g χ := by
  subst h; exact lift_of χ

theorem part2 {C : Type*} [Category C] (a b : Arrow C) (f : a ⟶ b) :
    Arrow.rightFunc.IsStronglyCartesian f.right f ↔
      IsPullback f.left a.hom b.hom f.right := by
  constructor
  · intro h
    have key : ∀ (W : C) (u : W ⟶ b.left) (k : W ⟶ a.right) (w : u ≫ b.hom = k ≫ f.right),
        ∃ l : W ⟶ a.left, (l ≫ f.left = u ∧ l ≫ a.hom = k) ∧
          ∀ l' : W ⟶ a.left, l' ≫ f.left = u → l' ≫ a.hom = k → l' = l := by
      intro W u k w
      obtain ⟨φ', hφ'⟩ : ∃ φ' : Arrow.mk k ⟶ b, φ' = Arrow.homMk (f := Arrow.mk k) u f.right (by simpa using w) :=
        ⟨_, rfl⟩
      have hφ : Arrow.rightFunc.IsHomLift f.right φ' := lift_of' _ _ (by rw [hφ']; rfl)
      obtain ⟨χ, ⟨hχ1, hχ2⟩, hχu⟩ := Functor.IsStronglyCartesian.universal_property
        Arrow.rightFunc f.right f (R' := a.right) (a' := Arrow.mk k) (𝟙 a.right) f.right
        (Category.id_comp _).symm φ'
      rw [hφ'] at hχ2 hχu
      have hr : χ.right = 𝟙 a.right := right_eq (x := Arrow.mk k) (𝟙 a.right) χ hχ1
      refine ⟨χ.left, ⟨?_, ?_⟩, ?_⟩
      · have e := congrArg Arrow.Hom.left hχ2
        simpa using e
      · have e := Arrow.w χ
        rw [hr] at e
        simpa using e
      · intro l' h1 h2
        have e : (Arrow.homMk l' (𝟙 a.right) (by simpa using h2) : Arrow.mk k ⟶ a) = χ := by
          apply hχu
          refine ⟨lift_of' (x := Arrow.mk k) _ _ rfl, ?_⟩
          ext
          · simpa using h1
          · exact Category.id_comp _
        rw [← e]
        simp
    exact ⟨⟨f.w⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => (key s.pt s.fst s.snd s.condition).choose)
      (fun s => (key s.pt s.fst s.snd s.condition).choose_spec.1.1)
      (fun s => (key s.pt s.fst s.snd s.condition).choose_spec.1.2)
      (fun s m h1 h2 => (key s.pt s.fst s.snd s.condition).choose_spec.2 m h1 h2)⟩⟩
  · intro h
    refine { toIsHomLift := lift_of f, universal_property' := ?_ }
    intro a' g φ' hφ'
    change a'.right ⟶ a.right at g
    have hr : φ'.right = g ≫ f.right := right_eq (g ≫ f.right) φ' hφ'
    have hw : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
      rw [Category.assoc, ← hr]; exact Arrow.w φ'
    refine ⟨Arrow.homMk (h.lift φ'.left (a'.hom ≫ g) hw) g (by simp),
      ⟨lift_of' _ _ rfl, ?_⟩, ?_⟩
    · ext
      · simp
      · simpa using hr.symm
    · rintro χ' ⟨h1, h2⟩
      have hr' : χ'.right = g := right_eq g χ' h1
      ext
      · apply h.hom_ext
        · have e := congrArg Arrow.Hom.left h2
          simpa using e
        · have e := Arrow.w χ'
          simpa [hr'] using e
      · simp [hr']

end OMA.P_mo_498889

theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  refine ⟨?_, ?_⟩
  · intro E B _ _ p a b c f g hg
    exact OMA.P_mo_498889.part1 p a b c f g hg
  · intro C _ a b f
    exact OMA.P_mo_498889.part2 a b f
