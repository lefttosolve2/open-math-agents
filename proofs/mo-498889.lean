import OMAStatements.S_mo_498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace OMA.X_mo_498889

theorem homLift_right {C : Type*} [Category C] {a b : Arrow C} (g : a.right ⟶ b.right)
    (χ : a ⟶ b) (h : Functor.IsHomLift Arrow.rightFunc g χ) : χ.right = g := by
  have := @IsHomLift.fac' _ _ _ _ Arrow.rightFunc _ _ _ _ g χ h
  change Arrow.Hom.right χ = eqToHom rfl ≫ g ≫ eqToHom rfl at this
  simpa using this

theorem homLift_of_right {C : Type*} [Category C] {a b : Arrow C} (g : a.right ⟶ b.right)
    (χ : a ⟶ b) (h : χ.right = g) : Functor.IsHomLift Arrow.rightFunc g χ := by
  subst h; exact Functor.IsHomLift.map χ

theorem part1 (E B : Type*) [Category E] [Category B] (p : E ⥤ B)
    (a b c : E) (f : a ⟶ b) (g : b ⟶ c)
    (hg : IsStronglyCartesian p (p.map g) g) :
    (IsStronglyCartesian p (p.map f) f ↔
       IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g)) := by
  rw [p.map_comp]
  constructor
  · intro hf; exact IsStronglyCartesian.comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)
  · intro hfg; exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)

theorem part2 (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b) :
    IsStronglyCartesian Arrow.rightFunc f.right f ↔
        IsPullback f.left a.hom b.hom f.right := by
  constructor
  · intro hf
    refine IsPullback.of_isLimit' ⟨Arrow.w f⟩ ?_
    have key : ∀ s : PullbackCone b.hom f.right, ∃ χ : Arrow.mk s.snd ⟶ a,
        χ.right = 𝟙 a.right ∧ χ.left ≫ f.left = s.fst ∧
        ∀ ψ : Arrow.mk s.snd ⟶ a, ψ.right = 𝟙 a.right → ψ.left ≫ f.left = s.fst → ψ = χ := by
      intro s
      let φ' : Arrow.mk s.snd ⟶ b := Arrow.homMk (f := Arrow.mk s.snd) (g := b) s.fst f.right
        (by simpa using s.condition)
      have hφ : Functor.IsHomLift Arrow.rightFunc (𝟙 a.right ≫ f.right) φ' :=
        homLift_of_right _ φ' (by simp [φ'])
      refine ⟨IsStronglyCartesian.map Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ', ?_, ?_, ?_⟩
      · exact homLift_right _ _ inferInstance
      · have := congrArg Arrow.Hom.left
          (IsStronglyCartesian.fac Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ')
        exact this
      · intro ψ h1 h2
        have : Functor.IsHomLift Arrow.rightFunc (𝟙 a.right) ψ := homLift_of_right _ ψ h1
        apply IsStronglyCartesian.map_uniq
        apply Arrow.hom_ext
        · exact h2
        · change ψ.right ≫ f.right = f.right
          rw [h1]; simp
    choose χ h1 h2 h3 using key
    refine PullbackCone.IsLimit.mk _ (fun s => (χ s).left) (fun s => h2 s) ?_ ?_
    · intro s
      have := Arrow.w (χ s)
      simpa [h1 s] using this
    · intro s m hm1 hm2
      let ψ : Arrow.mk s.snd ⟶ a := Arrow.homMk (f := Arrow.mk s.snd) (g := a) m (𝟙 a.right)
        (by simpa using hm2)
      have := h3 s ψ rfl hm1
      exact congrArg Arrow.Hom.left this
  · intro hpb
    refine { toIsHomLift := homLift_of_right f.right f rfl, universal_property' := ?_ }
    intro a' g φ' hφ'
    have hr : φ'.right = g ≫ f.right := homLift_right _ _ hφ'
    have hc : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
      rw [Arrow.w φ', hr]; exact (Category.assoc _ _ _).symm
    let χ : a' ⟶ a := Arrow.homMk (f := a') (g := a) (hpb.lift φ'.left (a'.hom ≫ g) hc) g
      (by simp)
    refine ⟨χ, ⟨homLift_of_right _ _ rfl, ?_⟩, ?_⟩
    · apply Arrow.hom_ext
      · exact hpb.lift_fst _ _ _
      · exact hr.symm
    · rintro ψ ⟨hψ1, hψ2⟩
      have hψr : ψ.right = g := homLift_right _ _ hψ1
      apply Arrow.hom_ext
      · apply hpb.hom_ext
        · change ψ.left ≫ f.left = hpb.lift _ _ hc ≫ f.left
          rw [hpb.lift_fst]; exact congrArg Arrow.Hom.left hψ2
        · change ψ.left ≫ a.hom = hpb.lift _ _ hc ≫ a.hom
          rw [hpb.lift_snd, Arrow.w ψ, hψr]
      · exact hψr

end OMA.X_mo_498889

theorem OMA.solution : type_of% @OMA.S_mo_498889.main :=
  ⟨fun E B _ _ p a b c f g hg => OMA.X_mo_498889.part1 E B p a b c f g hg,
    fun C _ a b f => OMA.X_mo_498889.part2 C a b f⟩
