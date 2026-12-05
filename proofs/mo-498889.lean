import OMAStatements.S_mo_498889
open OMA.S_mo_498889
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace OMAAux_S_mo_498889
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
theorem main_aux :     (∀ (E B : Type*) [Category E] [Category B] (p : E ⥤ B)
      (a b c : E) (f : a ⟶ b) (g : b ⟶ c),
      IsStronglyCartesian p (p.map g) g →
      (IsStronglyCartesian p (p.map f) f ↔
       IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g))) ∧
    (∀ (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b),
      IsStronglyCartesian Arrow.rightFunc f.right f ↔
        IsPullback f.left a.hom b.hom f.right)  := by
  constructor
  · intro E B _ _ p a b c f g hg
    constructor
    · intro hf
      rw [p.map_comp]
      infer_instance
    · intro h
      rw [p.map_comp] at h
      exact IsStronglyCartesian.of_comp p (g := p.map g) (ψ := g) (f := p.map f) (φ := f)
  · intro C _ a b f
    have hlift : IsHomLift Arrow.rightFunc f.right f := IsHomLift.map Arrow.rightFunc f
    constructor
    · intro h
      have w : f.left ≫ b.hom = a.hom ≫ f.right := Arrow.w f
      refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
      all_goals
        have key : ∀ (s : PullbackCone b.hom f.right), ∃! χ : Arrow.mk s.snd ⟶ a,
            IsHomLift Arrow.rightFunc (𝟙 a.right) χ ∧
            χ ≫ f = (Arrow.homMk s.fst f.right s.condition : Arrow.mk s.snd ⟶ b) := by
          intro s
          let φ' : Arrow.mk s.snd ⟶ b := Arrow.homMk s.fst f.right s.condition
          let g : Arrow.rightFunc.obj (Arrow.mk s.snd) ⟶ a.right := 𝟙 a.right
          have : IsHomLift Arrow.rightFunc (g ≫ f.right) φ' := by
            have e : g ≫ f.right = Arrow.rightFunc.map φ' := Category.id_comp (Arrow.Hom.right f)
            rw [e]
            exact IsHomLift.map Arrow.rightFunc φ'
          exact IsStronglyCartesian.universal_property' (p := Arrow.rightFunc) (f := f.right)
            (φ := f) (a' := Arrow.mk s.snd) g φ'
        have hr : ∀ (s : PullbackCone b.hom f.right) (χ : Arrow.mk s.snd ⟶ a),
            IsHomLift Arrow.rightFunc (𝟙 a.right) χ → χ.right = 𝟙 a.right := by
          intro s χ hχ
          have := IsHomLift.fac' Arrow.rightFunc (𝟙 a.right) χ
          simp only [Category.comp_id, Category.id_comp, eqToHom_trans] at this
          exact this
      · exact fun s => (key s).choose.left
      · intro s
        exact congrArg (fun t => t.left) (key s).choose_spec.1.2
      · intro s
        have h1 := Arrow.w (key s).choose
        rw [hr s _ (key s).choose_spec.1.1] at h1
        exact h1.trans (Category.comp_id _)
      · intro s m hm1 hm2
        let χ : Arrow.mk s.snd ⟶ a := Arrow.homMk m (𝟙 a.right)
          (hm2.trans (Category.comp_id _).symm)
        have hχ : IsHomLift Arrow.rightFunc (𝟙 a.right) χ := IsHomLift.map Arrow.rightFunc χ
        have e : χ ≫ f = (Arrow.homMk s.fst f.right s.condition : Arrow.mk s.snd ⟶ b) := by
          apply Arrow.hom_ext
          · exact hm1
          · exact Category.id_comp (Arrow.Hom.right f)
        exact congrArg (fun t => t.left) ((key s).choose_spec.2 χ ⟨hχ, e⟩)
    · intro hpb
      refine { toIsHomLift := hlift, universal_property' := ?_ }
      intro a' g φ' hφ'
      have e : g ≫ f.right = φ'.right := by
        have := @IsHomLift.fac' _ _ _ _ Arrow.rightFunc _ _ _ _ (g ≫ f.right) φ' hφ'
        simp only [Category.comp_id, Category.id_comp, eqToHom_trans, eqToHom_refl] at this
        exact (Category.comp_id (g ≫ Arrow.Hom.right f)).symm.trans this.symm
      have c : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right :=
        (Arrow.w φ').trans ((congrArg (fun t => a'.hom ≫ t) e.symm).trans (Category.assoc _ _ _).symm)
      let χ : a' ⟶ a := Arrow.homMk (hpb.lift φ'.left (a'.hom ≫ g) c) g (hpb.lift_snd _ _ _)
      refine ⟨χ, ⟨IsHomLift.map Arrow.rightFunc χ, ?_⟩, ?_⟩
      · apply Arrow.hom_ext
        · exact hpb.lift_fst _ _ _
        · exact e
      · rintro ψ ⟨hψ, hψf⟩
        have er : g = ψ.right := by
          have := @IsHomLift.fac' _ _ _ _ Arrow.rightFunc _ _ _ _ g ψ hψ
          simp only [Category.comp_id, Category.id_comp, eqToHom_trans, eqToHom_refl] at this
          exact (Category.comp_id g).symm.trans this.symm
        apply Arrow.hom_ext
        · apply hpb.hom_ext
          · exact (congrArg (fun t => t.left) hψf).trans (hpb.lift_fst _ _ _).symm
          · refine Eq.trans ?_ (hpb.lift_snd _ _ _).symm
            exact (Arrow.w ψ).trans (congrArg (fun t => a'.hom ≫ t) er.symm)
        · exact er.symm
end OMAAux_S_mo_498889

theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by exact @OMAAux_S_mo_498889.main_aux
