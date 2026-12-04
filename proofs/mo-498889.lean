import OMAStatements.S_mo_498889

namespace OMA.P_mo_498889

open OMA.S_mo_498889 CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

theorem solution : type_of% @OMA.S_mo_498889.main := by
  constructor
  · intro E B _ _ p a b c f g hg
    let _ : IsStronglyCartesian p (p.map g) g := hg
    constructor
    · intro hf
      let _ : IsStronglyCartesian p (p.map f) f := hf
      have hcomp : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) :=
        IsStronglyCartesian.comp p
      rwa [← p.map_comp] at hcomp
    · intro hfg
      let _ : IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g) := hfg
      refine ⟨fun {d} u φ_d hφ_lift => ?_⟩
      -- Compose with g: φ_d ≫ g lifts u ≫ p.map f ≫ p.map g = u ≫ p.map (f ≫ g)!
      have hcomp_lift : IsHomLift p (u ≫ p.map (f ≫ g)) (φ_d ≫ g) := by
        rw [p.map_comp, ← Category.assoc]
        exact IsHomLift.comp p (u ≫ p.map f) (p.map g) φ_d g
      have hfac : u ≫ p.map (f ≫ g) = u ≫ p.map (f ≫ g) := rfl
      let ψ : d ⟶ a := IsStronglyCartesian.map p (p.map (f ≫ g)) (f ≫ g) hfac (φ_d ≫ g)
      have hψ_lift : IsHomLift p u ψ := IsStronglyCartesian.map_isHomLift p _ _ hfac _
      have hψ_fg : ψ ≫ f ≫ g = φ_d ≫ g := IsStronglyCartesian.fac p _ _ hfac _
      -- Cancel g using IsStronglyCartesian of g!
      have hψ_f : ψ ≫ f = φ_d := by
        have h1 : IsHomLift p (u ≫ p.map f) (ψ ≫ f) := IsHomLift.comp p u (p.map f) ψ f
        have h2 : (ψ ≫ f) ≫ g = φ_d ≫ g := by simpa only [Category.assoc] using hψ_fg
        have hfac_g : (u ≫ p.map f) ≫ p.map g = (u ≫ p.map f) ≫ p.map g := rfl
        have huniq1 := IsStronglyCartesian.map_uniq p (p.map g) g hfac_g (φ_d ≫ g) (ψ ≫ f) h2
        have huniq2 := IsStronglyCartesian.map_uniq p (p.map g) g hfac_g (φ_d ≫ g) φ_d rfl
        exact huniq1.trans huniq2.symm
      refine ⟨ψ, ⟨hψ_lift, hψ_f⟩, ?_⟩
      rintro ψ' ⟨hψ'_lift, hψ'_f⟩
      have hψ'_fg : ψ' ≫ (f ≫ g) = φ_d ≫ g := by rw [← Category.assoc, hψ'_f]
      exact IsStronglyCartesian.map_uniq p (p.map (f ≫ g)) (f ≫ g) hfac (φ_d ≫ g) ψ' hψ'_fg
  · intro C _ a b f
    constructor
    · intro hcart
      let _ : IsStronglyCartesian Arrow.rightFunc f.right f := hcart
      refine ⟨CommSq.mk f.w, ⟨PullbackCone.IsLimit.mk f.w ?_ ?_ ?_ ?_⟩⟩
      · intro s
        let c : Arrow C := Arrow.mk s.snd
        let φ : c ⟶ b := Arrow.homMk s.fst f.right s.condition
        have hφ_lift : IsHomLift Arrow.rightFunc (𝟙 a.right ≫ f.right) φ := by
          rw [Category.id_comp]
          exact .map φ
        let ψ : c ⟶ a := IsStronglyCartesian.map Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ
        exact ψ.left
      · intro s
        let c : Arrow C := Arrow.mk s.snd
        let φ : c ⟶ b := Arrow.homMk s.fst f.right s.condition
        have hφ_lift : IsHomLift Arrow.rightFunc (𝟙 a.right ≫ f.right) φ := by
          rw [Category.id_comp]
          exact .map φ
        have hfac := IsStronglyCartesian.fac Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ
        exact congrArg CommaMorphism.left hfac
      · intro s
        let c : Arrow C := Arrow.mk s.snd
        let φ : c ⟶ b := Arrow.homMk s.fst f.right s.condition
        have hφ_lift : IsHomLift Arrow.rightFunc (𝟙 a.right ≫ f.right) φ := by
          rw [Category.id_comp]
          exact .map φ
        let ψ : c ⟶ a := IsStronglyCartesian.map Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ
        have hψ_lift : IsHomLift Arrow.rightFunc (𝟙 a.right) ψ :=
          IsStronglyCartesian.map_isHomLift Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ
        have hright : ψ.right = 𝟙 a.right :=
          (@IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc c a (𝟙 a.right) ψ hψ_lift).symm
        change ψ.left ≫ a.hom = s.snd
        rw [ψ.w, hright]
        exact Category.comp_id s.snd
      · intro s m hm1 hm2
        let c : Arrow C := Arrow.mk s.snd
        let φ : c ⟶ b := Arrow.homMk s.fst f.right s.condition
        have hφ_lift : IsHomLift Arrow.rightFunc (𝟙 a.right ≫ f.right) φ := by
          rw [Category.id_comp]
          exact .map φ
        let mArrow : c ⟶ a := Arrow.homMk m (𝟙 a.right) (by simpa [c] using hm2)
        have hm_lift : IsHomLift Arrow.rightFunc (𝟙 a.right) mArrow := .map mArrow
        have hm_fac : mArrow ≫ f = φ := by
          ext
          · exact hm1
          · exact Category.id_comp f.right
        have huniq := IsStronglyCartesian.map_uniq Arrow.rightFunc f.right f (g := 𝟙 a.right) rfl φ mArrow hm_fac
        exact congrArg CommaMorphism.left huniq
    · intro hpb
      let _ : IsHomLift Arrow.rightFunc f.right f := .map f
      refine ⟨fun {c} u φ hφ_lift => ?_⟩
      have hφ_right : φ.right = u ≫ f.right :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc c b (u ≫ f.right) φ hφ_lift).symm
      have hcomm : φ.left ≫ b.hom = (c.hom ≫ u) ≫ f.right := by
        rw [φ.w, hφ_right]
        exact (Category.assoc _ _ _).symm
      let liftLeft : c.left ⟶ a.left := hpb.lift φ.left (c.hom ≫ u) hcomm
      have hleft_f : liftLeft ≫ f.left = φ.left := hpb.lift_fst φ.left (c.hom ≫ u) hcomm
      have hleft_a : liftLeft ≫ a.hom = c.hom ≫ u := hpb.lift_snd φ.left (c.hom ≫ u) hcomm
      let ψ : c ⟶ a := Arrow.homMk liftLeft u hleft_a
      have hψ_lift : IsHomLift Arrow.rightFunc u ψ := .map ψ
      have hψ_fac : ψ ≫ f = φ := by
        ext
        · exact hleft_f
        · exact hφ_right.symm
      refine ⟨ψ, ⟨hψ_lift, hψ_fac⟩, ?_⟩
      rintro ψ' ⟨hψ'_lift, hψ'_fac⟩
      have hψ'_right : ψ'.right = u :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc c a u ψ' hψ'_lift).symm
      ext
      · apply hpb.hom_ext
        · exact congrArg CommaMorphism.left hψ'_fac |>.trans hleft_f.symm
        · rw [ψ'.w, hψ'_right]
          exact hleft_a.symm
      · exact hψ'_right

end OMA.P_mo_498889

theorem OMA.solution : type_of% @OMA.S_mo_498889.main :=
  OMA.P_mo_498889.solution
