import OMAStatements.S_mo_498889
import Mathlib
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem key_498889 {C : Type*} [Category C] {a b : Arrow C} (f : a ⟶ b)
    (hS : IsStronglyCartesian Arrow.rightFunc f.right f) {W : C} (h1 : W ⟶ b.left)
    (h2 : W ⟶ a.right) (hc : h1 ≫ b.hom = h2 ≫ f.right) :
    ∃! m : W ⟶ a.left, m ≫ f.left = h1 ∧ m ≫ a.hom = h2 := by
  let a' : Arrow C := Arrow.mk h2
  let φ' : a' ⟶ b := Arrow.homMk h1 f.right hc
  have hlift : IsHomLift Arrow.rightFunc f.right φ' := Functor.IsHomLift.map (p := Arrow.rightFunc) φ'
  obtain ⟨χ, ⟨hχ1, hχ2⟩, hχu⟩ :=
    @IsStronglyCartesian.universal_property _ _ _ _ Arrow.rightFunc _ _ _ _ f.right f hS _ a'
      (𝟙 a.right) f.right (by simp) φ' hlift
  have hχr : χ.right = 𝟙 a.right :=
    (@CategoryTheory.IsHomLift.eq_of_isHomLift C (Arrow C) _ _ Arrow.rightFunc a' a
      (𝟙 a.right) χ hχ1).symm
  refine ⟨χ.left, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg (fun k => k.left) hχ2
  · have := χ.w
    change χ.left ≫ a.hom = h2 ≫ χ.right at this
    rw [this, hχr, Category.comp_id]
  · rintro m ⟨hm1, hm2⟩
    let ψ : a' ⟶ a := Arrow.homMk m (𝟙 a.right)
      (by change m ≫ a.hom = h2 ≫ 𝟙 _; rw [hm2, Category.comp_id])
    have hψ : IsHomLift Arrow.rightFunc (𝟙 a.right) ψ :=
      Functor.IsHomLift.map (p := Arrow.rightFunc) ψ
    have hψf : ψ ≫ f = φ' := by
      apply Arrow.hom_ext
      · change m ≫ f.left = h1; exact hm1
      · change 𝟙 a.right ≫ f.right = f.right; exact Category.id_comp _
    have := hχu ψ ⟨hψ, hψf⟩
    exact congrArg (fun k => k.left) this

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem part2_498889 (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b) :
    IsStronglyCartesian Arrow.rightFunc f.right f ↔
      IsPullback f.left a.hom b.hom f.right := by
  have hw : f.left ≫ b.hom = a.hom ≫ f.right := Arrow.w f
  constructor
  · intro hS
    refine IsPullback.of_isLimit' ⟨hw⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun s => (key_498889 f hS s.fst s.snd s.condition).exists.choose)
      (fun s => (key_498889 f hS s.fst s.snd s.condition).exists.choose_spec.1)
      (fun s => (key_498889 f hS s.fst s.snd s.condition).exists.choose_spec.2)
      (fun s m h1 h2 => (key_498889 f hS s.fst s.snd s.condition).unique ⟨h1, h2⟩
        (key_498889 f hS s.fst s.snd s.condition).exists.choose_spec)
  · intro hP
    refine { toIsHomLift := Functor.IsHomLift.map (p := Arrow.rightFunc) f,
             universal_property' := ?_ }
    intro a' g0 φ' hφ'
    have hφr : φ'.right = g0 ≫ f.right :=
      (@CategoryTheory.IsHomLift.eq_of_isHomLift C (Arrow C) _ _ Arrow.rightFunc a' b
        (g0 ≫ f.right) φ' hφ').symm
    have hcond : φ'.left ≫ b.hom = (a'.hom ≫ g0) ≫ f.right := by
      have := φ'.w
      change φ'.left ≫ b.hom = a'.hom ≫ φ'.right at this
      rw [this, hφr]
      exact (Category.assoc _ _ _).symm
    let χ : a' ⟶ a := Arrow.homMk (hP.lift φ'.left (a'.hom ≫ g0) hcond) g0
      (by change hP.lift φ'.left (a'.hom ≫ g0) hcond ≫ a.hom = a'.hom ≫ g0; exact hP.lift_snd _ _ _)
    refine ⟨χ, ⟨Functor.IsHomLift.map (p := Arrow.rightFunc) χ, ?_⟩, ?_⟩
    · apply Arrow.hom_ext
      · change hP.lift φ'.left (a'.hom ≫ g0) hcond ≫ f.left = φ'.left
        exact hP.lift_fst _ _ _
      · change g0 ≫ f.right = φ'.right
        exact hφr.symm
    · rintro ψ ⟨hψ1, hψ2⟩
      have hψr : ψ.right = g0 :=
        (@CategoryTheory.IsHomLift.eq_of_isHomLift C (Arrow C) _ _ Arrow.rightFunc a' a
          g0 ψ hψ1).symm
      apply Arrow.hom_ext
      · apply hP.hom_ext
        · have := congrArg (fun k => k.left) hψ2
          change ψ.left ≫ f.left = φ'.left at this
          rw [this]
          exact (hP.lift_fst _ _ _).symm
        · have := ψ.w
          change ψ.left ≫ a.hom = a'.hom ≫ ψ.right at this
          rw [this, hψr]
          exact (hP.lift_snd _ _ _).symm
      · exact hψr

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  refine ⟨?_, fun C _ a b f => part2_498889 C a b f⟩
  intro E B _ _ p a b c f g hg
  constructor
  · intro hf
    have h : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) := inferInstance
    rwa [← Functor.map_comp] at h
  · intro hfg
    have h : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) := by
      rwa [← Functor.map_comp]
    exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)
