import OMAStatements.S_mo_384852

open CategoryTheory OMA.S_mo_384852

universe w u v

namespace Mo384852

variable {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
  (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) (x : C) (φ : ∀ σ : Γ, (act σ).obj x ⟶ x)

/-- The cocycle attached to a descent datum `(y, ψ)` and a morphism `f : y ⟶ x`. -/
noncomputable def coc (y : C) (ψ : ∀ σ : Γ, (act σ).obj y ⟶ y) (f : y ⟶ x) (σ : Γ) : x ⟶ x :=
  inv (φ σ) ≫ (act σ).map (inv f) ≫ ψ σ ≫ f

theorem descent_eq {y : C} {ψ : ∀ σ : Γ, (act σ).obj y ⟶ y} (hy : IsDescentDatum act μ y ψ)
    (σ τ : Γ) : ψ (σ * τ) = (μ σ τ).inv.app y ≫ (act σ).map (ψ τ) ≫ ψ σ := by
  rw [← hy σ τ]
  simp

theorem coc_cocycle (hx : IsDescentDatum act μ x φ) (y : C) (ψ : ∀ σ : Γ, (act σ).obj y ⟶ y)
    (hy : IsDescentDatum act μ y ψ) (f : y ⟶ x) (σ τ : Γ) :
    coc act x φ y ψ f (σ * τ) = twist act x φ σ (coc act x φ y ψ f τ) ≫ coc act x φ y ψ f σ := by
  have hφ' := descent_eq act μ hx σ τ
  have hψ' := descent_eq act μ hy σ τ
  have hnat : (act (σ * τ)).map (inv f) =
      (μ σ τ).inv.app x ≫ (act σ).map ((act τ).map (inv f)) ≫ (μ σ τ).hom.app y := by
    have h := (μ σ τ).hom.naturality (inv f)
    simp only [Functor.comp_map] at h
    rw [h]
    simp
  unfold coc twist
  simp only [hφ', hψ', hnat]
  simp [Functor.map_comp, Functor.map_inv, IsIso.inv_comp, Category.assoc]

theorem coc_rel (y y' : C) (ψ : ∀ σ : Γ, (act σ).obj y ⟶ y) (ψ' : ∀ σ : Γ, (act σ).obj y' ⟶ y')
    (g : y ⟶ y') (hg : ∀ σ : Γ, ψ σ ≫ g = (act σ).map g ≫ ψ' σ) (f : y ⟶ x) (f' : y' ⟶ x)
    (σ : Γ) :
    coc act x φ y' ψ' f' σ =
      inv (twist act x φ σ (inv f ≫ g ≫ f')) ≫ coc act x φ y ψ f σ ≫ (inv f ≫ g ≫ f') := by
  unfold coc twist
  have h1 : ψ σ ≫ g ≫ f' = (act σ).map g ≫ ψ' σ ≫ f' := by
    rw [← Category.assoc, hg σ, Category.assoc]
  simp [Functor.map_comp, Functor.map_inv, IsIso.inv_comp, Category.assoc, h1]

theorem const_descent (hx : IsDescentDatum act μ x φ) (a : Cocycle act x φ) :
    IsDescentDatum act μ x (fun σ => φ σ ≫ a.1 σ) := by
  intro σ τ
  have h := hx σ τ
  have ha := a.2 σ τ
  simp only
  rw [← Category.assoc, h, ha]
  unfold twist
  simp [Functor.map_comp, Category.assoc]

end Mo384852

open Mo384852

theorem OMA.solution : type_of% @OMA.S_mo_384852.main := by
  intro Γ _ C _ act μ x φ hx
  let RF := fun d d' : Fibre act μ x => DescentIso act μ d.1 d'.1
  let RZ := Cohomologous act x φ
  let F : Fibre act μ x → Cocycle act x φ := fun d =>
    ⟨coc act x φ d.1.1.1 d.1.1.2 (Classical.choice d.2),
      fun σ τ => coc_cocycle act μ x φ hx d.1.1.1 d.1.1.2 d.1.2 (Classical.choice d.2) σ τ⟩
  let G : Cocycle act x φ → Fibre act μ x := fun a =>
    ⟨⟨⟨x, fun σ => φ σ ≫ a.1 σ⟩, const_descent act μ x φ hx a⟩, ⟨𝟙 x⟩⟩
  have hF : ∀ d d' : Fibre act μ x, RF d d' → Quot.mk RZ (F d) = Quot.mk RZ (F d') := by
    intro d d' h
    obtain ⟨g, hg⟩ := h
    apply Quot.sound
    refine ⟨inv (Classical.choice d.2) ≫ g ≫ Classical.choice d'.2, fun σ => ?_⟩
    exact coc_rel act x φ d.1.1.1 d'.1.1.1 d.1.1.2 d'.1.1.2 g hg _ _ σ
  have hG : ∀ a b : Cocycle act x φ, RZ a b → Quot.mk RF (G a) = Quot.mk RF (G b) := by
    intro a b h
    obtain ⟨c, hc⟩ := h
    apply Quot.sound
    refine ⟨c, fun σ => ?_⟩
    show (φ σ ≫ a.1 σ) ≫ c = (act σ).map c ≫ φ σ ≫ b.1 σ
    rw [hc σ]
    unfold twist
    simp [IsIso.inv_comp, Category.assoc]
  refine ⟨{ toFun := Quot.lift (fun d => Quot.mk RZ (F d)) hF
            invFun := Quot.lift (fun a => Quot.mk RF (G a)) hG
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro q
    induction q using Quot.ind with
    | mk d =>
      show Quot.mk RF (G (F d)) = Quot.mk RF d
      apply Quot.sound
      refine ⟨inv (Classical.choice d.2), fun σ => ?_⟩
      show (φ σ ≫ coc act x φ d.1.1.1 d.1.1.2 (Classical.choice d.2) σ) ≫
          inv (Classical.choice d.2) = (act σ).map (inv (Classical.choice d.2)) ≫ d.1.1.2 σ
      unfold coc
      simp [Category.assoc]
  · intro q
    induction q using Quot.ind with
    | mk a =>
      show Quot.mk RZ (F (G a)) = Quot.mk RZ a
      apply Quot.sound
      refine ⟨inv (Classical.choice (G a).2), fun σ => ?_⟩
      show a.1 σ = inv (twist act x φ σ (inv (Classical.choice (G a).2))) ≫
          coc act x φ x (fun σ => φ σ ≫ a.1 σ) (Classical.choice (G a).2) σ ≫
          inv (Classical.choice (G a).2)
      unfold coc twist
      simp [Functor.map_inv, IsIso.inv_comp, Category.assoc]
  · intro a ha
    let d0 : Fibre act μ x := ⟨⟨⟨x, φ⟩, hx⟩, ⟨𝟙 x⟩⟩
    show Quot.mk RZ (F d0) = Quot.mk RZ a
    apply Quot.sound
    refine ⟨inv (Classical.choice d0.2), fun σ => ?_⟩
    show a.1 σ = inv (twist act x φ σ (inv (Classical.choice d0.2))) ≫
        coc act x φ x φ (Classical.choice d0.2) σ ≫ inv (Classical.choice d0.2)
    rw [ha σ]
    unfold coc twist
    simp [Functor.map_inv, IsIso.inv_comp, Category.assoc]
