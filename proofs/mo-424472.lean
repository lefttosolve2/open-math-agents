-- Upstream: statements/mo-424472.lean (declaration OMA.S_mo_424472.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_424472
import Mathlib

namespace OMA.S_mo_424472

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe w₁ x₁ w₂ x₂ w₃ x₃ w

section General

variable {C : Type w₁} [Category.{x₁} C] [MonoidalCategory C]
  {D : Type w₂} [Category.{x₂} D] [MonoidalCategory D]
  {E : Type w₃} [Category.{x₃} E] [MonoidalCategory E]

def idFoobar (C : Type w₁) [Category.{x₁} C] [MonoidalCategory C] : FoobarMonoidal (𝟭 C) where
  ε := 𝟙 _
  δ X Y := 𝟙 _
  δ_natural_left f X' := by simp
  δ_natural_right X' f := by simp
  left_unitality X := by simp
  right_unitality X := by simp
  coassociativity X Y Z := by simp

def compFoobar (F : C ⥤ D) (G : D ⥤ E) (SF : FoobarMonoidal F) (SG : FoobarMonoidal G) :
    FoobarMonoidal (F ⋙ G) where
  ε := SG.ε ≫ G.map SF.ε
  δ X Y := G.map (SF.δ X Y) ≫ SG.δ (F.obj X) (F.obj Y)
  δ_natural_left f X' := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [SG.δ_natural_left, ← G.map_comp_assoc, SF.δ_natural_left, G.map_comp_assoc]
  δ_natural_right X' f := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [SG.δ_natural_right, ← G.map_comp_assoc, SF.δ_natural_right, G.map_comp_assoc]
  left_unitality X := by
    simp only [Functor.comp_obj, Functor.comp_map]
    have h := SG.left_unitality (F.obj X)
    rw [← G.map_comp_assoc, SF.left_unitality, G.map_comp_assoc, ← SG.δ_natural_left,
      reassoc_of% h, comp_whiskerRight]
  right_unitality X := by
    simp only [Functor.comp_obj, Functor.comp_map]
    have h := SG.right_unitality (F.obj X)
    rw [← G.map_comp_assoc, SF.right_unitality, G.map_comp_assoc, ← SG.δ_natural_right,
      reassoc_of% h, MonoidalCategory.whiskerLeft_comp]
  coassociativity X Y Z := by
    have h1 := SG.δ_natural_left (SF.δ X Y) (F.obj Z)
    have h2 := SG.coassociativity (F.obj X) (F.obj Y) (F.obj Z)
    have h3 := congrArg G.map (SF.coassociativity X Y Z)
    simp only [G.map_comp] at h3
    have h4 := SG.δ_natural_right (F.obj X) (SF.δ Y Z)
    simp only [Functor.comp_obj, Functor.comp_map, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h1, h2, reassoc_of% h3, reassoc_of% h4]

theorem foobar_δ_natural {F : C ⥤ D} (S : FoobarMonoidal F) {X X' Y Y' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    S.δ X Y ≫ (F.map f ⊗ₘ F.map g) = F.map (f ⊗ₘ g) ≫ S.δ X' Y' := by
  rw [MonoidalCategory.tensorHom_def, reassoc_of% (S.δ_natural_left f Y), S.δ_natural_right,
    ← F.map_comp_assoc, ← MonoidalCategory.tensorHom_def]

theorem natTrans_part (F₁ F₂ F₃ : C ⥤ D) (G₁ G₂ : D ⥤ E)
    (SF₁ : FoobarMonoidal F₁) (SF₂ : FoobarMonoidal F₂) (SF₃ : FoobarMonoidal F₃)
    (SG₁ : FoobarMonoidal G₁) (SG₂ : FoobarMonoidal G₂)
    (SGF₁ : FoobarMonoidal (F₁ ⋙ G₁)) (SGF₂ : FoobarMonoidal (F₂ ⋙ G₂))
    (e₁ : SGF₁.ε = SG₁.ε ≫ G₁.map SF₁.ε)
    (d₁ : ∀ X Y, SGF₁.δ X Y = G₁.map (SF₁.δ X Y) ≫ SG₁.δ (F₁.obj X) (F₁.obj Y))
    (e₂ : SGF₂.ε = SG₂.ε ≫ G₂.map SF₂.ε)
    (d₂ : ∀ X Y, SGF₂.δ X Y = G₂.map (SF₂.δ X Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y)) :
    IsFoobarNatTrans SF₁ SF₁ (𝟙 F₁) ∧
      (∀ (θ : F₁ ⟶ F₂) (η : F₂ ⟶ F₃),
        IsFoobarNatTrans SF₁ SF₂ θ → IsFoobarNatTrans SF₂ SF₃ η →
        IsFoobarNatTrans SF₁ SF₃ (θ ≫ η)) ∧
      (∀ (θ : F₁ ⟶ F₂) (η : G₁ ⟶ G₂),
        IsFoobarNatTrans SF₁ SF₂ θ → IsFoobarNatTrans SG₁ SG₂ η →
        IsFoobarNatTrans SGF₁ SGF₂ (θ ◫ η)) := by
  refine ⟨⟨by simp, fun X Y => by simp⟩, fun θ η hθ hη => ⟨?_, fun X Y => ?_⟩,
    fun θ η hθ hη => ⟨?_, fun X Y => ?_⟩⟩
  · rw [NatTrans.comp_app, reassoc_of% hθ.1, hη.1]
  · rw [NatTrans.comp_app, NatTrans.comp_app, ← tensorHom_comp_tensorHom,
      reassoc_of% (hθ.2 X Y), hη.2 X Y]
    simp only [NatTrans.comp_app, Category.assoc]
  · rw [e₁, e₂, NatTrans.hcomp_app, Category.assoc, η.naturality_assoc, ← G₂.map_comp, hθ.1,
      ← Category.assoc, hη.1]
  · rw [d₁, d₂, NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app,
      ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% (hη.2 (F₁.obj X) (F₁.obj Y)), η.naturality_assoc, foobar_δ_natural SG₂,
      ← G₂.map_comp_assoc, hθ.2 X Y, G₂.map_comp_assoc]

theorem unit_part (F : C ⥤ D) (S : FoobarMonoidal F) :
    (λ_ (F.obj (𝟙_ C))).inv ≫ (S.ε ▷ F.obj (𝟙_ C)) =
      (ρ_ (F.obj (𝟙_ C))).inv ≫ (F.obj (𝟙_ C) ◁ S.ε) := by
  rw [← S.left_unitality, ← S.right_unitality, unitors_inv_equal]

noncomputable def oplaxOfFoobar (F : C ⥤ D) (S : FoobarMonoidal F) [IsIso S.ε] : F.OplaxMonoidal where
  η := inv S.ε
  δ := S.δ
  δ_natural_left := S.δ_natural_left
  δ_natural_right := S.δ_natural_right
  oplax_associativity := S.coassociativity
  oplax_left_unitality X := by
    rw [reassoc_of% (S.left_unitality X), ← comp_whiskerRight, IsIso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  oplax_right_unitality X := by
    rw [reassoc_of% (S.right_unitality X), ← MonoidalCategory.whiskerLeft_comp,
      IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

noncomputable def foobarOfOplax (F : C ⥤ D) (O : F.OplaxMonoidal) [IsIso O.η] : FoobarMonoidal F where
  ε := inv O.η
  δ := O.δ
  δ_natural_left := O.δ_natural_left
  δ_natural_right := O.δ_natural_right
  coassociativity := O.oplax_associativity
  left_unitality X := by
    rw [O.oplax_left_unitality X]
    simp only [Category.assoc, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  right_unitality X := by
    rw [O.oplax_right_unitality X]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem oplax_part (F : C ⥤ D) :
    (∀ (S : FoobarMonoidal F) [IsIso S.ε],
        ∃ O : F.OplaxMonoidal, O.η = inv S.ε ∧ ∀ X Y, O.δ X Y = S.δ X Y) ∧
      (∀ (O : F.OplaxMonoidal) [IsIso O.η],
        ∃ S : FoobarMonoidal F, S.ε = inv O.η ∧ ∀ X Y, S.δ X Y = O.δ X Y) :=
  ⟨fun S _ => ⟨oplaxOfFoobar F S, rfl, fun _ _ => rfl⟩,
    fun O _ => ⟨foobarOfOplax F O, rfl, fun _ _ => rfl⟩⟩

end General

theorem type_part (C : Type w₁) [Category.{x₁} C] [MonoidalCategory C]
    (F : C ⥤ Type w) (S : FoobarMonoidal F) : IsIso S.ε := by
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, ?_⟩⟩
  have h := congrArg (fun f => f y) (unit_part F S)
  simp at h
  exact (Prod.mk.inj h).1

def zeroFoobar (k : Type w) [Field k] (C : Type w₁) [Category.{x₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) : FoobarMonoidal F where
  ε := 0
  δ _ _ := 0
  δ_natural_left _ _ := by simp
  δ_natural_right _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp
  coassociativity _ _ _ := by simp

theorem module_part (k : Type w) [Field k] (C : Type w₁) [Category.{x₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) :
    (∀ (S : FoobarMonoidal F),
        (S.ε = 0 ∧ ∀ X : C, S.δ (𝟙_ C) X = 0 ∧ S.δ X (𝟙_ C) = 0) ∨ IsIso S.ε) ∧
      (∃ S : FoobarMonoidal F, S.ε = 0 ∧ ∀ X Y : C, S.δ X Y = 0) := by
  refine ⟨fun S => ?_, ⟨zeroFoobar k C F, rfl, fun _ _ => rfl⟩⟩
  have hsmul : ∀ r : k, S.ε.hom r = r • S.ε.hom 1 := by
    intro r
    rw [← map_smul, smul_eq_mul, mul_one]
  by_cases he : S.ε.hom 1 = 0
  · left
    have hε : S.ε = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp [hsmul r, he]
    refine ⟨hε, fun X => ⟨?_, ?_⟩⟩
    · have h := S.left_unitality X
      rw [hε, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero,
        ← Limits.comp_zero (f := F.map (λ_ X).inv)] at h
      exact (cancel_epi _).1 h
    · have h := S.right_unitality X
      rw [hε, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
        ← Limits.comp_zero (f := F.map (ρ_ X).inv)] at h
      exact (cancel_epi _).1 h
  · right
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · change S.ε.hom a = S.ε.hom b at hab
      rw [hsmul a, hsmul b, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hab
      exact sub_eq_zero.1 (hab.resolve_right he)
    · set e := S.ε.hom 1 with he_def
      have h := congrArg (fun f => f.hom y) (unit_part F S)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      have h' : e ⊗ₜ[k] y = y ⊗ₜ[k] e := by
        simpa [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
          ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
          ModuleCat.MonoidalCategory.whiskerRight_apply,
          ModuleCat.MonoidalCategory.whiskerLeft_apply] using h
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (F.obj (𝟙_ C)), φ e ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact he ((Module.forall_dual_apply_eq_zero_iff k e).1 hc)
      have key := congrArg (fun t => TensorProduct.lid k _ (TensorProduct.map φ LinearMap.id t)) h'
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul] at key
      refine ⟨(φ e)⁻¹ * φ y, ?_⟩
      change S.ε.hom _ = y
      rw [hsmul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hφ, one_smul]

def shiftFoobar : FoobarMonoidal shiftOne where
  ε := ⟨Nat.zero_le _⟩
  δ X Y := ⟨by change X.val + Y.val + 1 ≤ (X.val + 1) + (Y.val + 1); omega⟩
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  coassociativity _ _ _ := rfl

theorem shift_part : (∃ S : FoobarMonoidal shiftOne, ¬ IsIso S.ε) ∧
    IsEmpty shiftOne.LaxMonoidal ∧ IsEmpty shiftOne.OplaxMonoidal := by
  refine ⟨⟨shiftFoobar, fun h => ?_⟩, ⟨fun L => ?_⟩, ⟨fun O => ?_⟩⟩
  · have := (inv shiftFoobar.ε).down
    change 0 + 1 ≤ 0 at this
    omega
  · have := (L.μ (⟨0⟩ : NatAdd) ⟨0⟩).down
    change (0 + 1) + (0 + 1) ≤ (0 + 0) + 1 at this
    omega
  · have := O.η.down
    change 0 + 1 ≤ 0 at this
    omega

end OMA.S_mo_424472

open OMA.S_mo_424472 in
theorem OMA.solution : type_of% @OMA.S_mo_424472.main :=
  ⟨fun C _ _ => ⟨idFoobar C, rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ F G SF SG => ⟨compFoobar F G SF SG, rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ F₁ F₂ F₃ G₁ G₂ SF₁ SF₂ SF₃ SG₁ SG₂ SGF₁ SGF₂ e₁ d₁ e₂ d₂ =>
      natTrans_part F₁ F₂ F₃ G₁ G₂ SF₁ SF₂ SF₃ SG₁ SG₂ SGF₁ SGF₂ e₁ d₁ e₂ d₂,
    fun _ _ _ _ _ _ F S => unit_part F S,
    fun _ _ _ _ _ _ F => oplax_part F,
    fun C _ _ F S => type_part C F S,
    fun k _ C _ _ F => module_part k C F,
    shift_part⟩
