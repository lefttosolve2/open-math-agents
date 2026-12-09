import OMAStatements.S_mo_442083
import Mathlib

-- Problem: mo-442083
-- Upstream: https://mathoverflow.net/questions/442083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open CategoryTheory Limits Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_442083.main := by
  intro T₁ _ T₂ _ _ _ _ _ _ F G α hvan
  have hex : ∀ A : T₁, ∃ (Z : T₂) (β : G.obj A ⟶ Z)
      (γ : Z ⟶ (shiftFunctor T₂ (1:ℤ)).obj (F.obj A)),
      Triangle.mk (α.app A) β γ ∈ distTriang T₂ :=
    fun A => distinguished_cocone_triangle (α.app A)
  choose Z β γ hd using hex
  have huniq : ∀ (A B : T₁) (c c' : Z A ⟶ Z B), c ≫ γ B = c' ≫ γ B → c = c' := by
    intro A B c c' h
    have h0 : (c - c') ≫ (Triangle.mk (α.app B) (β B) (γ B)).mor₃ = 0 := by
      change (c - c') ≫ γ B = 0
      rw [Preadditive.sub_comp, h, sub_self]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (hd B) (c - c') h0
    have := hvan A B (Z A) (β A) (γ A) (hd A) g
    rw [this] at hg
    exact sub_eq_zero.mp (hg.trans zero_comp)
  have hfill : ∀ (A B : T₁) (f : A ⟶ B), ∃ c : Z A ⟶ Z B,
      β A ≫ c = G.map f ≫ β B ∧
      γ A ≫ (shiftFunctor T₂ (1:ℤ)).map (F.map f) = c ≫ γ B := by
    intro A B f
    exact complete_distinguished_triangle_morphism _ _ (hd A) (hd B) (F.map f) (G.map f)
      (α.naturality f).symm
  choose m hm1 hm2 using hfill
  refine ⟨{ obj := Z, map := fun {A B} f => m A B f, map_id := ?_, map_comp := ?_ },
    { app := β, naturality := ?_ }, { app := γ, naturality := ?_ }, hd⟩
  · intro A
    apply huniq
    rw [← hm2]
    simp
  · intro A B C f g
    apply huniq
    rw [← hm2, Category.assoc, ← hm2, ← Category.assoc, ← hm2]
    simp
  · intro A B f
    exact (hm1 A B f).symm
  · intro A B f
    exact (hm2 A B f).symm
