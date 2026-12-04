import OMAStatements.S_mo_509886
import Mathlib

namespace OMA.P_mo_509886

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

/-- Rigidity: a morphism that does not increase the rank is an identity. -/
lemma rigid {C : Type u} [Category.{v} C] (rank : C → ℕ)
    (hrank : ∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y)
    (hend : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X)
    {X Y : C} (b : X ⟶ Y) (hr : rank Y ≤ rank X) : IsIso b := by
  have h : X = Y := by
    by_contra hne
    exact absurd (hrank b hne) (not_lt.mpr hr)
  subst h
  rw [hend X b]
  infer_instance

/-- An object of the diagram whose image has maximal rank. -/
lemma exists_max {C : Type u} [Category.{v} C] [Finite C] (rank : C → ℕ)
    {J : Type u'} [Category.{v'} J] [Nonempty J] (F : J ⥤ C) :
    ∃ k₀ : J, ∀ j, rank (F.obj j) ≤ rank (F.obj k₀) := by
  have : Nonempty (Set.range F.obj) := ⟨⟨F.obj (Classical.arbitrary J), _, rfl⟩⟩
  obtain ⟨⟨_, k₀, rfl⟩, h⟩ := Finite.exists_max (fun x : Set.range F.obj => rank x.1)
  exact ⟨k₀, fun j => h ⟨F.obj j, j, rfl⟩⟩

/-- The packaged cocone data. -/
lemma key {C : Type u} [Category.{v} C] [Finite C] (rank : C → ℕ)
    (hrank : ∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y)
    (hend : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X)
    (J : Type u') [Category.{v'} J] [IsSifted J] (F : J ⥤ C) :
    ∃ (k₀ : J) (ι : ∀ j, F.obj j ⟶ F.obj k₀),
      (∀ (j j' : J) (u : j ⟶ j'), F.map u ≫ ι j' = ι j) ∧
      (∀ (s : Cocone F) (j : J), ι j ≫ s.ι.app k₀ = s.ι.app j) := by
  have : Nonempty J := IsSifted.nonempty
  obtain ⟨k₀, hk₀⟩ := exists_max rank F
  have hiso : ∀ {k' : J} (b : k₀ ⟶ k'), IsIso (F.map b) :=
    fun {k'} b => rigid rank hrank hend (F.map b) (hk₀ k')
  have hconn : ∀ j : J, IsConnected (StructuredArrow (j, k₀) (Functor.diag J)) :=
    fun j => Functor.Final.out (F := Functor.diag J) (j, k₀)
  -- the candidate leg attached to a cospan
  let g : ∀ j : J, StructuredArrow (j, k₀) (Functor.diag J) → (F.obj j ⟶ F.obj k₀) :=
    fun j σ => F.map σ.hom.1 ≫ inv (F.map σ.hom.2)
  have hg : ∀ (j : J) (σ : StructuredArrow (j, k₀) (Functor.diag J)),
      g j σ ≫ F.map σ.hom.2 = F.map σ.hom.1 := by
    intro j σ
    simp [g]
  -- the leg does not depend on the cospan
  have hconst : ∀ (j : J) (σ σ' : StructuredArrow (j, k₀) (Functor.diag J)),
      g j σ = g j σ' := by
    intro j
    refine constant_of_preserves_morphisms (g j) ?_
    intro σ σ' φ
    have h1 : σ.hom.1 ≫ φ.right = σ'.hom.1 := by
      have := congrArg Prod.fst (StructuredArrow.w φ)
      simpa using this
    have h2 : σ.hom.2 ≫ φ.right = σ'.hom.2 := by
      have := congrArg Prod.snd (StructuredArrow.w φ)
      simpa using this
    have h3 : g j σ ≫ F.map σ'.hom.2 = F.map σ'.hom.1 := by
      rw [← h2, ← h1, F.map_comp, F.map_comp, ← Category.assoc, hg j σ]
    have h4 : g j σ' ≫ F.map σ'.hom.2 = F.map σ'.hom.1 := hg j σ'
    exact (cancel_mono (F.map σ'.hom.2)).mp (h3.trans h4.symm)
  refine ⟨k₀, fun j => g j (Classical.arbitrary _), ?_, ?_⟩
  · intro j j' u
    let σ' : StructuredArrow (j', k₀) (Functor.diag J) := Classical.arbitrary _
    let τ : StructuredArrow (j, k₀) (Functor.diag J) :=
      StructuredArrow.mk (Y := σ'.right)
        ((u ≫ σ'.hom.1, σ'.hom.2) : (j, k₀) ⟶ (Functor.diag J).obj σ'.right)
    have hτ : g j τ = F.map u ≫ g j' σ' := by
      simp [g, τ]
    exact hτ.symm.trans (hconst j τ _)
  · intro s j
    let σ : StructuredArrow (j, k₀) (Functor.diag J) := Classical.arbitrary _
    have e1 : F.map σ.hom.1 ≫ s.ι.app σ.right = s.ι.app j := s.w σ.hom.1
    have e2 : F.map σ.hom.2 ≫ s.ι.app σ.right = s.ι.app k₀ := s.w σ.hom.2
    show g j σ ≫ s.ι.app k₀ = s.ι.app j
    rw [← e2, ← Category.assoc, hg j σ, e1]

end OMA.P_mo_509886

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank hrank hend J _ _ F
  obtain ⟨k₀, ι, hnat, hfac⟩ := OMA.P_mo_509886.key rank hrank hend J F
  have hid : ι k₀ = 𝟙 _ := hend _ _
  exact HasColimit.mk
    { cocone :=
        { pt := F.obj k₀
          ι :=
            { app := ι
              naturality := by
                intro j j' u
                simp [hnat] } }
      isColimit :=
        { desc := fun s => s.ι.app k₀
          fac := fun s j => hfac s j
          uniq := fun s m hm => by
            have h := hm k₀
            simpa [hid] using h } }
