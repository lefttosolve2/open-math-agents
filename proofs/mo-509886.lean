import OMAStatements.S_mo_509886

namespace OMA.P_mo_509886

open OMA.S_mo_509886
open CategoryTheory CategoryTheory.Limits

universe u v u' v'

theorem solution : ∀ (C : Type u) [Category.{v} C] [Finite C],
    (∀ X Y : C, Finite (X ⟶ Y)) →
    ∀ (rank : C → ℕ),
      (∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y) →
      (∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X) →
      ∀ (J : Type u') [Category.{v'} J] [IsSifted J] (F : J ⥤ C), HasColimit F := by
  intro C _ _ _ rank hrank hendo J _ _ F
  have hJ_ne : Nonempty J := IsSifted.nonempty
  -- Pick j₀ : J maximizing rank (F.obj j)
  have hex_max : ∃ j₀ : J, ∀ j : J, rank (F.obj j) ≤ rank (F.obj j₀) := by
    have hfin_img : (Set.range (fun j : J => rank (F.obj j))).Finite :=
      (Set.finite_univ.image rank).subset (by rintro _ ⟨j, rfl⟩; exact ⟨F.obj j, Set.mem_univ _, rfl⟩)
    have hne_img : (Set.range (fun j : J => rank (F.obj j))).Nonempty :=
      ⟨rank (F.obj (Classical.arbitrary J)), Classical.arbitrary J, rfl⟩
    obtain ⟨m, hm_mem, hmax⟩ :=
      Finset.exists_max_image hfin_img.toFinset id (by
        obtain ⟨y, hy⟩ := hne_img
        exact ⟨y, hfin_img.mem_toFinset.mpr hy⟩)
    obtain ⟨j₀, hj₀⟩ := hfin_img.mem_toFinset.mp hm_mem
    dsimp only at hj₀
    refine ⟨j₀, fun j => ?_⟩
    rw [hj₀]
    exact hmax (rank (F.obj j)) (hfin_img.mem_toFinset.mpr ⟨j, rfl⟩)
  obtain ⟨j₀, hj₀_max⟩ := hex_max
  have heq_of_hom : ∀ {k : J}, (j₀ ⟶ k) → F.obj k = F.obj j₀ := by
    intro k h
    by_contra hne
    have hlt := hrank (F.map h) (Ne.symm hne)
    have hle := hj₀_max k
    omega
  have hmap_of_eq : ∀ {X Y : C} (hXY : X = Y) (f : X ⟶ Y), f = eqToHom hXY := by
    intro X Y hXY f
    subst hXY
    exact hendo X f
  -- For any j : J, every cospan X : StructuredArrow (j, j₀) (Functor.diag J) gives
  -- a morphism F.obj j ⟶ F.obj j₀, independent of X by connectedness of StructuredArrow.
  let cospanHom (j : J) (X : StructuredArrow (j, j₀) (Functor.diag J)) : F.obj j ⟶ F.obj j₀ :=
    F.map X.hom.1 ≫ eqToHom (heq_of_hom X.hom.2)
  have hcospan_inv : ∀ (j : J) (X Y : StructuredArrow (j, j₀) (Functor.diag J)),
      cospanHom j X = cospanHom j Y := by
    intro j X Y
    refine @constant_of_preserves_morphisms _ _
      (Functor.Final.out (F := Functor.diag J) (j, j₀)).toIsPreconnected
      _ (cospanHom j) (fun A B φ => ?_) X Y
    dsimp only [cospanHom]
    have h1 : A.hom.1 ≫ φ.right = B.hom.1 := by simpa using congrArg Prod.fst φ.w
    have h2 : F.map φ.right = eqToHom ((heq_of_hom A.hom.2).trans (heq_of_hom B.hom.2).symm) :=
      hmap_of_eq _ (F.map φ.right)
    rw [← h1, F.map_comp, Category.assoc, h2, eqToHom_trans]
  have hpick : ∀ j : J, Nonempty (StructuredArrow (j, j₀) (Functor.diag J)) := fun j =>
    (Functor.Final.out (F := Functor.diag J) (j, j₀)).is_nonempty
  let ι_app (j : J) : F.obj j ⟶ F.obj j₀ := cospanHom j (Classical.choice (hpick j))
  have hι_eq : ∀ (j : J) (X : StructuredArrow (j, j₀) (Functor.diag J)),
      ι_app j = cospanHom j X := fun j X => hcospan_inv j _ X
  have hι_nat : ∀ {j₁ j₂ : J} (f : j₁ ⟶ j₂), F.map f ≫ ι_app j₂ = ι_app j₁ := by
    intro j₁ j₂ f
    let X := Classical.choice (hpick j₂)
    let X' : StructuredArrow (j₁, j₀) (Functor.diag J) :=
      StructuredArrow.mk (Y := X.right) (f ≫ X.hom.1, X.hom.2)
    rw [hι_eq j₁ X', hι_eq j₂ X]
    dsimp only [cospanHom, X']
    change F.map f ≫ F.map X.hom.1 ≫ eqToHom _ = F.map (f ≫ X.hom.1) ≫ eqToHom _
    rw [F.map_comp, Category.assoc]
  have hι_j₀ : ι_app j₀ = 𝟙 (F.obj j₀) := by
    let X₀ : StructuredArrow (j₀, j₀) (Functor.diag J) :=
      StructuredArrow.mk (Y := j₀) (𝟙 j₀, 𝟙 j₀)
    rw [hι_eq j₀ X₀]
    dsimp only [cospanHom, X₀]
    change F.map (𝟙 j₀) ≫ eqToHom _ = 𝟙 (F.obj j₀)
    rw [F.map_id, Category.id_comp]
    exact hendo _ _
  let c : Cocone F :=
    { pt := F.obj j₀
      ι := { app := ι_app, naturality := fun _ _ f => by simpa using hι_nat f } }
  refine ⟨⟨c, ?_⟩⟩
  refine
    { desc := fun s => s.ι.app j₀
      fac := fun s j => by
        let X := Classical.choice (hpick j)
        change ι_app j ≫ s.ι.app j₀ = s.ι.app j
        rw [hι_eq j X]
        dsimp only [cospanHom]
        have hcomp : eqToHom (heq_of_hom X.hom.2) ≫ s.ι.app j₀ = s.ι.app X.right := by
          have hw := s.w X.hom.2
          have hFh : F.map X.hom.2 = eqToHom (heq_of_hom X.hom.2).symm := hmap_of_eq _ _
          rw [hFh] at hw
          have h1 := congrArg (fun g => eqToHom (heq_of_hom X.hom.2) ≫ g) hw
          simpa [Category.assoc] using h1.symm
        rw [Category.assoc, hcomp]
        exact s.w X.hom.1
      uniq := fun s m hm => by
        have h0 := hm j₀
        change ι_app j₀ ≫ m = s.ι.app j₀ at h0
        rwa [hι_j₀, Category.id_comp] at h0 }

end OMA.P_mo_509886

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := OMA.P_mo_509886.solution
