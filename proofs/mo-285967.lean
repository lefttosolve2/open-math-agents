import OMAStatements.S_mo_285967

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_285967

namespace KanAux

abbrev D : Type := Discrete PUnit.{1}

/-- the point at `b0` -/
abbrev pt {B : Type} [SmallCategory B] (b0 : B) : D ⥤ B := (Functor.const D).obj b0

/-- the constant functor at a point of `Type` -/
abbrev one1 : D ⥤ Type := (Functor.const D).obj PUnit.{1}

/-- Left Kan extension of a point along a point is representable. -/
theorem repr {B : Type} [SmallCategory B] (b0 : B) (L : B ⥤ Type)
    (α : one1 ⟶ pt b0 ⋙ L) [L.IsLeftKanExtension α] :
    Nonempty (L ≅ coyoneda.obj (op b0)) := by
  let x0 : L.obj b0 := α.app ⟨⟨⟩⟩ PUnit.unit
  let G : B ⥤ Type := coyoneda.obj (op b0)
  let β : one1 ⟶ pt b0 ⋙ G :=
    { app := fun _ => TypeCat.ofHom (fun _ => 𝟙 b0)
      naturality := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩⟩
        ext x
        simp [G] }
  let ψ : L ⟶ G := L.descOfIsLeftKanExtension α G β
  have hψ : ψ.app b0 x0 = 𝟙 b0 := by
    have := L.descOfIsLeftKanExtension_fac_app α G β ⟨⟨⟩⟩
    simpa [β] using ConcreteCategory.congr_hom this PUnit.unit
  let θ : G ⟶ L :=
    { app := fun b => TypeCat.ofHom (fun w => L.map w x0)
      naturality := by
        intro b b' k
        ext w
        simp [G] }
  refine ⟨
    { hom := ψ
      inv := θ
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩
  · apply L.hom_ext_of_isLeftKanExtension α
    ext ⟨⟨⟩⟩ u
    cases u
    simp [θ, hψ, x0]
  · ext b w
    have := ConcreteCategory.congr_hom (ψ.naturality w) x0
    simp only [types_comp_apply] at this
    change ψ.app b (L.map w x0) = w
    rw [this, hψ]
    simp [G]

theorem hom_one_one (f : WalkingParallelPair.one ⟶ WalkingParallelPair.one) : f = 𝟙 _ := by
  have : ∀ g : WalkingParallelPairHom WalkingParallelPair.one WalkingParallelPair.one,
      g = WalkingParallelPairHom.id WalkingParallelPair.one := fun g => by
    cases g
    rfl
  exact this f

theorem fullFaithful_pt {B : Type} [SmallCategory B] (b0 : B)
    (h : ∀ f : b0 ⟶ b0, f = 𝟙 b0) : (pt b0).Full ∧ (pt b0).Faithful := by
  refine ⟨⟨fun {X Y} f => ⟨eqToHom (Subsingleton.elim X Y), ?_⟩⟩, ⟨fun {X Y} a b _ => ?_⟩⟩
  · simp [pt, h f]
  · exact Subsingleton.elim a b

theorem fullFaithful_one1 : one1.Full ∧ one1.Faithful := by
  refine ⟨⟨fun {X Y} f => ⟨eqToHom (Subsingleton.elim X Y), ?_⟩⟩, ⟨fun {X Y} a b _ => ?_⟩⟩
  · ext x
    subsingleton
  · exact Subsingleton.elim a b

end KanAux

open KanAux

theorem OMA.solution : type_of% @OMA.S_mo_285967.main := by
  refine ⟨⟨D, WalkingParallelPair, inferInstance, inferInstance,
    pt WalkingParallelPair.one, one1, (fullFaithful_pt _ hom_one_one).1,
    (fullFaithful_pt _ hom_one_one).2, fullFaithful_one1.1, fullFaithful_one1.2,
    ⟨(pt WalkingParallelPair.one).leftKanExtension one1,
      (pt WalkingParallelPair.one).leftKanExtensionUnit one1, inferInstance⟩, ?_⟩,
    ⟨D, Fin 2, inferInstance, inferInstance, pt (0 : Fin 2), one1,
      (fullFaithful_pt _ (fun _ => Subsingleton.elim _ _)).1,
      (fullFaithful_pt _ (fun _ => Subsingleton.elim _ _)).2, fullFaithful_one1.1,
      fullFaithful_one1.2,
      ⟨(pt (0 : Fin 2)).leftKanExtension one1,
        (pt (0 : Fin 2)).leftKanExtensionUnit one1, inferInstance⟩, ?_⟩⟩
  · intro L α hL hfaith
    obtain ⟨e⟩ := repr WalkingParallelPair.one L α
    have hempty : IsEmpty (L.obj WalkingParallelPair.zero) := by
      refine ⟨fun x => ?_⟩
      have none : ∀ w : WalkingParallelPairHom WalkingParallelPair.one WalkingParallelPair.zero,
          False := fun w => by cases w
      exact none (e.hom.app WalkingParallelPair.zero x)
    have h1 : L.map WalkingParallelPairHom.left = L.map WalkingParallelPairHom.right := by
      ext x
      exact (hempty.false x).elim
    have h2 := hfaith.map_injective h1
    cases h2
  · intro L α hL hrefl
    obtain ⟨e⟩ := repr (0 : Fin 2) L α
    let u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have hG : IsIso ((coyoneda.obj (op (0 : Fin 2))).map u) := by
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ => Subsingleton.elim (α := (0 : Fin 2) ⟶ 0) a b,
        fun z => ⟨𝟙 _, Subsingleton.elim (α := (0 : Fin 2) ⟶ 1) _ _⟩⟩
    have hL1 : IsIso (L.map u) := by
      have : L.map u = e.hom.app 0 ≫ (coyoneda.obj (op (0 : Fin 2))).map u ≫ e.inv.app 1 := by
        calc L.map u = L.map u ≫ e.hom.app 1 ≫ e.inv.app 1 := by simp
          _ = (L.map u ≫ e.hom.app 1) ≫ e.inv.app 1 := by rw [Category.assoc]
          _ = _ := by rw [e.hom.naturality u, Category.assoc]
      rw [this]
      infer_instance
    have hu : IsIso u := hrefl.reflects u
    have := leOfHom (inv u)
    exact absurd this (by decide)
