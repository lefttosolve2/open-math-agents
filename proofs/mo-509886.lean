import OMAStatements.S_mo_509886

/-! Sifted colimits in a finite direct category without nontrivial endomorphisms: choose an object
k0 of the diagram whose image has maximal rank; past k0 the diagram is constant with identity maps,
so the image of k0 is a colimit (cocone legs are well defined by connectedness of cospan categories). -/

open CategoryTheory CategoryTheory.Limits

namespace OMA.X_mo_509886

universe u v u' v'

theorem eq_eqToHom {C : Type u} [Category.{v} C] (hC : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X)
    {X Y : C} (h : X = Y) (f : X ⟶ Y) : f = eqToHom h := by
  subst h; simpa using hC X f

theorem hasColimit_of_max {C : Type u} [Category.{v} C]
    (hC : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X)
    {J : Type u'} [Category.{v'} J] [(Functor.diag J).Final] (F : J ⥤ C) (k0 : J)
    (key : ∀ ⦃k : J⦄ (_ : k0 ⟶ k), F.obj k = F.obj k0) : HasColimit F := by
  -- value attached to a cospan
  let val : ∀ (j : J), StructuredArrow (j, k0) (Functor.diag J) → (F.obj j ⟶ F.obj k0) :=
    fun j s => F.map s.hom.1 ≫ eqToHom (key s.hom.2)
  have hconst : ∀ (j : J) (s s' : StructuredArrow (j, k0) (Functor.diag J)), val j s = val j s' := by
    intro j s s'
    have : IsConnected (StructuredArrow (j, k0) (Functor.diag J)) := Functor.Final.out _
    refine constant_of_preserves_morphisms (val j) ?_ s s'
    intro s₁ s₂ g
    have w := StructuredArrow.w g
    have w1 : s₁.hom.1 ≫ g.right = s₂.hom.1 := congrArg Prod.fst w
    simp only [val, ← w1, Functor.map_comp, Category.assoc]
    rw [eq_eqToHom hC (key s₁.hom.2 ▸ (key s₂.hom.2).symm ▸ rfl) (F.map g.right)]
    simp
  have hne : ∀ j : J, Nonempty (StructuredArrow (j, k0) (Functor.diag J)) := fun j => by
    have : IsConnected (StructuredArrow (j, k0) (Functor.diag J)) := Functor.Final.out _
    infer_instance
  let ch : ∀ j : J, StructuredArrow (j, k0) (Functor.diag J) := fun j => Classical.choice (hne j)
  let mk : ∀ (j k : J) (a : j ⟶ k) (b : k0 ⟶ k), StructuredArrow (j, k0) (Functor.diag J) :=
    fun j k a b => StructuredArrow.mk (Y := k) (T := Functor.diag J) ((a, b) : (j, k0) ⟶ (k, k))
  let c : Cocone F :=
    { pt := F.obj k0
      ι := { app := fun j => val j (ch j)
             naturality := by
               intro j j' u
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               rw [hconst j (ch j) (mk j _ (u ≫ (ch j').hom.1) (ch j').hom.2)]
               simp [val, mk] } }
  have hk0 : val k0 (ch k0) = 𝟙 _ := by
    rw [hconst k0 (ch k0) (mk k0 k0 (𝟙 _) (𝟙 _))]
    simp [val, mk]
  exact HasColimit.mk
    { cocone := c
      isColimit :=
        { desc := fun s => s.ι.app k0
          fac := by
            intro s j
            change val j (ch j) ≫ s.ι.app k0 = s.ι.app j
            have hb := s.w (ch j).hom.2
            have ha := s.w (ch j).hom.1
            rw [← hb, eq_eqToHom hC (key (ch j).hom.2).symm (F.map (ch j).hom.2)]
            simp only [val, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact ha
          uniq := by
            intro s m hm
            have := hm k0
            change val k0 (ch k0) ≫ m = s.ι.app k0 at this
            rw [hk0, Category.id_comp] at this
            exact this } }

end OMA.X_mo_509886

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank hrank hC J _ _ F
  have : Nonempty J := IsSifted.nonempty
  let T := {X : C // ∃ j, F.obj j = X}
  have : Nonempty T := ⟨⟨F.obj (Classical.arbitrary J), _, rfl⟩⟩
  obtain ⟨⟨X0, k0, hk0⟩, hmax⟩ := Finite.exists_max (fun X : T => rank X.1)
  subst hk0
  refine OMA.X_mo_509886.hasColimit_of_max hC F k0 ?_
  intro k b
  by_contra h
  have h1 := hrank (F.map b) (Ne.symm h)
  have h2 := hmax ⟨F.obj k, k, rfl⟩
  simp only at h2
  omega
