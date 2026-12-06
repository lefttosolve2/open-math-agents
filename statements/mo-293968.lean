import Mathlib

open CategoryTheory AlgebraicGeometry Opposite

namespace OMA.S_mo_293968

/-- The `MorphismProperty` of étale morphisms between `Scheme.{0}` objects. -/
abbrev etaleMP : MorphismProperty Scheme.{0} := @Etale.{0}

/-- Pullback functor between small étale sites induced by a morphism of schemes `f : Y ⟶ X`. -/
noncomputable def etalePullback {X Y : Scheme.{0}} (f : Y ⟶ X) : X.Etale ⥤ Y.Etale :=
  haveI : etaleMP.HasPullbacksAlong f :=
    MorphismProperty.HasPullbacksAlong.mk (fun _ _ => inferInstance)
  MorphismProperty.Over.pullback etaleMP ⊤ f

/-- Continuity of `etalePullback f` from the small étale site of `X` to that of `Y`. -/
noncomputable instance etalePullback_isContinuous {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (etalePullback f).IsContinuous X.smallEtaleTopology Y.smallEtaleTopology := by
  have hpres : Limits.PreservesLimitsOfShape Limits.WalkingCospan (etalePullback f) := by
    refine ⟨fun {K} => ?_⟩
    have hcomp : etalePullback f ⋙ Scheme.Etale.forget Y =
        Scheme.Etale.forget X ⋙ Over.pullback f := rfl
    have : Limits.PreservesLimit K (etalePullback f ⋙ Scheme.Etale.forget Y) := by
      rw [hcomp]
      infer_instance
    exact Limits.preservesLimit_of_reflects_of_preserves (etalePullback f) (Scheme.Etale.forget Y)
  have hsieve : ∀ {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D] (G : C ⥤ D)
      {U : C} (R : Presieve U),
      Sieve.functorPushforward G (Sieve.generate R) = Sieve.generate (Presieve.map G R) := by
    intro C D _ _ G U R
    refine le_antisymm ?_ ?_
    · intro W w ⟨V, h, a, ⟨V', b, g, hg, heq1⟩, heq2⟩
      refine ⟨G.obj V', a ≫ G.map b, G.map g, ⟨hg⟩, ?_⟩
      rw [heq2, ← heq1, G.map_comp, ← Category.assoc]
    · intro W w ⟨V', a, h', hmem, heq⟩
      cases hmem with
      | of hg => exact ⟨_, _, a, ⟨_, 𝟙 _, _, hg, Category.id_comp _⟩, heq.symm⟩
  have hmap_comp : ∀ {C D E : Type 1} [Category.{0, 1} C] [Category.{0, 1} D] [Category.{0, 1} E]
      (F : C ⥤ D) (G : D ⥤ E) {U : C} (R : Presieve U),
      Presieve.map G (Presieve.map F R) = Presieve.map (F ⋙ G) R := by
    intro C D E _ _ _ F G U R
    funext Z h
    apply propext
    constructor
    · intro h1
      refine @Presieve.map.rec _ _ _ _ G (F.obj U) (Presieve.map F R)
        (fun {Z'} h' _ => Presieve.map (F ⋙ G) R h')
        (fun {Y'} g' hg' => ?_) _ _ h1
      exact @Presieve.map.rec _ _ _ _ F U R
        (fun {Z''} g'' _ => Presieve.map (F ⋙ G) R (G.map g''))
        (fun {X''} f'' hf'' => @Presieve.map.of _ _ _ _ (F ⋙ G) U R _ _ hf'') _ _ hg'
    · intro h1
      exact @Presieve.map.rec _ _ _ _ (F ⋙ G) U R
        (fun {Z'} h' _ => Presieve.map G (Presieve.map F R) h')
        (fun {X'} f' hf' => @Presieve.map.of _ _ _ _ G (F.obj U) (Presieve.map F R) _ _
          (@Presieve.map.of _ _ _ _ F U R _ _ hf')) _ _ h1
  have hcovPres : CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology (etalePullback f) := by
    refine ⟨fun {U S} hS => ?_⟩
    change (Precoverage.comap (Scheme.Etale.forget X)
      (Scheme.overGrothendieckTopology (@Etale) X).toPrecoverage).Saturate U S at hS
    induction hS with
    | of U' R hR =>
      rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff] at hR
      have hcov := (GrothendieckTopology.coverPreserving_overPullback
        (Scheme.grothendieckTopology @Etale) f).cover_preserve hR
      rw [hsieve] at hcov ⊢
      change Sieve.generate (Presieve.map (Over.pullback f)
        (Presieve.map (Scheme.Etale.forget X) R)) ∈
          (Scheme.overGrothendieckTopology (@Etale) Y) ((Over.pullback f).obj ((Scheme.Etale.forget X).obj U')) at hcov
      rw [hmap_comp] at hcov
      change Sieve.generate (Presieve.map (etalePullback f ⋙ Scheme.Etale.forget Y) R) ∈
          (Scheme.overGrothendieckTopology (@Etale) Y) ((Scheme.Etale.forget Y).obj ((etalePullback f).obj U')) at hcov
      rw [← hmap_comp] at hcov
      have hR' : Presieve.map (etalePullback f) R ∈
          (Precoverage.comap (Scheme.Etale.forget Y)
            (Scheme.overGrothendieckTopology (@Etale) Y).toPrecoverage).coverings
            ((etalePullback f).obj U') := by
        rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff]
        exact hcov
      exact Precoverage.Saturate.of ((etalePullback f).obj U') _ hR'
    | top U' =>
      have htop : (⊤ : Sieve ((etalePullback f).obj U')) ≤
          Sieve.functorPushforward (etalePullback f) ⊤ := by
        intro W w _
        exact ⟨U', 𝟙 U', w, trivial, by simp⟩
      exact Y.smallEtaleTopology.superset_covering htop (Y.smallEtaleTopology.top_mem _)
    | pullback U' S' hS' V g ih =>
      have hpb := Y.smallEtaleTopology.pullback_stable ((etalePullback f).map g) ih
      refine Y.smallEtaleTopology.superset_covering ?_ hpb
      intro W w hw
      rcases hw with ⟨U'', s, a, hs, heq⟩
      let P := Limits.pullback s g
      have hp : (S'.pullback g).arrows (Limits.pullback.snd s g : P ⟶ V) := by
        change S'.arrows (Limits.pullback.snd s g ≫ g)
        rw [← Limits.pullback.condition]
        exact S'.downward_closed hs _
      let iso := Limits.PreservesPullback.iso (etalePullback f) s g
      let b : W ⟶ (etalePullback f).obj P :=
        Limits.pullback.lift a w (by simpa [eq_comm] using heq) ≫ iso.inv
      refine ⟨P, Limits.pullback.snd s g, b, hp, ?_⟩
      have hinv : iso.inv ≫ (etalePullback f).map (Limits.pullback.snd s g) =
          Limits.pullback.snd ((etalePullback f).map s) ((etalePullback f).map g) := by
        simp [iso, Limits.PreservesPullback.iso_inv_snd]
      simp [b, Category.assoc, hinv]
      exact (Limits.pullback.lift_snd _ _ _).symm
    | transitive U' S' R' _ hR' ihS ihR =>
      refine Y.smallEtaleTopology.transitive ihS _ fun W w hw => ?_
      rcases hw with ⟨V, s, a, hs, rfl⟩
      have hpb := Y.smallEtaleTopology.pullback_stable a (ihR hs)
      refine Y.smallEtaleTopology.superset_covering ?_ hpb
      intro Z z hz
      rcases hz with ⟨V', t, c, ht, heq⟩
      refine ⟨V', t ≫ s, c, ht, ?_⟩
      rw [Functor.map_comp, ← Category.assoc, heq, Category.assoc]
  have : (etalePullback f).PreservesOneHypercovers X.smallEtaleTopology Y.smallEtaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving hcovPres
  exact inferInstance

/-- Sectionwise tensor product over `ℤ` of two presheaves of abelian groups. -/
noncomputable def tensorPresheaf {C : Type*} [Category C]
    (P Q : Cᵒᵖ ⥤ AddCommGrpCat.{1}) : Cᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj U := AddCommGrpCat.of (TensorProduct ℤ (P.obj U) (Q.obj U))
  map f := AddCommGrpCat.ofHom
    ((TensorProduct.map (P.map f).hom.toIntLinearMap (Q.map f).hom.toIntLinearMap).toAddMonoidHom)
  map_id U := by
    ext x
    change (TensorProduct.map (P.map (𝟙 U)).hom.toIntLinearMap
      (Q.map (𝟙 U)).hom.toIntLinearMap) x = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => rw [map_add, hx, hy]
  map_comp f g := by
    ext x
    change (TensorProduct.map (P.map (f ≫ g)).hom.toIntLinearMap
      (Q.map (f ≫ g)).hom.toIntLinearMap) x =
      (TensorProduct.map (P.map g).hom.toIntLinearMap
        (Q.map g).hom.toIntLinearMap)
        ((TensorProduct.map (P.map f).hom.toIntLinearMap
          (Q.map f).hom.toIntLinearMap) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

/-- Tensor product over `ℤ` in the category of étale sheaves of abelian groups on `X`. -/
noncomputable def sheafTensorProduct {X : Scheme.{0}}
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj (tensorPresheaf F.obj G.obj)

/--
Disproves the claim from MathOverflow 293968 ("Support of étale sheaves"):
given a scheme `X`, a closed subscheme `i : Z ⟶ X` of codimension at least `2`
(meaning every stalk `𝒪_{X, i(z)}` has Krull dimension at least `2`), open complement
`j : U ⟶ X`, an étale sheaf of abelian groups `A` on `U`, and an étale sheaf of
abelian groups `B` on `Z`, the sheaf `C := j_* A ⊗_ℤ i_* B` on `X` need not be zero.
-/
theorem main :
    ¬ ∀ (X Z U : Scheme.{0}) (i : Z ⟶ X) (j : U ⟶ X)
      [IsClosedImmersion i] [IsOpenImmersion j],
      Set.range ⇑j = (Set.range ⇑i)ᶜ →
      (∀ z : Z, (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i z))) →
      ∀ (A : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
        (B : Sheaf Z.smallEtaleTopology AddCommGrpCat.{1}),
        Limits.IsZero
          (sheafTensorProduct
            (((etalePullback j).sheafPushforwardContinuous AddCommGrpCat.{1}
                X.smallEtaleTopology U.smallEtaleTopology).obj A)
            (((etalePullback i).sheafPushforwardContinuous AddCommGrpCat.{1}
                X.smallEtaleTopology Z.smallEtaleTopology).obj B)) := by
  sorry

end OMA.S_mo_293968
