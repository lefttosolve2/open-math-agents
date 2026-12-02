import OMAStatements.S_mo_286584
import Mathlib

namespace OMA.W222

open CategoryTheory Limits

universe w u v

section
variable {J : Type w} [SmallCategory J] {D : Type u} [Category.{v} D] [Abelian D]
  [IsGrothendieckAbelian.{w} D]

instance instSep : HasSeparator (J ⥤ D) := by
  have : HasSeparator (Jᵒᵖᵒᵖ ⥤ D) := Presheaf.hasSeparator (C := Jᵒᵖ) D
  exact HasSeparator.of_equivalence ((opOpEquivalence J).congrLeft)

instance instAB5 : AB5OfSize.{w, w} (J ⥤ D) where
  ofShape _ _ _ := inferInstance

instance instGroth : IsGrothendieckAbelian.{w} (J ⥤ D) where

theorem pi_epi (j : J) [EnoughProjectives (J ⥤ D)] {ι : Type w} (Y Z : ι → D)
    (e : ∀ i, Y i ⟶ Z i) [∀ i, Epi (e i)] : Epi (Limits.Pi.map e) := by
  let F : ι → J ⥤ D := fun i => (Functor.const J).obj (Z i)
  let G : ι → J ⥤ D := fun i => (Functor.const J).obj (Y i)
  let c : ∀ i, G i ⟶ F i := fun i => (Functor.const J).map (e i)
  have hc : ∀ i, Epi (c i) := fun i => by
    rw [NatTrans.epi_iff_epi_app']
    intro k
    dsimp [c]
    infer_instance
  let g : ∀ i, Projective.over (∏ᶜ F) ⟶ G i := fun i =>
    Projective.factorThru (Projective.π (∏ᶜ F) ≫ Pi.π F i) (c i)
  have hg : ∀ i, g i ≫ c i = Projective.π (∏ᶜ F) ≫ Pi.π F i := fun i =>
    Projective.factorThru_comp _ _
  have key : (Pi.lift fun i => (g i).app j) ≫ Limits.Pi.map e =
      (Projective.π (∏ᶜ F)).app j ≫ (piObjIso F j).hom := by
    ext i
    have := congrArg (fun t => NatTrans.app t j) (hg i)
    simp only [NatTrans.comp_app] at this
    simp only [Category.assoc]
    erw [piObjIso_hom_comp_π]
    simpa [c, F] using this
  exact epi_of_epi_fac key

instance rightAdj_epi (j : J) [EnoughProjectives (J ⥤ D)] :
    (evaluationRightAdjoint D j).PreservesEpimorphisms where
  preserves {X Y} f _ := by
    rw [NatTrans.epi_iff_epi_app']
    intro k
    have : ((evaluationRightAdjoint D j).map f).app k = Limits.Pi.map (fun _ : k ⟶ j => f) := by
      rfl
    rw [this]
    exact pi_epi j _ _ _

theorem enoughProj_D (j : J) [EnoughProjectives (J ⥤ D)] : EnoughProjectives D where
  presentation X := by
    let L := evaluationLeftAdjoint D j
    let P := Projective.over (L.obj X)
    have hP : Projective (P.obj j) :=
      (evaluationAdjunctionLeft D j).map_projective P inferInstance
    let q : P.obj j ⟶ X := (Projective.π (L.obj X)).app j ≫ Sigma.desc (fun _ => 𝟙 X)
    have : Epi q := by
      have h1 : Epi (Sigma.desc (fun _ : j ⟶ j => 𝟙 X)) :=
        epi_of_epi_fac (f := Sigma.ι (fun _ : j ⟶ j => X) (𝟙 j)) (h := 𝟙 X) (by simp)
      refine @epi_comp _ _ _ _ _ _ ?_ _ ?_
      · infer_instance
      · exact h1
    exact ⟨⟨P.obj j, q⟩⟩

instance projSigma {ι : Type w} (F : ι → J ⥤ D) [∀ i, Projective (F i)] : Projective (∐ F) where
  factors f e _ :=
    ⟨Sigma.desc fun i => Projective.factorThru (Sigma.ι F i ≫ f) e, by ext i; simp⟩

theorem enoughProj_F [EnoughProjectives D] : EnoughProjectives (J ⥤ D) where
  presentation F := by
    let L : J → D ⥤ J ⥤ D := fun j => evaluationLeftAdjoint D j
    have hL : ∀ j, (L j).PreservesProjectiveObjects := fun j =>
      Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
        (evaluationAdjunctionRight D j)
    let Q : J → J ⥤ D := fun j => (L j).obj (Projective.over (F.obj j))
    have hQ : ∀ j, Projective (Q j) := fun j => (L j).projective_obj _
    let φ : ∀ j, Q j ⟶ F := fun j =>
      ((evaluationAdjunctionRight D j).homEquiv _ _).symm (Projective.π (F.obj j))
    let ψ : ∐ Q ⟶ F := Sigma.desc φ
    have : Epi ψ := by
      rw [NatTrans.epi_iff_epi_app']
      intro k
      have h : ((evaluationAdjunctionRight D k).unit.app (Projective.over (F.obj k)) ≫
          (Sigma.ι Q k).app k) ≫ ψ.app k = Projective.π (F.obj k) := by
        rw [Category.assoc, ← NatTrans.comp_app, Sigma.ι_desc]
        have := ((evaluationAdjunctionRight D k).homEquiv _ _).apply_symm_apply
          (Projective.π (F.obj k))
        rw [Adjunction.homEquiv_unit] at this
        simpa [φ] using this
      exact epi_of_epi_fac h
    exact ⟨⟨∐ Q, ψ⟩⟩

end

end OMA.W222

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  intro J _ _ D _ _ _
  refine ⟨inferInstance, ⟨fun h => ?_, fun h => OMA.W222.enoughProj_F⟩⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact OMA.W222.enoughProj_D j
