import OMAStatements.S_mo_331904
import Mathlib

-- Problem: mo-331904
-- Upstream: https://mathoverflow.net/questions/331904
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits
universe u v w


namespace OMA.Aux_mo_331904

universe u' v' w'

theorem classification {C : Type v'} [Category.{u'} C] [Preadditive C]
    {D : Type w'} [Category.{u'} D] (F : C ⥤ D) [F.Faithful]
    {I : Type u'} (r : I → D)
    (representatives : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) :
    OMA.S_mo_331904.Classification C := by
  classical
  have allZero (coproducts : HasCoproducts.{u'} C) (X : C) : IsZero X := by
    let B : Type u' := Σ i : I, r i ⟶ F.obj X
    let A : B → C := fun _ => X
    obtain ⟨i, ⟨e⟩⟩ := representatives (∐ A)
    let encode (f : (∐ A) ⟶ X) : B := ⟨i, e.hom ≫ F.map f⟩
    have encode_injective : Function.Injective encode := by
      intro f g h
      apply F.map_injective
      apply (cancel_epi e.hom).mp
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    apply (IsZero.iff_id_eq_zero X).2
    by_contra different
    let indicator (s : Set B) (b : B) : X ⟶ X := if b ∈ s then 𝟙 X else 0
    have desc_injective : Function.Injective (fun s : Set B => Sigma.desc (f := A) (indicator s)) := by
      intro s t h
      ext b
      have hb := congrArg (fun f : (∐ A) ⟶ X => Sigma.ι A b ≫ f) h
      simp only [Sigma.ι_desc] at hb
      by_cases hs : b ∈ s <;> by_cases ht : b ∈ t <;>
        simp_all [indicator, Ne.symm different]
    exact Function.cantor_injective _ (encode_injective.comp desc_injective)
  change (HasCoproducts.{u'} C ↔ _) ∧ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro coproducts
    exact ⟨⟨∐ (fun i : PEmpty.{u'+1} => PEmpty.elim i : PEmpty.{u'+1} → C)⟩, allZero coproducts⟩
  · rintro ⟨⟨X⟩, zeroObjects⟩
    apply hasCoproducts_of_colimit_cofans (fun A => Cofan.mk X (fun _ => 0))
    intro J A
    exact Cofan.IsColimit.mk _ (fun _ => 0)
      (fun t j => (zeroObjects (A j)).eq_of_src _ _)
      (fun t f _ => (zeroObjects X).eq_of_src _ _)
  · intro coproducts
    refine ⟨?_, ?_⟩
    · intro X J A s _
      have (j : J) : Subsingleton (X ⟶ A j) :=
        ⟨(allZero coproducts X).eq_of_src⟩
      constructor
      · intro p q _
        ext j
        exact Subsingleton.elim _ _
      · intro f
        exact ⟨0, (allZero coproducts X).eq_of_src _ _⟩
    · intro G P _ closed
      apply Set.eq_univ_of_forall
      intro X
      let A : PEmpty.{u'+1} → C := fun i => PEmpty.elim i
      let s : Cofan A := Cofan.mk X (fun _ => 0)
      have hs : IsColimit s :=
        Cofan.IsColimit.mk s (fun _ => 0) (fun _ i => PEmpty.elim i)
          (fun _ _ _ => (allZero coproducts X).eq_of_src _ _)
      exact closed _ A s hs (fun i => PEmpty.elim i)

end OMA.Aux_mo_331904

theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  constructor
  · intro I r representatives
    exact OMA.Aux_mo_331904.classification F r representatives
  · intro R _ Q finiteRepresentatives
    let I := Σ n : ℕ, Submodule R (Fin n → R)
    let r (i : I) := Q.obj (ModuleCat.of R ((Fin i.1 → R) ⧸ i.2))
    apply OMA.Aux_mo_331904.classification F r
    intro X
    obtain ⟨M, hM, ⟨e⟩⟩ := finiteRepresentatives X
    let _ : Module.Finite R M := hM
    obtain ⟨n, S, ⟨f⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
    have moduleIso : ModuleCat.of R ((Fin n → R) ⧸ S) ≅ M := f.toModuleIso
    exact ⟨⟨n, S⟩, ⟨Q.mapIso moduleIso ≪≫ e⟩⟩
