import OMAStatements.S_mo_148836
import Mathlib

/-!
The Yoneda functor `j : C ⥤ C̄` is fully faithful and every object of `C̄` is a retract of some
`j c`, so it induces an equivalence `Karoubi Cᵒᵖ ≌ Karoubi C̄ᵒᵖ`; combine with
`Idempotents.karoubiUniversal` (`Type u` is idempotent complete). Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_148836

open CategoryTheory CategoryTheory.Idempotents Opposite

universe u

instance typeIdemComplete : IsIdempotentComplete (Type u) :=
  (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr fun _ _ _ => inferInstance

section General

variable {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) [G.Full] [G.Faithful]

lemma ext_faithful : ((functorExtension₂ A B).obj G).Faithful where
  map_injective {P Q} f g h := by
    apply Karoubi.hom_ext
    have h' : G.map f.f = G.map g.f := congrArg Karoubi.Hom.f h
    exact G.map_injective h'

lemma ext_full : ((functorExtension₂ A B).obj G).Full where
  map_surjective {P Q} g := by
    let g' : G.obj P.X ⟶ G.obj Q.X := g.f
    have hcomm : G.map P.p ≫ g' ≫ G.map Q.p = g' := g.comm
    have hf₀ : G.map (G.preimage g') = g' := G.map_preimage g'
    refine ⟨⟨G.preimage g', ?_⟩, ?_⟩
    · apply G.map_injective
      rw [Functor.map_comp, Functor.map_comp, hf₀]
      exact hcomm
    · apply Karoubi.hom_ext
      exact hf₀

lemma ext_essSurj (hret : ∀ Y : B, ∃ X : A, Nonempty (Retract Y (G.obj X))) :
    ((functorExtension₂ A B).obj G).EssSurj where
  mem_essImage Q := by
    obtain ⟨X, ⟨R⟩⟩ := hret Q.X
    let e : G.obj X ⟶ G.obj X := R.r ≫ Q.p ≫ R.i
    have he : e ≫ e = e := by
      simp only [e, Category.assoc, Retract.retract_assoc, Karoubi.idem_assoc]
    let p₀ : X ⟶ X := G.preimage e
    have hp₀e : G.map p₀ = e := G.map_preimage e
    have hp₀ : p₀ ≫ p₀ = p₀ := by
      apply G.map_injective
      rw [Functor.map_comp, hp₀e, he]
    let P : Karoubi A := ⟨X, p₀, hp₀⟩
    refine ⟨P, ⟨?_⟩⟩
    refine
      { hom := ⟨R.r ≫ Q.p, ?_⟩
        inv := ⟨Q.p ≫ R.i, ?_⟩
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · show G.map p₀ ≫ (R.r ≫ Q.p) ≫ Q.p = R.r ≫ Q.p
      rw [hp₀e]
      simp only [e, Category.assoc, Retract.retract_assoc, Karoubi.idem, Karoubi.idem_assoc]
    · show Q.p ≫ (Q.p ≫ R.i) ≫ G.map p₀ = Q.p ≫ R.i
      rw [hp₀e]
      simp only [e, Category.assoc, Retract.retract_assoc, Karoubi.idem, Karoubi.idem_assoc]
    · apply Karoubi.hom_ext
      show (R.r ≫ Q.p) ≫ (Q.p ≫ R.i) = G.map p₀
      rw [hp₀e]
      simp only [e, Category.assoc, Karoubi.idem_assoc]
    · apply Karoubi.hom_ext
      show (Q.p ≫ R.i) ≫ (R.r ≫ Q.p) = Q.p
      simp only [Category.assoc, Retract.retract_assoc, Karoubi.idem]

end General

variable (C : Type u) [SmallCategory C]

/-- The Yoneda embedding into the Karoubi envelope of the statement. -/
noncomputable def j : C ⥤ OMA.S_mo_148836.KaroubiEnvelope C :=
  ObjectProperty.lift (fun P : Cᵒᵖ ⥤ Type u => ∃ c : C, Nonempty (Retract P (yoneda.obj c)))
    yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)

instance : (j C).Full := by unfold j; infer_instance
instance : (j C).Faithful := by unfold j; infer_instance

lemma hret : ∀ Y : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ, ∃ X : Cᵒᵖ,
    Nonempty (Retract Y ((j C).op.obj X)) := by
  intro Y
  obtain ⟨c, ⟨R⟩⟩ := Y.unop.property
  refine ⟨op c, ⟨?_⟩⟩
  let R' : Retract Y.unop ((j C).obj c) :=
    { i := ObjectProperty.homMk R.i
      r := ObjectProperty.homMk R.r
      retract := by
        apply ObjectProperty.hom_ext
        exact R.retract }
  exact R'.op

end OMA.P_mo_148836

open CategoryTheory CategoryTheory.Idempotents OMA.P_mo_148836 in
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  have := ext_full (j C).op
  have := ext_faithful (j C).op
  have := ext_essSurj (j C).op (hret C)
  have : ((functorExtension₂ _ _).obj (j C).op).IsEquivalence := { }
  exact ⟨(karoubiUniversal _ _).trans ((Equivalence.congrLeft
    ((functorExtension₂ _ _).obj (j C).op).asEquivalence.symm).trans (karoubiUniversal _ _).symm)⟩
