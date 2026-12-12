import OMAStatements.S_mo_490123
import Mathlib

-- Problem: mo-490123
-- Upstream: https://mathoverflow.net/questions/490123
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_490123

open CategoryTheory CategoryTheory.Functor Limits Opposite

universe u v

variable {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
  [J.Subcanonical]

theorem covering_of_pushout (s : Square C) (h : (s.map J.yoneda).IsPushout) :
    Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  let S := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
  let F : Sheaf J (Type (max u v)) :=
    ⟨(Functor.closedSieves J).toFunctor,
      (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)⟩
  let x : F.obj.obj (op s.X₄) := ⟨J.close S, J.close_isClosed S⟩
  let y : F.obj.obj (op s.X₄) := ⟨(⊤ : Sieve s.X₄), by intro Y f hf; trivial⟩
  have restrict {Y : C} (f : Y ⟶ s.X₄) (hf : S f) :
      J.yoneda.map f ≫ J.yonedaEquiv.symm x =
        J.yoneda.map f ≫ J.yonedaEquiv.symm y := by
    apply J.yonedaEquiv.injective
    rw [← J.yonedaEquiv_naturality, ← J.yonedaEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (J.close S).pullback f = (⊤ : Sieve s.X₄).pullback f
    rw [← J.pullback_close, S.pullback_eq_top_of_mem hf, Sieve.pullback_top,
      J.close_eq_top_iff_mem]
    exact J.top_mem Y
  have e : J.yonedaEquiv.symm x = J.yonedaEquiv.symm y :=
    CategoryTheory.IsPushout.hom_ext h
      (restrict s.f₂₄ (Sieve.ofArrows_mk _ _ WalkingPair.left))
      (restrict s.f₃₄ (Sieve.ofArrows_mk _ _ WalkingPair.right))
  exact (J.close_eq_top_iff_mem S).mp
    (congrArg Subtype.val (J.yonedaEquiv.symm.injective e))

theorem pushout_of_covering (s : Square C) [Mono s.f₂₄] [Mono s.f₃₄]
    (hp : s.IsPullback) (hc : Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄) :
    (s.map J.yoneda).IsPushout := by
  let T := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback (J := J) s hp hc
  let e : CategoryTheory.yoneda ⋙ presheafToSheaf J (Type (max u v)) ≅ J.yoneda :=
    (isoWhiskerRight J.yonedaCompSheafToPresheaf.symm _) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft J.yoneda (asIso (sheafificationAdjunction J _).counit) ≪≫
      J.yoneda.rightUnitor
  have h : (s.map (CategoryTheory.yoneda ⋙ presheafToSheaf J (Type (max u v)))).IsPushout :=
    T.isPushout
  exact h.of_iso ((Square.mapFunctor.mapIso e).app s)

end OMA.Aux_mo_490123

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_490123.main := by
  intro C _ J _ s _ _
  constructor
  · intro h
    have hm₁ : Mono (J.yoneda.map s.f₁₂) := inferInstance
    have hm₂ : Mono (J.yoneda.map s.f₁₃) := inferInstance
    have h' : CategoryTheory.IsPushout (J.yoneda.map s.f₁₂) (J.yoneda.map s.f₁₃)
        (J.yoneda.map s.f₂₄) (J.yoneda.map s.f₃₄) := h
    have hm₃ : Mono (J.yoneda.map s.f₂₄) := Adhesive.mono_of_isPushout_of_mono_right h'
    have hm₄ : Mono (J.yoneda.map s.f₃₄) := Adhesive.mono_of_isPushout_of_mono_left h'
    have hp : (s.map J.yoneda).IsPullback := by
      change CategoryTheory.IsPullback (J.yoneda.map s.f₁₂) (J.yoneda.map s.f₁₃)
        (J.yoneda.map s.f₂₄) (J.yoneda.map s.f₃₄)
      exact Adhesive.isPullback_of_isPushout_of_mono_left h'
    exact ⟨J.yoneda.mono_of_mono_map hm₃, J.yoneda.mono_of_mono_map hm₄,
      Square.IsPullback.of_map (sq := s) J.yoneda hp,
      OMA.Aux_mo_490123.covering_of_pushout J s h⟩
  · rintro ⟨hm₁, hm₂, hp, hc⟩
    exact OMA.Aux_mo_490123.pushout_of_covering J s hp hc
