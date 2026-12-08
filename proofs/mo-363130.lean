import OMAStatements.S_mo_363130
import Mathlib


namespace X363

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_363130

theorem core {K J : Type} [Field K] [SmallCategory J] (G : J ⥤ ModuleCat.{0} K) (C : Cone G)
    (hC : IsLimit C) (hG : ∀ j, FiniteDimensional K (G.obj j)) (hV : FiniteDimensional K C.pt) :
    Nonempty (IsColimit ((linearDual K).mapCocone C.op)) := by
  set F := G.op ⋙ linearDual K with hF
  set t := (linearDual K).mapCocone C.op with htdef
  let W := colimit F
  let g : W ⟶ t.pt := colimit.desc F t
  let gg : W →ₗ[K] Module.Dual K C.pt := g.hom
  have hg : ∀ (j : J) (ψ : Module.Dual K (G.obj j)),
      gg ((colimit.ι F (op j)).hom ψ) = ψ.comp (C.π.app j).hom := fun j ψ =>
    congrArg (fun f => f.hom ψ) (colimit.ι_desc t (op j))
  have hw : ∀ {j j' : J} (f : j ⟶ j') (ψ : Module.Dual K (G.obj j')),
      (colimit.ι F (op j)).hom (ψ.comp (G.map f).hom) = (colimit.ι F (op j')).hom ψ :=
    fun f ψ => congrArg (fun f => f.hom ψ) (colimit.w F f.op)
  have inj : Function.Injective gg := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    rw [← Module.forall_dual_apply_eq_zero_iff K w]
    intro lam
    let x : ∀ j : J, G.obj j := fun j =>
      (Module.evalEquiv K (G.obj j)).symm (lam.comp (colimit.ι F (op j)).hom)
    have hx : ∀ j (ψ : Module.Dual K (G.obj j)), ψ (x j) = lam ((colimit.ι F (op j)).hom ψ) :=
      fun j ψ => congrArg (fun f => f ψ)
        ((Module.evalEquiv K (G.obj j)).apply_symm_apply (lam.comp (colimit.ι F (op j)).hom))
    have hxn : ∀ {j j' : J} (f : j ⟶ j'), (G.map f).hom (x j) = x j' := by
      intro j j' f
      apply (Module.evalEquiv K (G.obj j')).injective
      apply LinearMap.ext
      intro ψ
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
      rw [hx, ← hw f ψ, ← hx]
      rfl
    let s : Cone G :=
      { pt := ModuleCat.of K K
        π := { app := fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton K (G.obj j) (x j))
               naturality := by
                 intro j j' f
                 apply ModuleCat.hom_ext
                 apply LinearMap.ext_ring
                 simp [hxn f] } }
    let v : C.pt := (hC.lift s).hom 1
    have hv : ∀ j, (C.π.app j).hom v = x j := fun j =>
      (congrArg (fun f => f.hom (1 : K)) (hC.fac s j)).trans (by simp [s])
    have key : ModuleCat.ofHom lam = ModuleCat.ofHom ((Module.Dual.eval K C.pt v).comp gg) := by
      apply colimit.hom_ext
      intro j
      induction j using Opposite.rec with | op j => ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro ψ
      have e1 := hg j ψ
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        Module.Dual.eval_apply]
      rw [e1, LinearMap.comp_apply, hv, hx]
    have := congrArg (fun f => f.hom w) key
    simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply] at this
    rw [this, hw0]
    rfl
  have surj : Function.Surjective gg := by
    rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro L hL
    obtain ⟨v, rfl⟩ := (Module.evalEquiv K C.pt).surjective L
    have hπ : ∀ j, (C.π.app j).hom v = 0 := by
      intro j
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro ψ
      have := congrArg (fun f => f ((colimit.ι F (op j)).hom ψ)) hL
      simp only [LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
        LinearMap.zero_apply] at this
      rw [hg] at this
      exact this
    have := hC.hom_ext (f := ModuleCat.ofHom (LinearMap.toSpanSingleton K C.pt v))
      (f' := ModuleCat.ofHom (0 : K →ₗ[K] C.pt)) (by
        intro j
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp [hπ j])
    have := congrArg (fun f => f.hom (1 : K)) this
    simp [show v = 0 by simpa using this]
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr ⟨inj, surj⟩
  exact ⟨IsColimit.ofIsoColimit (colimit.isColimit F)
    (Cocone.ext (asIso g) (fun j => colimit.ι_desc t j))⟩


end X363

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hL ⟨hLim⟩
  refine ⟨HomologicalComplex.isColimitOfEval _ _ fun n => ?_⟩
  exact (X363.core (D ⋙ HomologicalComplex.eval _ c n)
    ((HomologicalComplex.eval _ c n).mapCone L) (isLimitOfPreserves _ hLim) (fun j => hD j n)
    (hL n)).some

