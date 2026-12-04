import OMAStatements.S_mo_363130
import Mathlib

namespace OMA.X_mo_363130

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_363130

variable {K : Type} [Field K] {J : Type} [SmallCategory J]

lemma limit_ext (F : J ⥤ ModuleCat.{0} K) (c : Cone F) (hc : IsLimit c) (x : c.pt)
    (h : ∀ j, (c.π.app j).hom x = 0) : x = 0 := by
  have e : ModuleCat.ofHom (LinearMap.toSpanSingleton K c.pt x) =
      (0 : ModuleCat.of K K ⟶ c.pt) := by
    apply hc.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp [h j]
  have := congrArg (fun f : ModuleCat.of K K ⟶ c.pt => f.hom (1 : K)) e
  simpa using this

lemma dual_ext {V : Type} [AddCommGroup V] [Module K V] (a b : V)
    (h : ∀ g : Module.Dual K V, g a = g b) : a = b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro g
  rw [map_sub, h, sub_self]

theorem core (F : J ⥤ ModuleCat.{0} K) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j, FiniteDimensional K (F.obj j)) (hP : FiniteDimensional K c.pt) :
    Nonempty (IsColimit ((linearDual K).mapCocone c.op)) := by
  let G := F.op ⋙ linearDual K
  let t := (linearDual K).mapCocone c.op
  let φ : (colimit G : ModuleCat.{0} K) →ₗ[K] Module.Dual K c.pt := (colimit.desc G t).hom
  have hφ : ∀ j (g : Module.Dual K (F.obj j)),
      φ ((colimit.ι G (op j)).hom g) = (c.π.app j).hom.dualMap g := by
    intro j g
    have := colimit.ι_desc t (op j)
    exact congrArg (fun f => f.hom g) this
  have surj : Function.Surjective φ := by
    by_contra hs
    have hlt : LinearMap.range φ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hs (LinearMap.range_eq_top.mp h)
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    set x := (Module.evalEquiv K c.pt).symm f with hx
    have hfx : ∀ u : Module.Dual K c.pt, f u = u x := by
      intro u
      have : Module.evalEquiv K c.pt x = f := by simp [hx]
      rw [← this, Module.evalEquiv_apply, Module.Dual.eval_apply]
    have hπ : ∀ j, (c.π.app j).hom x = 0 := by
      intro j
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro g
      have h1 : f (φ ((colimit.ι G (op j)).hom g)) = 0 :=
        hfk (LinearMap.mem_range_self φ _)
      rw [hφ, hfx] at h1
      simpa using h1
    have hx0 : x = 0 := limit_ext F c hc x hπ
    apply hf0
    apply LinearMap.ext
    intro u
    rw [hfx, hx0]
    simp
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    by_contra hne
    have : ¬ ∀ ψ : Module.Dual K (colimit G : ModuleCat.{0} K), ψ ξ = 0 := by
      rw [Module.forall_dual_apply_eq_zero_iff K]; exact hne
    push Not at this
    obtain ⟨ψ, hψ⟩ := this
    let xs : ∀ j, F.obj j := fun j =>
      (Module.evalEquiv K (F.obj j)).symm (ψ ∘ₗ (colimit.ι G (op j)).hom)
    have hxs : ∀ j (g : Module.Dual K (F.obj j)), g (xs j) = ψ ((colimit.ι G (op j)).hom g) := by
      intro j g
      have : Module.evalEquiv K (F.obj j) (xs j) = ψ ∘ₗ (colimit.ι G (op j)).hom := by
        simp [xs]
      have := congrArg (fun h => h g) this
      simpa [Module.evalEquiv_apply, Module.Dual.eval_apply] using this
    have hnat : ∀ (j j' : J) (f : j ⟶ j'), (F.map f).hom (xs j) = xs j' := by
      intro j j' f
      apply dual_ext (K := K)
      intro g
      have h2 : g ((F.map f).hom (xs j)) = ((F.map f).hom.dualMap g) (xs j) := rfl
      rw [h2, hxs, hxs]
      have hw := colimit.w G f.op
      have h3 : ψ ((G.map f.op ≫ colimit.ι G (op j)).hom g) =
          ψ ((colimit.ι G (op j')).hom g) := by rw [hw]
      rw [← h3]
      rfl
    let s : Cone F :=
      { pt := ModuleCat.of K K
        π :=
          { app := fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton K (F.obj j) (xs j))
            naturality := by
              intro j j' f
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro a
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
                Function.comp_apply, LinearMap.toSpanSingleton_apply, map_smul]
              rw [hnat] } }
    set x := (hc.lift s).hom (1 : K) with hx
    have hπx : ∀ j, (c.π.app j).hom x = xs j := by
      intro j
      have := congrArg (fun f => f.hom (1 : K)) (hc.fac s j)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
      rw [hx, this]
      simp [s]
    have key : ModuleCat.ofHom ψ =
        (colimit.desc G t ≫ ModuleCat.ofHom (Module.Dual.eval K c.pt x) :
          (colimit G : ModuleCat.{0} K) ⟶ ModuleCat.of K K) := by
      apply colimit.hom_ext
      intro j
      induction j using Opposite.rec with
      | op j =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      rw [colimit.ι_desc_assoc]
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Module.Dual.eval_apply]
      rw [← hxs, ← hπx]
      rfl
    apply hψ
    have := congrArg (fun f => f.hom ξ) key
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, Module.Dual.eval_apply] at this
    rw [this]
    change (φ ξ) x = 0
    rw [hξ]
    simp
  let e := LinearEquiv.ofBijective φ ⟨inj, surj⟩
  haveI : IsIso ((colimit.isColimit G).desc t) := by
    have : (colimit.isColimit G).desc t = e.toModuleIso.hom := by
      apply ModuleCat.hom_ext; rfl
    rw [this]; infer_instance
  exact ⟨IsColimit.ofPointIso (colimit.isColimit G)⟩

end OMA.X_mo_363130

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hL ⟨hLim⟩
  refine ⟨HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)⟩
  exact (OMA.X_mo_363130.core (D ⋙ HomologicalComplex.eval _ c n)
    ((HomologicalComplex.eval _ c n).mapCone L)
    (isLimitOfPreserves (HomologicalComplex.eval _ c n) hLim) (fun j => hD j n) (hL n)).some
