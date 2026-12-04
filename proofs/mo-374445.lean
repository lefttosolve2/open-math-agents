import OMAStatements.S_mo_374445
import Mathlib
open CategoryTheory CategoryTheory.Limits

private abbrev C := FGModuleCat.{0} (ZMod 2)

private lemma finiteHom (X Y : C) : Finite (X ⟶ Y) := by
  haveI : Finite X := Module.finite_of_finite (ZMod 2)
  haveI : Finite Y := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective (fun f : X ⟶ Y => (fun x : X => f.hom x)) (by intro f g h; ext x; exact congrFun h x)

universe u v

private lemma notMod : ¬ OMA.S_mo_374445.IsModuleCategory.{u,v} C := by
  rintro ⟨R,_,⟨e⟩⟩
  let A := FGModuleCat.of (ZMod 2) (ZMod 2)
  let M := e.functor.obj A
  have h : Nontrivial M := by
    by_contra! hs
    have he : e.functor.map (𝟙 A) = e.functor.map 0 := by ext; apply Subsingleton.elim
    have hh := e.functor.map_injective he
    have := congrArg (fun f : A ⟶ A => f.hom (1 : ZMod 2)) hh
    exact one_ne_zero this
  let P := ModuleCat.of R (ℕ → M)
  haveI := finiteHom (e.inverse.obj P) (e.inverse.obj M)
  haveI : Finite (P ⟶ M) := Finite.of_injective e.inverse.map e.inverse.map_injective
  have hi : Function.Injective (fun n : ℕ => ModuleCat.ofHom (LinearMap.proj n : (ℕ → M) →ₗ[R] M)) := by
    intro i j hij
    by_contra hn
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    have hh := congrArg (fun f : P ⟶ M => f.hom (Function.update (fun _ => 0) i x)) hij
    change Function.update (fun _ : ℕ => (0 : M)) i x i = Function.update (fun _ : ℕ => (0 : M)) i x j at hh
    simpa [Function.update, hn, Ne.symm hn, hx] using hh
  haveI := Finite.of_injective _ hi
  exact not_finite ℕ

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := by
  let D := Discrete Bool ⥤ C
  let F : C ⥤ D := Functor.const _
  refine ⟨C,D,inferInstance,inferInstance,inferInstance,inferInstance,F,?_,?_,⟨_,⟨colimConstAdj⟩⟩,⟨_,⟨constLimAdj⟩⟩,fun h => notMod h.1⟩
  · constructor
    intro X Y f g h
    exact NatTrans.congr_app h ⟨true⟩
  · intro hf
    let A := FGModuleCat.of (ZMod 2) (ZMod 2)
    let t : F.obj A ⟶ F.obj A := Discrete.natTrans (fun i => if i.as then 𝟙 A else 0)
    obtain ⟨f,h⟩ := F.map_surjective t
    have h₁ : f = 𝟙 A := NatTrans.congr_app h ⟨true⟩
    have h₂ : f = 0 := NatTrans.congr_app h ⟨false⟩
    exact one_ne_zero (congrArg (fun f : A ⟶ A => f.hom (1 : ZMod 2)) (h₁.symm.trans h₂))
