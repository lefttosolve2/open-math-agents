import OMAStatements.S_mo_332874
import Mathlib

namespace OMA.B332874

open CategoryTheory Limits

/-- In a split coequalizer of additive maps (computed on underlying sets), the projection is
constant on cosets of the range of `f - g`. -/
theorem key {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] (f g : X →+ Y) (π : Y → Z)
    (r : Z → Y) (l : Y → X) (hc : ∀ a, π (f a) = π (g a)) (hr : ∀ z, π (r z) = z)
    (hg : ∀ y, g (l y) = y) (hf : ∀ y, f (l y) = r (π y)) (y : Y) (a : X) :
    π (y + (f a - g a)) = π y := by
  have L : ∀ b c : Y, π (b + c) = π (r (π b) + r (π c)) := by
    intro b c
    have h1 : b + c = g (l b + l c) := by rw [map_add, hg, hg]
    rw [h1, ← hc, map_add, hf, hf]
  have L2 : ∀ b c : Y, π (b + c) = π (b + r (π c)) := by
    intro b c
    rw [L, L b (r (π c)), hr]
  have e : y + (f a - g a) = (y - g a) + f a := by abel
  rw [e, L2, hc, ← L2]
  congr 1
  abel

theorem pres {A B : ModuleCat.{0} ℂ} (f g : A ⟶ B) [(forget (ModuleCat.{0} ℂ)).IsSplitPair f g] :
    PreservesColimit (parallelPair f g) (forget (ModuleCat.{0} ℂ)) := by
  obtain ⟨Z, π, ⟨sc⟩⟩ := (inferInstance : (forget (ModuleCat.{0} ℂ)).IsSplitPair f g).splittable
  set N : Submodule ℂ B := LinearMap.range (f.hom - g.hom) with hN
  let q : B ⟶ ModuleCat.of ℂ (B ⧸ N) := ModuleCat.ofHom N.mkQ
  have hq : f ≫ q = g ≫ q := by
    ext a
    simp only [q, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact ⟨a, rfl⟩
  have hcol : IsColimit (Cofork.ofπ q hq) := by
    refine Cofork.IsColimit.mk' _ fun s => ?_
    have hle : N ≤ LinearMap.ker s.π.hom := by
      rintro _ ⟨a, rfl⟩
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom s.condition) a
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
      simp [this]
    refine ⟨ModuleCat.ofHom (N.liftQ s.π.hom hle), ?_, ?_⟩
    · ext x
      simp [q]
    · intro m hm
      ext y
      induction y using Submodule.Quotient.induction_on with
      | H x =>
        have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hm) x
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, q] at this
        exact this
  -- elementwise facts about the split coequalizer in types
  let F : A →+ B := f.hom.toAddMonoidHom
  let Gm : A →+ B := g.hom.toAddMonoidHom
  let πf : B → Z := fun y => π y
  let rf : Z → B := fun z => sc.rightSection z
  let lf : B → A := fun y => sc.leftSection y
  have hc : ∀ a, πf (F a) = πf (Gm a) := fun a => by
    have := ConcreteCategory.congr_hom sc.condition a
    exact this
  have hr : ∀ z, πf (rf z) = z := fun z => by
    have := ConcreteCategory.congr_hom sc.rightSection_π z
    exact this
  have hg : ∀ y, Gm (lf y) = y := fun y => by
    have := ConcreteCategory.congr_hom sc.leftSection_bottom y
    exact this
  have hf : ∀ y, F (lf y) = rf (πf y) := fun y => by
    have := ConcreteCategory.congr_hom sc.leftSection_top y
    exact this
  have hcoset : ∀ x y : B, x - y ∈ N → πf x = πf y := by
    rintro x y ⟨a, ha⟩
    have : x = y + (F a - Gm a) := by
      simp only [F, Gm, LinearMap.toAddMonoidHom_coe]
      rw [← LinearMap.sub_apply, ha]
      abel
    rw [this]
    exact key F Gm πf rf lf hc hr hg hf y a
  have hcol' : IsColimit ((forget (ModuleCat.{0} ℂ)).mapCocone (Cofork.ofπ q hq)) := by
    refine (isColimitMapCoconeCoforkEquiv _ hq).symm ?_
    refine Cofork.IsColimit.mk' _ fun s => ?_
    have hsur : Function.Surjective (N.mkQ) := Submodule.mkQ_surjective N
    have hs : ∀ a, s.π (F a) = s.π (Gm a) := fun a => by
      have := ConcreteCategory.congr_hom s.condition a
      exact this
    have hsr : ∀ x : B, s.π x = s.π (rf (πf x)) := fun x => by
      rw [← hf, hs, hg]
    have hconst : ∀ x y : B, x - y ∈ N → s.π x = s.π y := by
      intro x y h
      rw [hsr x, hsr y, hcoset x y h]
    refine ⟨TypeCat.ofHom (fun y => s.π (Function.surjInv hsur y)), ?_, ?_⟩
    · ext x
      simp only [Cofork.π_ofπ]
      apply hconst
      rw [← Submodule.Quotient.eq]
      exact Function.surjInv_eq hsur _
    · intro m hm
      ext y
      obtain ⟨x, rfl⟩ := hsur y
      have h1 : m (N.mkQ x) = s.π x := by simpa [q] using ConcreteCategory.congr_hom hm x
      change m (N.mkQ x) = s.π (Function.surjInv hsur (N.mkQ x))
      rw [h1]
      symm
      apply hconst
      rw [← Submodule.Quotient.eq]
      exact Function.surjInv_eq hsur _
  exact preservesColimit_of_preserves_colimit_cocone hcol hcol'

end OMA.B332874

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_332874.main := by
  have : Monad.HasCoequalizerOfIsSplitPair (forget (ModuleCat.{0} ℂ)) :=
    ⟨fun _ _ _ => inferInstance⟩
  have : Monad.PreservesColimitOfIsSplitPair (forget (ModuleCat.{0} ℂ)) :=
    ⟨fun f g _ => OMA.B332874.pres f g⟩
  exact ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms (ModuleCat.adj ℂ)⟩
