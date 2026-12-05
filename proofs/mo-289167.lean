import OMAStatements.S_mo_289167

namespace MO289167
open CategoryTheory
universe u

theorem sol :
    ∀ (R : Type u) [Ring R] [Nontrivial R] [TopologicalSpace R] [DiscreteTopology R],
      ¬ Nonempty (TopModuleCat.{u} R ≌ ModuleCat.{u} R) := by
  intro R _ _ _ _ ⟨e⟩
  let X : TopModuleCat.{u} R := TopModuleCat.of R R
  let f : X ⟶ (TopModuleCat.indiscrete R).obj ((forget₂ (TopModuleCat R) (ModuleCat R)).obj X) :=
    (TopModuleCat.indiscreteAdj R).unit.app X
  have hf : ∀ x, f.hom x = x := fun x => rfl
  have hmono : Mono f := ConcreteCategory.mono_of_injective f (fun a b h => h)
  have hepi : Epi f := ConcreteCategory.epi_of_surjective f (fun a => ⟨a, hf a⟩)
  have : IsIso (e.functor.map f) := isIso_of_mono_of_epi _
  have : IsIso f := isIso_of_reflects_iso f e.functor
  have hc : Continuous (inv f).hom := (inv f).hom.continuous
  have hinv : ∀ x, (inv f).hom x = x := by
    intro x
    have := congrArg (fun g => g.hom x) (IsIso.inv_hom_id f)
    exact this
  have hopen : IsOpen ((inv f).hom ⁻¹' {(0 : R)}) := hc.isOpen_preimage _ (isOpen_discrete _)
  have hpre : (inv f).hom ⁻¹' {(0 : R)} = {(0 : R)} := by
    ext x; simp only [Set.mem_preimage, hinv]; rfl
  rw [hpre] at hopen
  rcases (TopologicalSpace.isOpen_top_iff _).1 hopen with h | h
  · exact (Set.singleton_ne_empty _) h
  · have h1 := Set.eq_univ_iff_forall.1 h (1 : R)
    exact (one_ne_zero : (1 : R) ≠ 0) (Set.mem_singleton_iff.1 h1)
end MO289167

theorem OMA.solution : type_of% @OMA.S_mo_289167.main := MO289167.sol
