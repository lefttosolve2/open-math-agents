import OMAStatements.S_mo_289167
open scoped BigOperators
universe u
open CategoryTheory
open OMA.S_mo_289167
namespace OMAAux_S_mo_289167
def Ind (R : Type u) := R
instance (R : Type u) [Ring R] : AddCommGroup (Ind R) := inferInstanceAs (AddCommGroup R)
instance (R : Type u) [Ring R] : Module R (Ind R) := inferInstanceAs (Module R R)
instance (R : Type u) : TopologicalSpace (Ind R) := ⊤
instance (R : Type u) [Ring R] : IsTopologicalAddGroup (Ind R) where
  continuous_add := continuous_top
  continuous_neg := continuous_top
instance (R : Type u) [Ring R] [TopologicalSpace R] : ContinuousSMul R (Ind R) where
  continuous_smul := continuous_top
theorem main_aux :
    ∀ (R : Type u) [Ring R] [Nontrivial R] [TopologicalSpace R] [DiscreteTopology R],
      ¬ Nonempty (TopModuleCat.{u} R ≌ ModuleCat.{u} R)  := by
  intro R _ _ _ _ ⟨e⟩
  let A : TopModuleCat.{u} R := TopModuleCat.of R R
  let B : TopModuleCat.{u} R := TopModuleCat.of R (Ind R)
  let i : R →ₗ[R] Ind R :=
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f : A ⟶ B := TopModuleCat.ofHom (⟨i, continuous_top⟩ : R →L[R] Ind R)
  have hm : Mono f := by
    constructor
    intro Z g h w
    ext z
    exact congrArg (fun k : Z ⟶ B => k.hom z) w
  have he : Epi f := by
    constructor
    intro Z g h w
    ext z
    exact congrArg (fun k : A ⟶ Z => k.hom (z : R)) w
  have : IsIso (e.functor.map f) := isIso_of_mono_of_epi _
  have : IsIso f := isIso_of_reflects_iso f e.functor
  let g : B ⟶ A := inv f
  have gf : ∀ x : R, g.hom (f.hom x) = x := fun x =>
    congrArg (fun k : A ⟶ A => k.hom x) (IsIso.hom_inv_id f)
  have hopen : @IsOpen (Ind R) ⊤ ((fun y : Ind R => g.hom y) ⁻¹' {(0 : R)}) :=
    (isOpen_discrete ({0} : Set R)).preimage g.hom.continuous
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h | h
  · have : (0 : Ind R) ∈ (fun y : Ind R => g.hom y) ⁻¹' {(0 : R)} := map_zero g.hom
    rw [h] at this
    exact this
  · have h1 : f.hom (1 : R) ∈ (fun y : Ind R => g.hom y) ⁻¹' {(0 : R)} := by
      rw [h]; trivial
    exact one_ne_zero ((gf 1).symm.trans h1)
end OMAAux_S_mo_289167

theorem OMA.solution : type_of% @OMA.S_mo_289167.main := by exact @OMAAux_S_mo_289167.main_aux
