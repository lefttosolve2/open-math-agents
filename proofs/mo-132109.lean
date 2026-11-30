import OMAStatements.S_mo_132109
import Mathlib

namespace OMA.P_mo_132109
open CategoryTheory Limits

theorem presHom {A : Type} [Category.{0} A] [Abelian A] (P : A) [hP : Projective P] :
    (preadditiveCoyoneda.obj (Opposite.op P)).PreservesHomology := by
  have := (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).mp hP
  apply Functor.preservesHomology_of_preservesEpis_and_kernels

theorem iso_of {A : Type} [Category.{0} A] [Abelian A] [EnoughProjectives A] {B C : A}
    (g : B ⟶ C) (h : ∀ P : A, Projective P → Function.Bijective (fun x : P ⟶ B => x ≫ g)) :
    IsIso g := by
  have he : Epi g := by
    obtain ⟨s, hs⟩ := (h _ inferInstance).2 (Projective.π C)
    exact epi_of_epi_fac hs
  have hm : Mono g := by
    have h1 : (Projective.π (kernel g) ≫ kernel.ι g) = 0 := by
      apply (h _ inferInstance).1
      simp
    have h2 : kernel.ι g = 0 := by
      rw [← cancel_epi (Projective.π (kernel g))]
      simpa using h1
    exact Preadditive.mono_of_kernel_zero h2
  exact isIso_of_mono_of_epi g

end OMA.P_mo_132109

open CategoryTheory Limits OMA.P_mo_132109 in
theorem OMA.solution : type_of% @OMA.S_mo_132109.main := by
  intro A _ _ _ ι c X Y f
  constructor
  · intro hf P hP
    have := presHom P
    infer_instance
  · intro h
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff]
    let γ : ShortComplex.LeftHomologyMapData ((HomologicalComplex.shortComplexFunctor A c i).map f)
      (ShortComplex.leftHomologyData _) (ShortComplex.leftHomologyData _) := default
    rw [γ.quasiIso_iff]
    apply iso_of
    intro P hP
    have := presHom P
    have hq := (quasiIso_iff _).mp (h P hP) i
    rw [quasiIsoAt_iff] at hq
    change ShortComplex.QuasiIso ((preadditiveCoyoneda.obj (Opposite.op P)).mapShortComplex.map
      ((HomologicalComplex.shortComplexFunctor A c i).map f)) at hq
    rw [(γ.map _).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at hq
    have hb := (ConcreteCategory.isIso_iff_bijective _).mp hq
    exact hb
