import OMAStatements.S_mo_331379
import Mathlib
open AlgebraicGeometry TopologicalSpace PrimeSpectrum OMA.S_mo_331379

theorem OMA.solution : type_of% @OMA.S_mo_331379.main := by
  intro R _ _ h U
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp U.isOpen.isClosed_compl
  obtain ⟨f, hf⟩ := h I
  have hu : U = basicOpen f := by
    ext p
    have he := congrArg (fun s : Set (PrimeSpectrum R) => p ∈ s) hI
    rw [← zeroLocus_radical I, hf, zeroLocus_radical, zeroLocus_span] at he
    simpa [mem_zeroLocus, mem_basicOpen] using not_congr (eq_iff_iff.mp he)
  subst U
  let A := (Spec.structureSheaf R).1.obj (.op (basicOpen f))
  letI : Algebra R A := (StructureSheaf.toOpen R (basicOpen f)).hom.toAlgebra
  have heq : (StructureSheaf.toOpen R (basicOpen f)).hom.toAlgebra = StructureSheaf.openAlgebra R (.op (basicOpen f)) := by
    apply Algebra.algebra_ext
    intro r
    rfl
  haveI hi : IsLocalization.Away f A := by
    change @IsLocalization.Away R _ f A _ (StructureSheaf.toOpen R (basicOpen f)).hom.toAlgebra
    rw [heq]
    exact StructureSheaf.IsLocalization.to_basicOpen R f
  apply IsLocalization.of_le (M := Submonoid.powers f)
  · exact Submonoid.powers_le.mpr (fun p hp => hp)
  · intro x hx
    have hh : basicOpen f ≤ basicOpen x := fun p hp => hx p hp
    obtain ⟨n, hn⟩ := (basicOpen_le_basicOpen_iff f x).mp hh
    have hd := Ideal.mem_span_singleton.mp hn
    apply isUnit_of_dvd_unit (map_dvd (algebraMap R A) hd)
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
