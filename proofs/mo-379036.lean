import OMAStatements.S_mo_379036
import Mathlib

namespace OMA.X379036
open Polynomial

theorem hens : HenselianLocalRing (PadicInt 2) where
  toIsLocalRing := inferInstance
  is_henselian f _ a₀ h₁ h₂ := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h₁
    rw [PadicInt.isUnit_iff] at h₂
    have hn : ‖f.aeval a₀‖ < ‖f.derivative.aeval a₀‖ ^ 2 := by
      simp only [Polynomial.coe_aeval_eq_eval]
      rw [h₂]; simpa using h₁
    obtain ⟨z, hz, hza, -⟩ := hensels_lemma hn
    refine ⟨z, ?_, ?_⟩
    · simpa [Polynomial.coe_aeval_eq_eval] using hz
    · rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      simp only [Polynomial.coe_aeval_eq_eval] at hza
      rwa [h₂] at hza

noncomputable def ff : (PadicInt 2)[X] := 1 + C (2 : PadicInt 2) * X

theorem notUnit : ¬ IsUnit ff := by
  intro h
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit h
  have h1 := Polynomial.eq_C_of_natDegree_eq_zero h0
  have h2 := congrArg (fun q => Polynomial.coeff q 1) h1
  simp [ff, Polynomial.coeff_one, Polynomial.coeff_C] at h2

theorem two_mem : (2 : PadicInt 2) ∈ IsLocalRing.maximalIdeal (PadicInt 2) := by
  rw [IsLocalRing.mem_maximalIdeal]
  have : ((2 : ℕ) : PadicInt 2) ∈ nonunits (PadicInt 2) := PadicInt.p_nonunit
  simpa using this

end OMA.X379036

open OMA.X379036 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro h
  haveI := hens
  haveI : Algebra.FiniteType (PadicInt 2) (Localization.Away ff) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType (PadicInt 2) (PadicInt 2)[X])
      (inferInstance : Algebra.FiniteType (PadicInt 2)[X] (Localization.Away ff))
  set I : Ideal (PadicInt 2)[X] :=
    (IsLocalRing.maximalIdeal (PadicInt 2)).map (algebraMap (PadicInt 2) (PadicInt 2)[X])
  have hu : ∀ y : Submonoid.powers ff, IsUnit ((Ideal.Quotient.mk I) y) := by
    rintro ⟨y, n, rfl⟩
    have hf : Ideal.Quotient.mk I ff = 1 := by
      have hmem : C (2 : PadicInt 2) * X ∈ I := by
        apply I.mul_mem_right
        exact Ideal.mem_map_of_mem _ two_mem
      have : Ideal.Quotient.mk I (C (2 : PadicInt 2) * X) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hmem
      simp only [ff, map_add, map_one, this, add_zero]
    simp [hf]
  obtain ⟨g, hg⟩ := h (PadicInt 2) (PadicInt 2)[X] (Localization.Away ff)
    ⟨IsLocalization.lift (M := Submonoid.powers ff) hu, IsLocalization.lift_comp hu⟩
  apply notUnit
  have h1 := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ff) ff).map g
  have h2 : g (algebraMap (PadicInt 2)[X] (Localization.Away ff) ff) = ff := by
    have := RingHom.congr_fun hg ff
    simpa using this
  rwa [h2] at h1
