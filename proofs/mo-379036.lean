import OMAStatements.S_mo_379036

namespace OMA.X_mo_379036

private abbrev A := PowerSeries ℚ
private abbrev R := Polynomial A

private theorem henselian_A : HenselianLocalRing A := by
  have hI : HenselianRing A (IsLocalRing.maximalIdeal A) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  constructor
  intro f hf a ha hu
  exact hI.is_henselian f hf a ha (hu.map (Ideal.Quotient.mk _))

private noncomputable def elem : R := 1 + algebraMap A R PowerSeries.X * Polynomial.X
private abbrev S := Localization.Away elem
private noncomputable abbrev I := (IsLocalRing.maximalIdeal A).map (algebraMap A R)

private theorem quotient_elem : Ideal.Quotient.mk I elem = 1 := by
  have hx : PowerSeries.X ∈ IsLocalRing.maximalIdeal A := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hm : Ideal.Quotient.mk I (Polynomial.C PowerSeries.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  simp [elem, hm]
  exact zero_mul (Ideal.Quotient.mk I (Polynomial.X : R))

private theorem elem_nonunit : ¬ IsUnit elem := by
  intro h
  have hd := Polynomial.degree_eq_zero_of_isUnit h
  have hz : elem.coeff 1 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; decide)
  have hcoeff : elem.coeff 1 = PowerSeries.X := by
    simp [elem, Polynomial.algebraMap_eq, Polynomial.coeff_one]
  exact PowerSeries.X_ne_zero (hcoeff.symm.trans hz)

private theorem no_section :
    ¬ ∃ g : S →+* R, g.comp (algebraMap R S) = RingHom.id R := by
  rintro ⟨g,hg⟩
  have hu : IsUnit (algebraMap R S elem) := IsLocalization.Away.algebraMap_isUnit elem
  have he : g (algebraMap R S elem) = elem := DFunLike.congr_fun hg elem
  exact elem_nonunit (he ▸ hu.map g)

end OMA.X_mo_379036

open OMA.X_mo_379036 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro h
  letI : HenselianLocalRing A := henselian_A
  letI : Algebra.Smooth R S := Algebra.Smooth.of_isLocalization_Away elem
  letI : Algebra.FiniteType A S := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType A R) (inferInstance : Algebra.FiniteType R S)
  have hu : IsUnit (Ideal.Quotient.mk I elem) := by rw [quotient_elem]; exact isUnit_one
  apply no_section
  exact h A R S ⟨IsLocalization.Away.lift elem hu, IsLocalization.Away.lift_comp elem hu⟩
