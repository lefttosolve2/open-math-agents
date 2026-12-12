import OMAStatements.S_mo_477225

open MvPolynomial

namespace OMA.S_mo_477225

variable {k : Type*} [Field k]

private theorem quad_difference (q : QuadraticCoefficients k) (secondChart : Bool) :
    ∃ r : ChartRing k, quadOnChart q secondChart - C (q 0) = X 1 * r := by
  let s : ChartRing k := X 0
  let t : ChartRing k := X 1
  cases secondChart
  · refine ⟨C (q 1) + C (q 2) * s + C (q 3) * t +
      C (q 4) * t * s + C (q 5) * t * s ^ 2, ?_⟩
    simp only [quadOnChart, Bool.false_eq_true, if_false]
    dsimp [s, t]
    ring
  · refine ⟨C (q 1) * s + C (q 2) + C (q 3) * t * s ^ 2 +
      C (q 4) * t * s + C (q 5) * t, ?_⟩
    simp only [quadOnChart, if_true]
    dsimp [s, t]
    ring

private theorem span_pair_eq_of_sub_mem {R : Type*} [CommRing R] (t f g : R)
    (h : f - g ∈ Ideal.span {t}) :
    Ideal.span {t, f} = Ideal.span {t, g} := by
  have ht (r : R) : t ∈ Ideal.span ({t, r} : Set R) :=
    Ideal.subset_span (by simp)
  have hr (r : R) : r ∈ Ideal.span ({t, r} : Set R) :=
    Ideal.subset_span (by simp)
  have hsingle (r : R) : Ideal.span ({t} : Set R) ≤ Ideal.span {t, r} :=
    Ideal.span_le.mpr (by simpa using ht r)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ht g, by simpa using (Ideal.span ({t, g} : Set R)).add_mem (hsingle g h) (hr g)⟩
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ht f, by simpa using (Ideal.span ({t, f} : Set R)).sub_mem (hr f) (hsingle f h)⟩

private theorem span_pair_C_mul (t f : ChartRing k) {a : k} (ha : a ≠ 0) :
    Ideal.span {t, C a * f} = Ideal.span {t, f} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span (by simp),
      (Ideal.span ({t, f} : Set (ChartRing k))).mul_mem_left _ (Ideal.subset_span (by simp))⟩
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (by simp), ?_⟩
    have hf : C a * f ∈ Ideal.span ({t, C a * f} : Set (ChartRing k)) :=
      Ideal.subset_span (by simp)
    simpa [← mul_assoc, ← map_mul, ha] using
      (Ideal.span ({t, C a * f} : Set (ChartRing k))).mul_mem_left (C a⁻¹) hf

private theorem restriction (a : k) (q : QuadraticCoefficients k) (secondChart : Bool) :
    intersectionIdeal a q secondChart =
      Ideal.span {X 1, C a * X 2 + C (q 0) * X 3} := by
  obtain ⟨r, hr⟩ := quad_difference q secondChart
  unfold intersectionIdeal
  have ht : X 1 ∈ Ideal.span ({X 1} : Set (ChartRing k)) :=
    Ideal.subset_span (by simp)
  refine span_pair_eq_of_sub_mem (R := ChartRing k) (X 1) _ _ ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, hr, mul_assoc, mul_comm (X 1)]
  exact (Ideal.span ({X 1} : Set (ChartRing k))).mul_mem_left (r * X 3) ht

end OMA.S_mo_477225

open OMA.S_mo_477225

theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q secondChart
  rw [restriction]
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hfactor : C a * (X 2 + C (q 0 / a) * X 3 : ChartRing k) =
        C a * X 2 + C (q 0) * X 3 := by
      rw [mul_add, ← mul_assoc, ← map_mul, div_eq_mul_inv, ← mul_assoc,
        mul_comm a (q 0), mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [← hfactor, span_pair_C_mul _ _ ha]
  · rintro rfl hq
    simpa using span_pair_C_mul (X (1 : Fin 4)) (X 3 : ChartRing k) hq
  · rintro rfl hq
    simp [hq]
