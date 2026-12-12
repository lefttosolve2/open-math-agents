import OMAStatements.S_mo_477225

open OMA.S_mo_477225 MvPolynomial

namespace OMA.P_mo_477225

lemma span_pair_shift {R : Type*} [CommRing R] {t g h u v d : R}
    (hu : v * u = 1) (hg : g = u * h + d * t) :
    Ideal.span ({t, g} : Set R) = Ideal.span ({t, h} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain hx | hx := hx <;> subst x
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [hg]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ u (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ d (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain hx | hx := hx <;> subst x
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hh : h = v * g - (v * d) * t := by
        rw [hg, mul_add, ← mul_assoc v u, hu, one_mul, mul_assoc v d]
        ring
      rw [hh]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ v (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ (v * d) (Ideal.subset_span (by simp)))

lemma quad_factor {k : Type*} [Field k] (q : QuadraticCoefficients k) (b : Bool) :
    ∃ d : ChartRing k, quadOnChart q b = C (q 0) + d * X 1 := by
  let s : ChartRing k := X 0
  let t : ChartRing k := X 1
  let p : ChartRing k := if b then s else 1
  let r : ChartRing k := if b then 1 else s
  refine ⟨C (q 1) * p + C (q 2) * r + C (q 3) * t * p ^ 2 +
    C (q 4) * t * p * r + C (q 5) * t * r ^ 2, ?_⟩
  cases b <;> simp [quadOnChart, p, r, s, t] <;> ring

end OMA.P_mo_477225

open OMA.P_mo_477225

theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q b
  obtain ⟨d, hd⟩ := quad_factor q b
  unfold intersectionIdeal
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    refine span_pair_shift (u := C a) (v := C a⁻¹) (d := d * X 3) ?_ ?_
    · rw [← C_mul, inv_mul_cancel₀ ha, map_one]
    · have hc : (C a : ChartRing k) * C (q 0 / a) = C (q 0) := by
        rw [← C_mul, show a * (q 0 / a) = q 0 by field_simp]
      rw [hd, mul_add, ← mul_assoc (C a), hc]
      ring
  · intro ha hq
    refine span_pair_shift (u := C (q 0)) (v := C (q 0)⁻¹) (d := d * X 3) ?_ ?_
    · rw [← C_mul, inv_mul_cancel₀ hq, map_one]
    · rw [ha, map_zero, zero_mul, zero_add, hd]
      ring
  · intro ha hq
    have hs := span_pair_shift (t := (X 1 : ChartRing k))
      (g := C a * X 2 + quadOnChart q b * X 3) (h := 0)
      (u := 1) (v := 1) (d := d * X 3) (mul_one 1) (by
        rw [ha, hd, hq]
        simp [mul_right_comm])
    simpa only [Set.pair_comm (X 1 : ChartRing k) 0, Ideal.span_insert_zero] using hs
