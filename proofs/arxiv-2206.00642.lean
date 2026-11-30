import OMAStatements.S_arxiv_2206_00642

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J h k n
  choose P hP using h
  let A : PowerSeries (Polynomial ℚ) := PowerSeries.mk P
  refine ⟨coeff n (A ^ k), fun m hm => ?_⟩
  let specialization : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (m : ℚ)
  have specialize : PowerSeries.map specialization A = J m := by
    ext j
    rw [coeff_map, coeff_mk]
    exact (hP j m hm).symm
  rw [← specialize, ← map_pow, coeff_map]
  rfl
