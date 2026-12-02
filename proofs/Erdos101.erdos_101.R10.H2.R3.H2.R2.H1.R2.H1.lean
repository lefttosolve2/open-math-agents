import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2

/-! A generic linear functional separates a finite stereographic projection of the unit sphere. -/

open scoped Classical

private lemma stereo_injOn {U : Finset (Fin 3 → ℝ)}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) :
    Set.InjOn (fun u : Fin 3 → ℝ => (u 0 / (1 - u 2), u 1 / (1 - u 2))) (U : Set (Fin 3 → ℝ)) := by
  intro u hu v hv heq
  obtain ⟨hu_eq, hu_lt⟩ := hU u hu
  obtain ⟨hv_eq, hv_lt⟩ := hU v hv
  have h1u : 1 - u 2 ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  have h1v : 1 - v 2 ≠ 0 := sub_ne_zero.mpr hv_lt.ne'
  have hx : u 0 / (1 - u 2) = v 0 / (1 - v 2) := congrArg Prod.fst heq
  have hy : u 1 / (1 - u 2) = v 1 / (1 - v 2) := congrArg Prod.snd heq
  have hsum_u : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 + 1 = 2 / (1 - u 2) := by
    field_simp [h1u]
    linarith [hu_eq]
  have hsum_v : (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 + 1 = 2 / (1 - v 2) := by
    field_simp [h1v]
    linarith [hv_eq]
  have hdiv : 2 / (1 - u 2) = 2 / (1 - v 2) := by
    rw [← hsum_u, ← hsum_v, hx, hy]
  have hu2 : u 2 = v 2 := by
    field_simp [h1u, h1v] at hdiv
    linarith
  have hu0 : u 0 = v 0 := by
    rw [hu2] at hx
    exact (div_left_inj' h1v).mp hx
  have hu1 : u 1 = v 1 := by
    rw [hu2] at hy
    exact (div_left_inj' h1v).mp hy
  ext i
  fin_cases i
  · exact hu0
  · exact hu1
  · exact hu2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := by
  intro U hU
  let p := U ×ˢ U
  let bad : Finset ℝ :=
    p.image fun uv =>
      -(uv.1 0 / (1 - uv.1 2) - uv.2 0 / (1 - uv.2 2)) /
        (uv.1 1 / (1 - uv.1 2) - uv.2 1 / (1 - uv.2 2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun u hu v hv heq => ?_⟩
  by_contra hne
  have hst := stereo_injOn hU
  have hpair : (u 0 / (1 - u 2), u 1 / (1 - u 2)) ≠ (v 0 / (1 - v 2), v 1 / (1 - v 2)) :=
    fun h => hne (hst hu hv h)
  have heq' : (u 0 / (1 - u 2) - v 0 / (1 - v 2)) +
      t * (u 1 / (1 - u 2) - v 1 / (1 - v 2)) = 0 := by
    have h1 : (u 0 + t * u 1) / (1 - u 2) = u 0 / (1 - u 2) + t * (u 1 / (1 - u 2)) := by
      ring
    have h2 : (v 0 + t * v 1) / (1 - v 2) = v 0 / (1 - v 2) + t * (v 1 / (1 - v 2)) := by
      ring
    linarith [heq, h1, h2]
  by_cases hy : u 1 / (1 - u 2) = v 1 / (1 - v 2)
  · have hx : u 0 / (1 - u 2) ≠ v 0 / (1 - v 2) := fun hx => hpair (Prod.ext hx hy)
    rw [hy, sub_self, mul_zero, add_zero] at heq'
    exact hx (sub_eq_zero.mp heq')
  · have hdy : u 1 / (1 - u 2) - v 1 / (1 - v 2) ≠ 0 := sub_ne_zero.mpr hy
    apply ht
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    field_simp [hdy]
    linarith [heq']
