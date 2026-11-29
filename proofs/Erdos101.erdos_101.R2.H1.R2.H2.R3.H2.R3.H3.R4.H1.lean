import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R4
-- Credit: @joffewilliam
-- Each pair of distinct points rules out at most one slope, so some slope separates all of them.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4.H1 := by
  intro S
  set bad : Finset ℝ := (S ×ˢ S).image (fun z => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)) with hbad
  obtain ⟨t, ht⟩ := (Set.Finite.infinite_compl bad.finite_toSet).nonempty
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 + t * p 1
      map_add' := fun p q => by
        simp
        ring
      map_smul' := fun c p => by
        simp
        ring }
  refine ⟨f, fun p hp q hq h => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at h
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by
      rw [h1] at h
      linarith
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  · exfalso
    apply ht
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩)
    show (q 0 - p 0) / (p 1 - q 1) = t
    rw [div_eq_iff (sub_ne_zero.2 h1)]
    linear_combination (-1 : ℝ) * h
