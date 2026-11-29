import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R4.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R4 (a separating linear projection).
-- Credit: @al3j4ndr079
--
-- Every finite set S in the plane admits a linear functional that is injective on S.
-- Take f (v) = v 0 + t * v 1. Two points p, q of S with f p = f q and p 1 = q 1 coincide;
-- if p 1 and q 1 differ, then t = -(p 0 - q 0) / (p 1 - q 1). Only finitely many values
-- of t arise this way, so choosing t outside that finite set makes f injective on S.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4.H1 := by
  intro S
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0 + t * v 1
      map_add' := by
        intro x y
        simp only [PiLp.add_apply]
        ring
      map_smul' := by
        intro c x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨f, ?_⟩
  intro p hp q hq hpq
  have h : p 0 + t * p 1 = q 0 + t * q 1 := hpq
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by
      rw [h1] at h
      linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    rw [Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp
    linarith
