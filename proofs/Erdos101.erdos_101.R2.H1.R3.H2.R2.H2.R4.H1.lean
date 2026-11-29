import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

/-!
# General-position linear coordinate change for finite sets in `ℝ²`

For any finite set `S : Finset ℝ²`, the one-parameter family of invertible linear maps
`e t (x, y) = (x + t * y, x + (t + 1) * y)` with inverse `((t + 1) * u - t * v, v - u)`
separates both coordinates on `S` as soon as `t` avoids the finite set of forbidden
slopes `-(p 0 - q 0) / (p 1 - q 1)` and `-(p 0 - q 0) / (p 1 - q 1) - 1` for `p, q ∈ S`.
-/

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4
-- Credit: @tarnhold

open EuclideanGeometry

private noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun v := WithLp.toLp 2 ![v 0 + t * v 1, v 0 + (t + 1) * v 1]
  invFun w := WithLp.toLp 2 ![(t + 1) * w 0 - t * w 1, w 1 - w 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv w := by
    ext i
    fin_cases i <;> simp <;> ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  classical
  intro S
  let bad1 : Finset ℝ := (S ×ˢ S).image fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)
  let bad2 : Finset ℝ := (S ×ˢ S).image fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1) - 1
  let bad : Finset ℝ := bad1 ∪ bad2
  obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ)) bad
  refine ⟨shearEquiv t, ?_⟩
  intro p hp q hq hpq
  have hnot1 : t ∉ bad1 := fun h => ht (Finset.mem_union_left _ h)
  have hnot2 : t ∉ bad2 := fun h => ht (Finset.mem_union_right _ h)
  have hpair : (p, q) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hp, hq⟩
  constructor
  · intro h0
    simp only [shearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    by_cases hy : p 1 = q 1
    · rw [hy] at h0
      apply hpq
      ext i
      fin_cases i
      · simp; linarith
      · simpa using hy
    · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have hteq : t = -(p 0 - q 0) / (p 1 - q 1) := by
        rw [eq_div_iff hne]
        linarith
      apply hnot1
      rw [hteq]
      exact Finset.mem_image.mpr ⟨(p, q), hpair, rfl⟩
  · intro h1
    simp only [shearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    by_cases hy : p 1 = q 1
    · rw [hy] at h1
      apply hpq
      ext i
      fin_cases i
      · simp; linarith
      · simpa using hy
    · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have hteq : t = -(p 0 - q 0) / (p 1 - q 1) - 1 := by
        have h1' : t + 1 = -(p 0 - q 0) / (p 1 - q 1) := by
          rw [eq_div_iff hne]
          linarith
        linarith
      apply hnot2
      rw [hteq]
      exact Finset.mem_image.mpr ⟨(p, q), hpair, rfl⟩
