import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro T
  classical
  let pairs := (T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)
  let slopeA : ℝ² × ℝ² → ℝ := fun pq =>
    if pq.1 1 = pq.2 1 then 0 else (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)
  let slopeB : ℝ² × ℝ² → ℝ := fun pq =>
    if pq.1 0 = pq.2 0 then 0 else (pq.2 1 - pq.1 1) / (pq.1 0 - pq.2 0)
  let badA := pairs.image slopeA
  have exists_out (s : Finset ℝ) : ∃ c : ℝ, c ∉ s := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsub : (Set.univ : Set ℝ) ⊆ s := fun c _ => h c
    exact Set.infinite_univ.not_finite (s.finite_toSet.subset hsub)
  obtain ⟨a, ha⟩ := exists_out badA
  let badB0 := pairs.image slopeB
  let badB := if a = 0 then badB0 else insert (a⁻¹) badB0
  obtain ⟨b, hb⟩ := exists_out badB
  have hd : (1 : ℝ) - a * b ≠ 0 := by
    intro h
    have hmul : a * b = 1 := by linarith
    have ha0 : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at hmul
      exact zero_ne_one hmul
    have hb' : b = a⁻¹ := by
      calc
        b = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha0, one_mul]
        _ = a⁻¹ * (a * b) := by rw [mul_assoc]
        _ = a⁻¹ := by rw [hmul, mul_one]
    have hmem : b ∈ badB := by
      rw [show badB = insert (a⁻¹) badB0 from if_neg ha0]
      exact hb' ▸ mem_insert_self (a⁻¹) badB0
    exact hb hmem
  let f : ℝ² → ℝ² := fun v => !₂[v 0 + a * v 1, b * v 0 + v 1]
  let g : ℝ² → ℝ² := fun w =>
    !₂[(w 0 - a * w 1) / (1 - a * b), (-(b * w 0) + w 1) / (1 - a * b)]
  let e : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := f
      invFun := g
      map_add' := fun x y => by ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [f] <;> ring
      left_inv := fun v => by
        ext i
        fin_cases i
        · simp [f, g]; field_simp [hd]; ring
        · simp [f, g]
          have hnum :
              -(b * (v 0 + a * v 1)) + (b * v 0 + v 1) = v 1 * ((1 : ℝ) - a * b) := by
            ring
          rw [hnum]
          exact mul_div_cancel_right₀ (v 1) hd
      right_inv := fun w => by
        ext i
        fin_cases i
        · simp [f, g]; field_simp [hd]; ring
        · simp [f, g]
          rw [← mul_div_assoc, ← add_div]
          have hnum :
              b * (w 0 - a * w 1) + (-(b * w 0) + w 1) = w 1 * ((1 : ℝ) - a * b) := by
            ring
          rw [hnum]
          exact mul_div_cancel_right₀ (w 1) hd }
  refine ⟨e, ?_⟩
  intro p hp q hq hpq
  have hcoe (v : ℝ²) : e v = f v := rfl
  constructor
  · intro hxy
    have hfx : (f p) 0 = (f q) 0 := by
      rw [hcoe p, hcoe q] at hxy
      exact hxy
    have hsum : p 0 + a * p 1 = q 0 + a * q 1 := by simpa [f] using hfx
    have hdiff : (p 0 - q 0) + a * (p 1 - q 1) = 0 := by linarith
    by_cases hy : p 1 = q 1
    · have h0 : p 0 = q 0 := by
        have hz : p 1 - q 1 = 0 := sub_eq_zero.mpr hy
        rw [hz, mul_zero, add_zero] at hdiff
        exact sub_eq_zero.mp hdiff
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact hy
    · have haeq : a = (q 0 - p 0) / (p 1 - q 1) := by
        field_simp [sub_ne_zero.mpr hy]
        linarith
      have hmem : (p, q) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have : slopeA (p, q) = a := by
        simp only [slopeA, if_neg hy]
        exact haeq.symm
      exact ha (this ▸ mem_image_of_mem slopeA hmem)
  · intro hxy
    have hfy : (f p) 1 = (f q) 1 := by
      rw [hcoe p, hcoe q] at hxy
      exact hxy
    have hsum : b * p 0 + p 1 = b * q 0 + q 1 := by simpa [f] using hfy
    have hdiff : b * (p 0 - q 0) + (p 1 - q 1) = 0 := by linarith
    by_cases hx : p 0 = q 0
    · have h1 : p 1 = q 1 := by
        have hz : p 0 - q 0 = 0 := sub_eq_zero.mpr hx
        rw [hz, mul_zero, zero_add] at hdiff
        exact sub_eq_zero.mp hdiff
      apply hpq
      ext i
      fin_cases i
      · exact hx
      · exact h1
    · have hbeq : b = (q 1 - p 1) / (p 0 - q 0) := by
        field_simp [sub_ne_zero.mpr hx]
        linarith
      have hmem : (p, q) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have : slopeB (p, q) = b := by
        simp only [slopeB, if_neg hx]
        exact hbeq.symm
      have hb0 : b ∈ badB0 := this ▸ mem_image_of_mem slopeB hmem
      apply hb
      by_cases ha0 : a = 0
      · simpa [badB, ha0] using hb0
      · rw [show badB = insert (a⁻¹) badB0 from if_neg ha0]
        exact mem_insert_of_mem hb0
