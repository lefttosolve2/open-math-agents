import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro S
  classical
  let bad : Finset ℝ :=
    {0, 1, -1} ∪ (S ×ˢ S).biUnion (fun pq =>
      {-(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1), -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0)})
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset bad
  have hu1 : u ≠ 1 := fun h => hu (Finset.mem_union_left _ (by simp [h]))
  have hum1 : u ≠ -1 := fun h => hu (Finset.mem_union_left _ (by simp [h]))
  have hdet : 1 - u ^ 2 ≠ 0 := by
    intro h
    have : (1 - u) * (1 + u) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hu1 (by linarith)
    · exact hum1 (by linarith)
  let fwd : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 + u * p 1, u * p 0 + p 1]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [WithLp.equiv] <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp [WithLp.equiv] <;> ring }
  let inv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(p 0 - u * p 1) / (1 - u ^ 2), (-u * p 0 + p 1) / (1 - u ^ 2)]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [WithLp.equiv] <;> field_simp <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp [WithLp.equiv] <;> field_simp <;> ring }
  let e : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    LinearEquiv.ofLinear fwd inv
      (by ext p i; fin_cases i <;> simp [fwd, inv, WithLp.equiv] <;> field_simp <;> ring)
      (by ext p i; fin_cases i <;> simp [fwd, inv, WithLp.equiv] <;> field_simp <;> ring)
  refine ⟨e, fun p hp q hq hpq => ?_⟩
  have hu_ne1 : u ≠ -(p 0 - q 0) / (p 1 - q 1) := by
    intro h; apply hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, by simp [h]⟩)
  have hu_ne2 : u ≠ -(p 1 - q 1) / (p 0 - q 0) := by
    intro h; apply hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, by simp [h]⟩)
  have hcoord : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_contra h
    push_neg at h
    apply hpq
    ext i; fin_cases i <;> simp [h.1, h.2]
  constructor
  · intro heq0
    have h0 : p 0 + u * p 1 = q 0 + u * q 1 := by simpa [e, fwd, WithLp.equiv] using heq0
    by_cases hdy : p 1 - q 1 = 0
    · have hp1 : p 1 = q 1 := by linarith
      rw [hp1] at h0
      rcases hcoord with h1 | h2
      · exact h1 (by linarith)
      · exact h2 hp1
    · exact hu_ne1 ((eq_div_iff hdy).mpr (by linarith))
  · intro heq1
    have h1 : u * p 0 + p 1 = u * q 0 + q 1 := by simpa [e, fwd, WithLp.equiv] using heq1
    by_cases hdx : p 0 - q 0 = 0
    · have hp0 : p 0 = q 0 := by linarith
      rw [hp0] at h1
      rcases hcoord with h1' | h2'
      · exact h1' hp0
      · exact h2' (by linarith)
    · exact hu_ne2 ((eq_div_iff hdx).mpr (by linarith))
