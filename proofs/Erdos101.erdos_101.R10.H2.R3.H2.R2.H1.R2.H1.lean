import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
import Mathlib
namespace OMAProof105160H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := by
  intro U hU
  classical
  let X : (Fin 3 → ℝ) → ℝ := fun u => u 0 / (1 - u 2)
  let Y : (Fin 3 → ℝ) → ℝ := fun u => u 1 / (1 - u 2)
  have stereo : ∀ u ∈ U, ∀ v ∈ U, X u = X v → Y u = Y v → u = v := by
    intro u hu v hv hx hy
    obtain ⟨S1, hu2⟩ := hU u hu
    obtain ⟨S2, hv2⟩ := hU v hv
    have ha : 0 < 1 - u 2 := by linarith
    have hb : 0 < 1 - v 2 := by linarith
    simp only [X, Y] at hx hy
    rw [div_eq_div_iff ha.ne' hb.ne'] at hx hy
    have key : 2 * (1 - u 2) * (1 - v 2) * ((1 - v 2) - (1 - u 2)) = 0 := by
      linear_combination (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * hx +
        (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * hy - (1 - v 2) ^ 2 * S1 + (1 - u 2) ^ 2 * S2
    have hab : 1 - v 2 = 1 - u 2 := by
      have hpos : 2 * (1 - u 2) * (1 - v 2) ≠ 0 := by positivity
      have := (mul_eq_zero.mp key).resolve_left hpos
      linarith
    have e2 : u 2 = v 2 := by linarith
    rw [hab] at hx hy
    have e0 : u 0 = v 0 := mul_right_cancel₀ ha.ne' hx
    have e1 : u 1 = v 1 := mul_right_cancel₀ ha.ne' hy
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ((U ×ˢ U).filter (fun pq => Y pq.1 ≠ Y pq.2)).image
      (fun pq => (X pq.2 - X pq.1) / (Y pq.1 - Y pq.2)) := Infinite.exists_notMem_finset _
  refine ⟨t, ?_⟩
  intro u hu v hv h
  have hu' := Finset.mem_coe.mp hu
  have hv' := Finset.mem_coe.mp hv
  have eu : (u 0 + t * u 1) / (1 - u 2) = X u + t * Y u := by simp only [X, Y]; ring
  have ev : (v 0 + t * v 1) / (1 - v 2) = X v + t * Y v := by simp only [X, Y]; ring
  have h' : X u + t * Y u = X v + t * Y v := by
    rw [← eu, ← ev]; exact h
  by_cases hy : Y u = Y v
  · have hx : X u = X v := by rw [hy] at h'; linarith
    exact stereo u hu' v hv' hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu', hv'⟩, hy⟩, ?_⟩
    have hd : Y u - Y v ≠ 0 := sub_ne_zero.mpr hy
    show (X v - X u) / (Y u - Y v) = t
    rw [div_eq_iff hd]
    linarith

end OMAProof105160H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := OMAProof105160H1.main
