import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H3

Every pair of distinct points `p, q ∈ S` with `p 1 ≠ q 1` forbids at most one shear parameter
`t = -(p 0 - q 0) / (p 1 - q 1)`. Avoiding this finite set of slopes in `ℝ` yields an injective
horizontal shear projection on `S`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R2H3

open EuclideanGeometry
open scoped Classical

theorem h3 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H3 := by
  intro S
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, _, ht⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ : (Set.univ : Set ℝ).Infinite) bad
  refine ⟨t, fun p hp q hq heq => ?_⟩
  by_cases hy : p 1 = q 1
  · have hx : p 0 = q 0 := by rw [hy] at heq; linarith
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
    rw [div_eq_iff hsub]
    linarith

end ProofR1H1R3H2R2H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H3 :=
  ProofR1H1R3H2R2H3.h3
