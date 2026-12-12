import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H3 := by
  intro I _ _ V U v a hUV ha hrel
  have hcard : Fintype.card (I → ↥U) = U.card ^ Fintype.card I := by simp
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun (q : I → ↥U) (i : I) => (⟨(q i).val, hUV (q i).2⟩ : ↥V))
  · intro q _
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨a, ha, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← hrel (q i).val (q i).2]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro q _ q' _ h
    funext i
    have := congrFun h i
    simp only [Subtype.mk.injEq] at this
    exact Subtype.ext this
