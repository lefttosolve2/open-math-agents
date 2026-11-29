import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6
import Mathlib

/-- `(a, t) ↦ (a, a + t)` injects the counted pairs into `A ×ˢ A`. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6.H2 := by
  intro N A
  calc _ ≤ (A ×ˢ A).card := by
        apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Finset.mem_coe,
            Finset.mem_filter] at hp ⊢
          first | exact ⟨hp.1.1, hp.2.1⟩ | tauto
        · intro p _ q _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (by omega)
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]
