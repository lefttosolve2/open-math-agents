import OMAReductions.R_Erdos1142_erdos_1142_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hma, hp⟩ := h a
  refine ⟨4290 * m + 2145, ?_, ?_⟩
  · constructor
    · omega
    · intro k hk0 hkpow
      have hkle : k ≤ Nat.log 2 (4290 * m + 2144) := by
        apply Nat.le_log_of_pow_le (by decide : 1 < 2)
        omega
      exact hp k (Finset.mem_Icc.mpr ⟨hk0, hkle⟩)
  · omega
