import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R3.H1

For every `p` and `e`: if `p % 3 = 2` and `e` is odd then `3 ∣ 1 + p ^ e`; if `p % 3 = 1`, or `p % 3 = 2`
and `e` is even, then `p ^ e % 3 = 1`, so `3` does not divide `1 + p ^ e`.

The proof is the merged proof of the same statement in
`proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H1.lean` (Mikko Nyman, shortened by jaredwilder).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h1,h2⟩ => ?_,fun h => ?_⟩
  · simpa [add_comm] using (by omega : 3 ∣ p+1).trans (h2.nat_add_dvd_pow_add_pow p 1)
  · have : p^e%3=1 := by
      rcases h with h|⟨h,r,rfl⟩
      · simp [Nat.pow_mod,h]
      · simp [← two_mul,pow_mul,Nat.pow_mod,h]
    omega
