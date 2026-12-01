import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
import Mathlib

namespace Go1

theorem key (a p : ℕ) (hp : p.Prime) (hd : p ∣ 2^a+1) (h8 : p % 8 = 7) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((2:ZMod p))^a + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
    push_cast at this
    exact this
  have hneg : ((2:ZMod p))^a = -1 := eq_neg_of_add_eq_zero_left h0
  rcases Nat.even_or_odd' a with ⟨k, hk | hk⟩
  · have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(2:ZMod p)^k, ?_⟩
      rw [← hneg, hk, ← pow_add]
      congr 1
      omega
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨(2:ZMod p)^(k+1), ?_⟩
      rw [← pow_add]
      have : k + 1 + (k + 1) = a + 1 := by omega
      rw [this, pow_succ, hneg]
      ring
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    omega

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 := by
  intro a p hp hd
  by_contra hcon
  have h3 : 3 ≤ (1+p).factorization 2 := by omega
  have hdvd : 2^3 ∣ 1+p :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3
  exact Go1.key a p hp hd (by omega)
