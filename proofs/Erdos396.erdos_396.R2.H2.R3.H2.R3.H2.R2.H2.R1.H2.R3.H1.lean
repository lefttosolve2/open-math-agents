import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W16P_R2H2R3H2R3H2R2H2R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro n p j
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [pow_succ']
  · have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have h2 : n / p = p ^ j * ((n / p) / p ^ j) + (n / p) % p ^ j := (Nat.div_add_mod (n / p) (p ^ j)).symm
    have hdecomp : n = p ^ (j + 1) * ((n / p) / p ^ j) + (p * ((n / p) % p ^ j) + n % p) := by
      conv_lhs => rw [h1, h2]
      rw [pow_succ']; ring
    have hlt1 : (n / p) % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp j)
    have hlt2 : n % p < p := Nat.mod_lt _ hp
    have hrem_lt : p * ((n / p) % p ^ j) + n % p < p ^ (j + 1) := by
      rw [pow_succ']
      have : p * ((n / p) % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hlt1
      linarith
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

end W16P_R2H2R3H2R3H2R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R3.H1 :=
  W16P_R2H2R3H2R3H2R2H2R1H2R3H1.sol
