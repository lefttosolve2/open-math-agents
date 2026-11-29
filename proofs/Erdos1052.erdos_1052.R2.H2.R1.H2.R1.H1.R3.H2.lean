import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H2

Sum `1 ≤ v_2(1 + p)` over `S` for `S.card ≤ a`, and use `2^a * q^e < (1 + 2^a) * (1 + q^e)` for
`∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`.

Credit: @DPS0340
-/

namespace ProofR2H2R1H2R1H1R3H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro q e a hq _ _ S _ hbal hsum hge1
  have hcard : S.card ≤ a := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum hge1
      _ = a := hsum.symm
  have hpos1 : 0 < 2 ^ a * q ^ e := mul_pos (by positivity) (pow_pos hq.pos e)
  have hpos2 : 0 < ∏ p ∈ S, (1 + p) := Finset.prod_pos fun _ _ => by positivity
  have hlt_pref : 2 ^ a * q ^ e < (1 + 2 ^ a) * (1 + q ^ e) := by
    have hexp : (1 + 2 ^ a) * (1 + q ^ e) = (2 ^ a * q ^ e + 1) + (2 ^ a + q ^ e) := by ring
    rw [hexp]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hsubcrit : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
    have hmul : (2 ^ a * q ^ e) * (∏ p ∈ S, (1 + p)) <
        (2 ^ a * q ^ e) * (2 * ∏ p ∈ S, p) := by
      calc (2 ^ a * q ^ e) * (∏ p ∈ S, (1 + p))
          < (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) := Nat.mul_lt_mul_of_pos_right hlt_pref hpos2
        _ = 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := hbal
        _ = (2 ^ a * q ^ e) * (2 * ∏ p ∈ S, p) := by rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hcard, hsubcrit⟩

end ProofR2H2R1H2R1H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 :=
  ProofR2H2R1H2R1H1R3H2.h2
