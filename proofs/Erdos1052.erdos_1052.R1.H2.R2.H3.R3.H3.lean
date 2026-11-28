import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H3

1. `card_primeFactors_le hn` bounds `n.primeFactors.card ≤ padicValNat 2 n + 2`.
2. Picking any `q ∈ (2 ^ a + 1).primeFactors` gives `q ∈ n.primeFactors.erase 2`, `q ∣ 2 ^ a + 1`,
   and `q % 8 = 1` with `q.Prime`, hence `17 ≤ q`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H3R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 := by
  intro n hn hq8 hsub hne
  refine ⟨card_primeFactors_le hn, ?_⟩
  obtain ⟨q, hq⟩ := hne
  have hqpr := Nat.prime_of_mem_primeFactors hq
  have hqdvd := Nat.dvd_of_mem_primeFactors hq
  have hmod8 : q % 8 = 1 := hq8 q hqpr hqdvd
  have hq17 : 17 ≤ q := by
    by_contra hlt
    have hqne1 : q ≠ 1 := hqpr.ne_one
    have hqne9 : q ≠ 9 := by rintro rfl; exact absurd hqpr (by decide)
    omega
  exact ⟨q, hsub hq, hq17, hqdvd⟩

end ProofR1H2R2H3R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 :=
  ProofR1H2R2H3R3H3.h3
