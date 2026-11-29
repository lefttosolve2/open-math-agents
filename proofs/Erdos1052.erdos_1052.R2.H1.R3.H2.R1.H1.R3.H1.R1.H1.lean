import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1
import Mathlib

/-! Direct proof bounding the simple primes dividing sigma*(c) by omega(sigma*(c)). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1.H1 := by
  intro c
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨U.primeFactors.card, fun A => ⟨0, fun n _ _ _ _ _ _ _ _ _ => ?_⟩⟩
  have hUpos : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1.1, hp.2.2, hUpos.ne'⟩
