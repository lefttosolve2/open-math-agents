import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-! Proof of the strict unitary excess bound u < 2 * b for shifted-prime completions. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H1
  dsimp only
  intro c hc
  repeat intro _
  refine ⟨0, ?_⟩
  intro a S ha5 hm1 hS4 hm3 hm4 hSp heq hobs
  exfalso
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  change ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b at hSp
  change u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) at heq
  change (2 * b ≤ u) at hobs
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hle_erase : ∏ p ∈ S.erase p0, p ≤ ∏ p ∈ S.erase p0, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => by omega)
  have hpos_erase : 0 < ∏ p ∈ S.erase p0, p :=
    Finset.prod_pos (fun p hp => (hSp p (Finset.mem_of_mem_erase hp)).1.pos)
  have hprod_lt : ∏ p ∈ S, p < ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => p) hp0, ← Finset.mul_prod_erase S (fun p => 1 + p) hp0]
    calc p0 * ∏ p ∈ S.erase p0, p
        < (1 + p0) * ∏ p ∈ S.erase p0, p := Nat.mul_lt_mul_of_pos_right (by omega) hpos_erase
      _ ≤ (1 + p0) * ∏ p ∈ S.erase p0, (1 + p) := Nat.mul_le_mul_left (1 + p0) hle_erase
  have hu_pos : 0 < u := Finset.prod_pos (fun _ _ => by omega)
  have h1 : u * ∏ p ∈ S, p < u * ∏ p ∈ S, (1 + p) := Nat.mul_lt_mul_of_pos_left hprod_lt hu_pos
  rw [heq] at h1
  have hlt : u < 2 * b := Nat.lt_of_mul_lt_mul_right h1
  omega
