import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-! Proof that the largest prime in the simple-prime completion S must divide u = sigma*(2^a * c). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H2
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
  change (∃ p ∈ S, (∀ q ∈ S, q ≤ p) ∧ ¬ p ∣ u) at hobs
  rcases hobs with ⟨p, hpS, hpmax, hnpu⟩
  have hpp : p.Prime := (hSp p hpS).1
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp2 : p ≠ 2 := fun h => (hSp p hpS).2 (h ▸ h2b)
  have hp_dvd_rhs : p ∣ u * ∏ q ∈ S, (1 + q) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hpS) (2 * b)
  have hp_dvd_prod : p ∣ ∏ q ∈ S, (1 + q) := (hpp.dvd_mul.mp hp_dvd_rhs).resolve_left hnpu
  obtain ⟨q, hqS, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hp_dvd_prod
  have hqp : q ≤ p := hpmax q hqS
  have hq_prime : q.Prime := (hSp q hqS).1
  have hq2 : q ≠ 2 := fun h => (hSp q hqS).2 (h ▸ h2b)
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq_prime.odd_of_ne_two hq2)
  rcases lt_or_eq_of_le hqp with hlt | hpeq
  · have hlt2 : 1 + q < p := by omega
    exact Nat.not_dvd_of_pos_of_lt (by omega) hlt2 hpq
  · rw [hpeq] at hpq
    have hd1 : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp hpq
    exact hpp.not_dvd_one hd1
