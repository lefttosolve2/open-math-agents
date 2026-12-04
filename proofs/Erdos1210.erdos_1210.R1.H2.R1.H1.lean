import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n B hB hcop => ?_⟩
  set S : Finset ℕ := (Finset.range n).filter Nat.Prime
  set P : ℕ := ∏ b ∈ B, b
  set Q : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun b hb => by have := (hB b hb).1; omega
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hPQ_pos : (0 : ℚ) < (P : ℚ) * (Q : ℚ) := by positivity
  have hsumB : (P : ℚ) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) = ((∑ b ∈ B, P / b : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_pos : 0 < b := by have := (hB b hb).1; omega
    have hdvd : b ∣ P := Finset.dvd_prod_of_mem _ hb
    rw [Nat.cast_div hdvd (by positivity), mul_one_div]
  have hsumS : (Q : ℚ) * (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) = ((∑ p ∈ S, Q / p : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    rw [Nat.cast_div hdvd (by positivity), mul_one_div]
  have hnat : ((Q * (∑ b ∈ B, P / b) : ℕ) : ℚ) ≤ ((P * (∑ p ∈ S, Q / p) + C * P * Q : ℕ) : ℚ) := by
    exact_mod_cast hC n B hB hcop
  have hmul :
      ((P : ℚ) * (Q : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) ≤
      ((P : ℚ) * (Q : ℚ)) * ((∑ p ∈ S, (1 : ℚ) / (p : ℚ)) + (C : ℚ)) := by
    have hlhs : ((P : ℚ) * (Q : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) =
        (Q : ℚ) * ((∑ b ∈ B, P / b : ℕ) : ℚ) := by
      rw [← hsumB]
      ring
    have hrhs : ((P : ℚ) * (Q : ℚ)) * ((∑ p ∈ S, (1 : ℚ) / (p : ℚ)) + (C : ℚ)) =
        (P : ℚ) * ((∑ p ∈ S, Q / p : ℕ) : ℚ) + (C : ℚ) * (P : ℚ) * (Q : ℚ) := by
      rw [mul_add, show (P : ℚ) * (Q : ℚ) * (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) =
        (P : ℚ) * ((Q : ℚ) * (∑ p ∈ S, (1 : ℚ) / (p : ℚ))) by ring, hsumS]
      ring
    rw [hlhs, hrhs]
    simpa [Nat.cast_add, Nat.cast_mul] using hnat
  exact le_of_mul_le_mul_left hmul hPQ_pos
