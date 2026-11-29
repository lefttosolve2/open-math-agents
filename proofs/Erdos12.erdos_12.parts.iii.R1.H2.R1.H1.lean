import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
import Mathlib

/-!
A good set satisfies the divisibility-free hypothesis, so the dyadic weighted sums are bounded by
M * 2 ^ K; dividing by 2 ^ K bounds the partial sums of the nonnegative series by M.
-/

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H1 := by
  intro h A hA
  obtain ⟨M, hM⟩ := h A (fun a ha b hb c hc hab hbc hdvd => by
    have := hA.2 a ha b hb c hc hdvd hab (hab.trans hbc)
    omega)
  refine summable_of_sum_range_le (c := (M : ℝ)) (fun k => by positivity) (fun K => ?_)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  refine le_of_mul_le_mul_right ?_ h2
  have hreal := (Nat.cast_le (α := ℝ)).mpr (hM K)
  push_cast at hreal
  refine le_trans (le_of_eq ?_) hreal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hpow : (2 : ℝ) ^ K = 2 ^ k * 2 ^ (K - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp
