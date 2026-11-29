import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1
import Mathlib

/-!
An odd n = 2 m + 1 with m ≥ M is p + 2 * (sum of 2 ^ e over S); shifting every exponent of S
by one turns this into p + (sum of 2 ^ e over the shifted set), of the same cardinality.
-/

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R1.H1 := by
  rintro ⟨k, M, h⟩
  refine ⟨k, 2 * M + 1, fun n hn hodd => ?_⟩
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨p, hp, -, S, -, hS, hsum⟩ := h m (by omega)
  refine ⟨p, hp, S.image (· + 1), Finset.card_image_le.trans hS, ?_⟩
  rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab), hsum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pow_succ, mul_comm]
