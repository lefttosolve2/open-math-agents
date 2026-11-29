import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3
import Mathlib

namespace Go1

lemma key (k c K : ℕ) (B M T S : ℕ)
    (hB : 3 * (K * (c * (k + 1))) ≤ B)
    (hT : 9 * (K * (c * (k + 1))) ^ 2 * M + 3 * (K * (c * (k + 1))) + 1 ≤ T)
    (hS : T ≤ K * S) :
    c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < S := by
  set D := K * (c * (k + 1)) with hD
  have h1 : 3 * D * (T / B) ≤ T :=
    (Nat.mul_le_mul_right _ hB).trans (Nat.mul_div_le T B)
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  have h2 : 3 * D * Nat.sqrt (M * T) ≤ T := by
    by_contra hcon
    have hcon' : T < 3 * D * Nat.sqrt (M * T) := Nat.lt_of_not_le hcon
    have h3 : T * T < (3 * D * Nat.sqrt (M * T)) * (3 * D * Nat.sqrt (M * T)) :=
      Nat.mul_self_lt_mul_self hcon'
    have h4 : (3 * D * Nat.sqrt (M * T)) * (3 * D * Nat.sqrt (M * T))
        = 9 * D ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
    have h5 : 9 * D ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) ≤ 9 * D ^ 2 * (M * T) :=
      Nat.mul_le_mul_left _ hs
    have h6 : 9 * D ^ 2 * M * T ≤ T * T := Nat.mul_le_mul_right _ (by omega)
    have h7 : 9 * D ^ 2 * (M * T) = 9 * D ^ 2 * M * T := by ring
    omega
  have h3 : 3 * D < T := by omega
  have h4 : 3 * (D * (T / B + Nat.sqrt (M * T) + 1)) < 3 * T := by
    have : 3 * (D * (T / B + Nat.sqrt (M * T) + 1))
        = 3 * D * (T / B) + 3 * D * Nat.sqrt (M * T) + 3 * D := by ring
    omega
  have h5 : D * (T / B + Nat.sqrt (M * T) + 1) < K * S := by omega
  have h6 : K * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))) < K * S := by
    have : K * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)))
        = D * (T / B + Nat.sqrt (M * T) + 1) := by rw [hD]; ring
    omega
  exact lt_of_mul_lt_mul_left h6 (Nat.zero_le K)

end Go1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H1 := by
  intro k c K _ _
  refine ⟨2 * k + 2 + 3 * (K * (c * (k + 1))), by omega, fun B M hB => ?_⟩
  refine ⟨9 * (K * (c * (k + 1))) ^ 2 * M + 3 * (K * (c * (k + 1))) + 1, fun T S hT hS => ?_⟩
  exact Go1.key k c K B M T S (by omega) hT hS
