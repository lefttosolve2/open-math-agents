import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hX : X ≤ 2 * X := by omega
  have hv : padicValNat p ((2 * X).choose X) =
      padicValNat p ((2 * X) !) - 2 * padicValNat p (X !) := by
    rw [Nat.choose_eq_factorial_div_factorial hX,
      padicValNat.div_of_dvd (Nat.factorial_mul_factorial_dvd_factorial hX),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      ← Nat.two_mul]
  have hlog2 : Nat.log p (2 * X) < 2 * X + 1 := by
    by_cases h0 : 2 * X = 0
    · simp [h0, Nat.log_zero_right]
    · exact Nat.lt_of_lt_of_le (Nat.log_lt_self p h0) (Nat.le_succ _)
  have hlog1 : Nat.log p X < 2 * X + 1 := by
    by_cases h0 : X = 0
    · simp [h0, Nat.log_zero_right]
    · exact Nat.lt_of_le_of_lt (Nat.log_mono_right (by omega : X ≤ 2 * X)) hlog2
  have hpt (j : ℕ) (_hj : j ∈ Finset.Ico 1 (2 * X + 1)) :
      2 * (X / p ^ j) ≤ (2 * X) / p ^ j := by
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)).mpr ?_
    calc
      2 * (X / p ^ j) * p ^ j = 2 * ((X / p ^ j) * p ^ j) := by rw [Nat.mul_assoc]
      _ ≤ 2 * X := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp, hv,
    padicValNat.padicValNat_factorial hlog2, padicValNat.padicValNat_factorial hlog1,
    Finset.mul_sum]
  exact le_of_eq (Finset.sum_tsub_distrib (Finset.Ico 1 (2 * X + 1)) hpt).symm
