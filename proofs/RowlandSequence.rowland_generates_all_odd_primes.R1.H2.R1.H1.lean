import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1
import Mathlib.Tactic

-- Step RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1.H1: hypothesis H1 of reduction RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1.H1 := by
  intro h p hp _ h13
  have h17 : 17 ≤ p := by
    by_contra hlt
    interval_cases p <;> norm_num at hp
  obtain ⟨m, hm, hdvd, hcop⟩ := h p hp h17
  refine ⟨m * p, by nlinarith, ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : 0 < p := hp.pos
  have hc' : RowlandSequence.rowlandSeq (m * p - 1) / p = c := by
    rw [hc, Nat.mul_div_cancel_left c hp0]
  rw [hc'] at hcop
  obtain ⟨k, hk⟩ : ∃ k, m * p = k + 2 := ⟨m * p - 2, by nlinarith [Nat.sub_add_cancel (show 2 ≤ m * p by nlinarith)]⟩
  have hk1 : m * p - 1 = k + 1 := by omega
  rw [hk1] at hc
  unfold RowlandSequence.rowlandDiff
  rw [hk, show k + 2 - 1 = k + 1 by omega, RowlandSequence.rowlandSeq]
  simp only [Nat.add_sub_cancel_left]
  rw [← hk, hc, mul_comm p c, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, one_mul]
