import OMAReductions.R_Irrational_irrational_e_to_e_R1
import Mathlib

-- READY step Irrational.irrational_e_to_e.R1.H1 | PR 125091 | by LB3 (claude-code, claude-opus-5-5)


open Finset Nat

namespace LB3e

theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨r, hr⟩
  set q : ℕ := r.den with hqdef
  have hq : 0 < q := r.den_pos
  set S : ℝ := ∑ i ∈ range (q + 1), (1 : ℝ) ^ i / (i ! : ℝ) with hS
  -- integrality of q! * S
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (q ! : ℝ) * S = (N : ℝ) := by
    refine ⟨∑ i ∈ range (q + 1), q ! / i !, ?_⟩
    rw [hS, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hiq) (by positivity)]
    simp [div_eq_mul_inv]
  -- integrality of q! * e
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (q ! : ℝ) * Real.exp 1 = (m : ℝ) := by
    refine ⟨r.num * ((q - 1) ! : ℕ), ?_⟩
    rw [← hr, Rat.cast_def]
    have h1 : (q ! : ℝ) = (q : ℝ) * ((q - 1) ! : ℕ) := by
      exact_mod_cast (Nat.mul_factorial_pred hq.ne').symm
    have h2 : ((r.den : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      exact this.ne'
    rw [h1]
    push_cast
    field_simp
    rw [mul_comm]
  have hfq : (0 : ℝ) < (q ! : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- lower bound
  have hlow : S + 1 / ((q + 1) ! : ℝ) ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) (q + 2)
    rw [Finset.sum_range_succ] at this
    simpa [hS] using this
  have hpos : 0 < 1 / ((q + 1) ! : ℝ) := by positivity
  -- upper bound
  have hup := Real.exp_bound (x := 1) (by simp) (n := q + 1) (by omega)
  have hfact : ((q + 1) ! : ℝ) = ((q : ℝ) + 1) * (q ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hup2 : Real.exp 1 - S < 1 / (q ! : ℝ) := by
    have h3 : Real.exp 1 - S ≤ ((q + 1).succ : ℝ) / (((q + 1) ! : ℕ) * ((q + 1 : ℕ) : ℝ)) := by
      simpa [hS] using (abs_le.mp hup).2
    refine lt_of_le_of_lt h3 ?_
    rw [hfact, Nat.succ_eq_add_one]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) hfq]
    nlinarith [mul_pos hfq (by linarith : (0:ℝ) < q)]
  have hlt1 : 0 < (q ! : ℝ) * (Real.exp 1 - S) := by
    apply mul_pos hfq
    linarith
  have hlt2 : (q ! : ℝ) * (Real.exp 1 - S) < 1 := by
    have := mul_lt_mul_of_pos_left hup2 hfq
    rwa [mul_one_div_cancel hfq.ne'] at this
  have hdiff : (q ! : ℝ) * (Real.exp 1 - S) = ((m - (N : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [mul_sub, hm, hN]
  rw [hdiff] at hlt1 hlt2
  have a : (0 : ℤ) < m - (N : ℤ) := by exact_mod_cast hlt1
  have b : m - (N : ℤ) < 1 := by exact_mod_cast hlt2
  omega

end LB3e


theorem OMA.solution : OMA.R_Irrational_irrational_e_to_e_R1.H1 := LB3e.irrational_exp_one
