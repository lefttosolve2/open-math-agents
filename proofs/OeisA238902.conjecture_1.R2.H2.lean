import OMAReductions.R_OeisA238902_conjecture_1_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step H2 of reduction OeisA238902.conjecture_1.R2 (reductions/OeisA238902.conjecture_1.R2.lean)
-- Credit: @julianibarz

/-! Proof of step H2 of reduction OeisA238902.conjecture_1.R2 using Chebyshev's lower bound on pi. -/

namespace OMA.R_OeisA238902_conjecture_1_R2_H2

lemma log_pow_le_factorial_mul {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    Real.log x ^ k ≤ (k.factorial : ℝ) * x := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := Real.pow_div_factorial_le_exp (Real.log x) hlog k
  rw [Real.exp_log (by linarith)] at h
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  linarith [(div_le_iff₀ hfac).mp h]

lemma pi_ge_half_div_log {m : ℕ} (hm : 100 ≤ m) :
    (m : ℝ) / (2 * Real.log (m : ℝ)) ≤ (Nat.primeCounting m : ℝ) := by
  have hm_real : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog1_nonneg : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog1_sq : Real.log ((m : ℝ) + 1) ^ 2 ≤ 2 * ((m : ℝ) + 1) := by
    have h := log_pow_le_factorial_mul (x := (m : ℝ) + 1) (by linarith) 2
    simpa [Nat.factorial] using h
  have hlog1_le : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) / 6 := by
    nlinarith
  have hnum : (m : ℝ) / 2 ≤ (m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1) := by
    nlinarith [Real.log_two_gt_d9]
  have hdiv : (m : ℝ) / (2 * Real.log (m : ℝ)) ≤
      ((m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1)) / Real.log (m : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hnum hlogm_pos.le
  exact hdiv.trans (Chebyshev.pi_ge m)

lemma primeCounting_le_self (k : ℕ) : Nat.primeCounting k ≤ k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (k + 1)).filter Nat.Prime ⊆ Finset.Icc 1 k := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.one_lt.le, Nat.lt_succ_iff.mp hp.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

end OMA.R_OeisA238902_conjecture_1_R2_H2

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2.H2 := by
  intro n hn
  have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have h3 : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hlhs : (n.sqrt + 1) ^ 2 ≤ 2 * n := by nlinarith
  suffices h : 2 * n < Nat.primeCounting (Nat.primeCounting (n * n)) by omega
  have hreal : (2 * n : ℝ) < (Nat.primeCounting (Nat.primeCounting (n * n)) : ℝ) := by
    have hn_real : (200000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlogn4 : Real.log (n : ℝ) ^ 4 ≤ 24 * (n : ℝ) := by
      have h := OMA.R_OeisA238902_conjecture_1_R2_H2.log_pow_le_factorial_mul
        (x := (n : ℝ)) (by linarith) 4
      norm_num [Nat.factorial] at h
      exact h
    have h32 : 32 * Real.log (n : ℝ) ^ 2 < (n : ℝ) := by
      have hsq_lt : (32 * Real.log (n : ℝ) ^ 2) ^ 2 < (n : ℝ) ^ 2 := by
        nlinarith
      nlinarith
    have hnn100 : 100 ≤ n * n := by nlinarith
    have hpi1 : (n : ℝ) * (n : ℝ) / (4 * Real.log (n : ℝ)) ≤
        (Nat.primeCounting (n * n) : ℝ) := by
      have h := OMA.R_OeisA238902_conjecture_1_R2_H2.pi_ge_half_div_log hnn100
      have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) := by push_cast; rfl
      rw [hcast, Real.log_mul hn_pos.ne' hn_pos.ne'] at h
      have hring : 2 * (Real.log (n : ℝ) + Real.log (n : ℝ)) = 4 * Real.log (n : ℝ) := by ring
      rwa [hring] at h
    have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hm100_real : (100 : ℝ) ≤ (Nat.primeCounting (n * n) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (n : ℝ) * (n : ℝ) / (4 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact h1.trans hpi1
    have hm100 : 100 ≤ Nat.primeCounting (n * n) := by exact_mod_cast hm100_real
    set m := Nat.primeCounting (n * n)
    have hpi2 := OMA.R_OeisA238902_conjecture_1_R2_H2.pi_ge_half_div_log hm100
    have hm_le_nn : (m : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      have hle := OMA.R_OeisA238902_conjecture_1_R2_H2.primeCounting_le_self (n * n)
      exact_mod_cast hle
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm_le : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h := Real.log_le_log hm_pos hm_le_nn
      rw [Real.log_mul hn_pos.ne' hn_pos.ne'] at h
      linarith
    have hstep1 : (m : ℝ) / (4 * Real.log (n : ℝ)) ≤ (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      exact div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith)
    have hstep2 : (n : ℝ) * (n : ℝ) / (16 * Real.log (n : ℝ) ^ 2) ≤
        (m : ℝ) / (4 * Real.log (n : ℝ)) := by
      have h := div_le_div_of_nonneg_right hpi1 (show (0 : ℝ) ≤ 4 * Real.log (n : ℝ) by positivity)
      have hring : (n : ℝ) * (n : ℝ) / (4 * Real.log (n : ℝ)) / (4 * Real.log (n : ℝ)) =
          (n : ℝ) * (n : ℝ) / (16 * Real.log (n : ℝ) ^ 2) := by
        field_simp
        ring
      rwa [hring] at h
    have hstep3 : (2 * n : ℝ) < (n : ℝ) * (n : ℝ) / (16 * Real.log (n : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    exact hstep3.trans_le ((hstep2.trans hstep1).trans hpi2)
  exact_mod_cast hreal
