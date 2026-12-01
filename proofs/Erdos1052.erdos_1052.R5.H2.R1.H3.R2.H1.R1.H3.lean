import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R5.H2.R1.H3.R2.H1.R1.H3
-- Credit: @soumynona-dev
--
-- X^{2a} - 1 = (X^a - 1)(X^a + 1) splits into cyclotomic factors. Cancelling
-- the factors of X^a - 1 leaves Φ_{2a} as a factor of X^a + 1, and evaluation
-- at 2 preserves the divisibility.

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H3 := by
  intro a ha
  have hdiv : a ∣ 2 * a := ⟨2, by ring⟩
  have hprod :=
    X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ hdiv (by omega : 2 * a ≠ 0)
  have hfactor :
      (X : ℤ[X]) ^ (2 * a) - 1 = ((X : ℤ[X]) ^ a - 1) * ((X : ℤ[X]) ^ a + 1) := by
    ring
  have hne : (X : ℤ[X]) ^ a - 1 ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero ha (1 : ℤ)
  have hcancel :
      ∏ x ∈ (2 * a).divisors \ a.divisors, cyclotomic x ℤ = (X : ℤ[X]) ^ a + 1 := by
    apply mul_left_cancel₀ hne
    rw [hprod, hfactor]
  have hmem : 2 * a ∈ (2 * a).divisors \ a.divisors := by
    refine Finset.mem_sdiff.mpr ⟨(2 * a).mem_divisors_self (by omega), ?_⟩
    intro h
    have hle : 2 * a ≤ a := Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors h)
    omega
  have hdvd : cyclotomic (2 * a) ℤ ∣ (X : ℤ[X]) ^ a + 1 := by
    rw [← hcancel]
    exact Finset.dvd_prod_of_mem _ hmem
  obtain ⟨g, hg⟩ := hdvd
  have heval :
      (cyclotomic (2 * a) ℤ).eval (2 : ℤ) * g.eval (2 : ℤ) = (2 : ℤ) ^ a + 1 := by
    simpa [eval_mul, eval_pow, eval_X, eval_add, eval_one] using
      (congrArg (eval (2 : ℤ)) hg).symm
  have hnat := congrArg Int.natAbs heval
  rw [Int.natAbs_mul] at hnat
  have hAbs : ((2 : ℤ) ^ a + 1).natAbs = 2 ^ a + 1 := by
    rw [show (2 : ℤ) ^ a + 1 = ↑(2 ^ a + 1) by norm_cast]
    exact Int.natAbs_natCast _
  rw [hAbs] at hnat
  exact ⟨(g.eval (2 : ℤ)).natAbs, hnat.symm⟩
