import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1
import Mathlib

open Polynomial

namespace Go3

lemma key (a : ℕ) (ha : 0 < a) : ((cyclotomic (2 * a) ℤ).eval 2).natAbs ∣ 2 ^ a + 1 := by
  have h2 : ∏ i ∈ Nat.divisors (2 * a), (cyclotomic i ℤ).eval 2 = (2 : ℤ) ^ (2 * a) - 1 := by
    have := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * a) ℤ)
    simpa [Polynomial.eval_prod] using this
  have h1 : ∏ i ∈ Nat.divisors a, (cyclotomic i ℤ).eval 2 = (2 : ℤ) ^ a - 1 := by
    have := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one ha ℤ)
    simpa [Polynomial.eval_prod] using this
  have hsub : Nat.divisors a ⊆ Nat.divisors (2 * a) :=
    Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl)
  have hsplit := Finset.prod_sdiff (f := fun i => (cyclotomic i ℤ).eval 2) hsub
  rw [h1, h2] at hsplit
  have hne : ((2 : ℤ) ^ a - 1) ≠ 0 := by
    have : (2 : ℤ) ^ a ≥ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) ha
    omega
  have hfac : (2 : ℤ) ^ (2 * a) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by ring
  rw [hfac] at hsplit
  have hprod : ∏ x ∈ Nat.divisors (2 * a) \ Nat.divisors a, (cyclotomic x ℤ).eval 2
      = (2 : ℤ) ^ a + 1 := mul_right_cancel₀ hne hsplit
  have hmem : 2 * a ∈ Nat.divisors (2 * a) \ Nat.divisors a := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, by omega⟩, fun h => ?_⟩
    have := Nat.le_of_dvd ha h.1
    omega
  have hdvd : (cyclotomic (2 * a) ℤ).eval 2 ∣ (2 : ℤ) ^ a + 1 := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun i => (cyclotomic i ℤ).eval 2) hmem
  have := Int.natAbs_dvd_natAbs.mpr hdvd
  have h3 : ((2 : ℤ) ^ a + 1).natAbs = 2 ^ a + 1 := by
    have : ((2 : ℤ) ^ a + 1) = ((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rwa [h3] at this

end Go3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H3 := by
  intro a ha
  exact Go3.key a ha
