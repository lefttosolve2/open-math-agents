import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1.H1 := by
  intro h n hn
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  have hlog : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Nat.nth Nat.Prime n by omega))
  have hb := h n hn
  unfold CramerConjecture.cramerRatio primeGap
  rw [Nat.cast_sub hlt.le, div_lt_one (by positivity)]
  linarith
