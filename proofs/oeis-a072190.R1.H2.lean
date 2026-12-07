import OMAReductions.R_oeis_a072190_R1
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

-- Step oeis-a072190.R1.H2: Artin's constant is positive. Over primes, 1/(p(p-1)) ≤ 2/p², so the
-- terms -1/(p(p-1)) are summable; hence the logs log(1 - 1/(p(p-1))) are summable, every factor is
-- in (0, 1), and the product equals exp of the sum of logs, which is positive.

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  unfold OMA.R_oeis_a072190_R1.H2
  have hp2 : ∀ p : Nat.Primes, (2 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by exact_mod_cast p.2.two_le
  have hpos : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1) := fun p => by
    have := hp2 p
    nlinarith
  have hsq : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hS : Summable (fun p : Nat.Primes => 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le (fun p => (one_div_pos.mpr (hpos p)).le) (fun p => ?_)
      ((hsq.comp_injective Subtype.val_injective).mul_left 2)
    show 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤ 2 * (1 / ((p : ℕ) : ℝ) ^ 2)
    have h2 := hp2 p
    have hq : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (hpos p) hq]
    nlinarith
  have hlog : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) :=
    (Real.summable_log_one_add_of_summable hS.neg).congr fun p => by congr 1
  have hfpos : ∀ p : Nat.Primes, 0 < 1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) := by
    intro p
    have h2 := hp2 p
    have : 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (hpos p) (by norm_num)]
      nlinarith
    linarith
  rw [← Real.rexp_tsum_eq_tprod hfpos hlog]
  exact Real.exp_pos _
