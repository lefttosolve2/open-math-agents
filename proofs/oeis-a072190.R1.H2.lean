import OMAReductions.R_oeis_a072190_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

-- Step oeis-a072190.R1.H2: hypothesis H2 of reduction oeis-a072190.R1
-- Credit: @bobcy2015
-- H2 := 0 < ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  unfold OMA.R_oeis_a072190_R1.H2
  let a : Nat.Primes → ℝ := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 1))
  have ha_pos : ∀ p, 0 < a p := by
    intro p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    dsimp [a]
    exact div_pos zero_lt_one (mul_pos hp0 hp1)
  have ha_summable : Summable a := by
    have hbound : ∀ p : Nat.Primes, a p ≤ 2 / (p : ℝ) ^ 2 := by
      intro p
      have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      dsimp [a]
      apply (div_le_div_iff₀ (mul_pos hp0 hp1) (sq_pos_of_pos hp0)).2
      nlinarith
    have hbase : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv, mul_comm, mul_one] using
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
    exact (hbase.subtype (fun n : ℕ => n.Prime)).of_nonneg_of_le
      (fun p => (ha_pos p).le) hbound
  have hfactor : ∀ p : Nat.Primes,
      0 < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have ha : a p < 1 := by
      dsimp [a]
      apply (div_lt_one (mul_pos hp0 hp1)).2
      nlinarith
    dsimp [a] at ha
    linarith
  have hlog : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    have h := Real.summable_log_one_add_of_summable
      (f := fun p : Nat.Primes => -a p) ha_summable.neg
    apply h.congr
    intro p
    dsimp [a]
    simp only [sub_eq_add_neg]
  rw [← Real.rexp_tsum_eq_tprod hfactor hlog]
  exact Real.exp_pos _

