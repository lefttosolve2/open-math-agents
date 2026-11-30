import OMAStatements.S_mo_250339
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  let q : ℝ := 1 / b
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < q := one_div_pos.mpr hb0
  have hq1 : q < 1 := by
    dsimp [q]
    exact (div_lt_one hb0).mpr hb
  let f : ℕ → ℝ := fun i => a ^ i * q ^ (2 ^ i)
  have hfpos : ∀ i, 0 < f i := by
    intro i
    exact mul_pos (pow_pos ha0 _) (pow_pos hq0 _)
  have hmul : ∀ i, f (i+1) = (a * q ^ (2^i)) * f i := by
    intro i
    change a ^ (i+1) * q ^ (2^(i+1)) = (a * q^(2^i)) * (a^i * q^(2^i))
    have he : 2 ^ (i+1) = 2^i+2^i := by
      rw [pow_succ]
      omega
    rw [pow_succ, he, pow_add]
    ring
  have h2 : Filter.Tendsto (fun i : ℕ => 2 ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hq : Filter.Tendsto (fun i : ℕ => q ^ (2 ^ i)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1).comp h2
  have hrat : Filter.Tendsto (fun i : ℕ => ‖f (i+1)‖ / ‖f i‖) atTop (nhds (0 : ℝ)) := by
    have heq : ∀ i, ‖f (i+1)‖ / ‖f i‖ = a * q ^ (2^i) := by
      intro i
      simp only [Real.norm_eq_abs, abs_of_pos (hfpos _)]
      rw [hmul]
      apply (div_eq_iff (ne_of_gt (hfpos i))).mpr
      ring
    simp_rw [heq]
    convert tendsto_const_nhds.mul hq using 1 <;> simp
  have hsum : Summable f :=
    summable_of_ratio_test_tendsto_lt_one (by norm_num : (0 : ℝ) < 1)
      (Filter.Eventually.of_forall (fun i => ne_of_gt (hfpos i))) hrat
  exact hsum
