import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1

/-! A natural-number bound with arbitrary denominator gives the required real little-o bound. -/
-- Credit: @ordinarybob
open Filter

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H2_R1.H1 := by
  intro bounds q inc primes ε pos
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have frac : (0:ℝ) < 1/ε := by positivity
  have kp : (0:ℝ) < k := frac.trans hk
  have kn : 1 ≤ k := by exact_mod_cast (show (0:ℝ)<k from kp)
  obtain ⟨D0,bound⟩ := bounds q inc primes k kn
  filter_upwards [eventually_ge_atTop D0] with D hD
  intro M
  let c := ((Finset.range M).filter (fun n => q (n+1)-q n ≤ D ∧ 3 ∣ q (n+1)-q n)).card
  have le : (k:ℝ)*(c:ℝ) ≤ D := by exact_mod_cast bound D hD M
  have scale : (1:ℝ) ≤ ε*k := by
    have := (div_lt_iff₀ pos).mp hk
    linarith
  change (c:ℝ) ≤ ε*D
  calc
    (c:ℝ) ≤ (ε*k)*c := by simpa using mul_le_mul_of_nonneg_right scale (show (0:ℝ) ≤ c by positivity)
    _ = ε*(k*c) := mul_assoc _ _ _
    _ ≤ ε*D := mul_le_mul_of_nonneg_left le pos.le

