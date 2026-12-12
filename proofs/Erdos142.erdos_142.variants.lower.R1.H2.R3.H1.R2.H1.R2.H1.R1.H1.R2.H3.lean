import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2

-- Credit: @ywd05
-- A single character reproduces the indicator exactly. Its cyclic variation
-- is at most p. For p <= 12q, a logarithmic bound follows from log 2 < 3/4.

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2.H3 := by
  classical
  intro K D p q hp A hK hD hq hple
  let bit : ZMod p → ℕ := fun x => if x ∈ A then 1 else 0
  let V : ℕ := hammingDist bit (fun x => bit (x + 1))
  have hV : V ≤ p := by
    simpa only [V, ZMod.card] using
      (hammingDist_le_card_fintype (x := bit) (y := fun x => bit (x + 1)))
  have hqnat : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hbase : 1 ≤ 2 + Real.log (q : ℝ) := by linarith
  have hpow : 2 + Real.log (q : ℝ) ≤ (2 + Real.log (q : ℝ)) ^ D := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
    rw [pow_succ]
    have hd : 1 ≤ (2 + Real.log (q : ℝ)) ^ d := one_le_pow₀ hbase
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hd (show 0 ≤ 2 + Real.log (q : ℝ) by linarith)
  have hscale : 3 * (2 + Real.log (q : ℝ)) ≤
      K * (2 + Real.log (q : ℝ)) ^ D := by
    calc
      3 * (2 + Real.log (q : ℝ)) ≤ 3 * (2 + Real.log (q : ℝ)) ^ D :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ K * (2 + Real.log (q : ℝ)) ^ D :=
        mul_le_mul_of_nonneg_right hK (by positivity)
  have hsmall : 2 ≤ K * (2 + Real.log (q : ℝ)) ^ D := by linarith
  have hVq : V + 1 ≤ 13 * q := by omega
  have hN : 12 * q * (V + 1) ≤ 256 * q ^ 2 := by
    calc
      12 * q * (V + 1) ≤ 12 * q * (13 * q) := Nat.mul_le_mul_left _ hVq
      _ = 156 * q ^ 2 := by ring
      _ ≤ 256 * q ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have hNR : ((12 * q * (V + 1) : ℕ) : ℝ) ≤ 256 * (q : ℝ) ^ 2 := by
    exact_mod_cast hN
  have hconst : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 8 using 1 <;> norm_num
  have hlog : Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤
      3 * (2 + Real.log (q : ℝ)) := by
    calc
      Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤ Real.log (256 * (q : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hNR
      _ = 8 * Real.log 2 + 2 * Real.log (q : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hqpos.ne'), hconst, Real.log_pow] <;>
          norm_num
      _ ≤ 3 * (2 + Real.log (q : ℝ)) := by linarith [Real.log_two_lt_d9]
  refine ⟨1, (fun _ => 1), (fun _ => bit), (fun v => v 0), ?_, ?_, ?_⟩
  · simp [bit]
  · norm_num only [Nat.cast_one]
    exact hsmall
  · simpa only [Fin.sum_univ_one] using hlog.trans hscale
