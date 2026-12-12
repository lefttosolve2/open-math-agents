import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1
-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R10.H1.R2.H1.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R10.H1.R2.H1.R2.H2.lean (via LTS Wiki)

/-! A dyadic bound for the increment of the cubed natural logarithm. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1.H2 := by
  intro x
  by_cases hz : x = 0
  · subst x
    norm_num
  have hx : 0 < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  let m := x.log2
  let M := (m : ℝ) + 1
  let a := Real.log (x : ℝ)
  let b := Real.log ((x : ℝ) + 1)
  have ha : 0 ≤ a := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hz)
  have hab : a ≤ b := Real.log_le_log hx (by linarith)
  have hlow : (2 : ℝ) ^ m ≤ x := by exact_mod_cast Nat.log2_self_le hz
  have hhigh : (x : ℝ) + 1 ≤ 2 ^ (m + 1) := by
    exact_mod_cast Nat.succ_le_of_lt ((Nat.log2_lt hz).mp (Nat.lt_succ_self m))
  have hb : b ≤ M := calc
    b ≤ Real.log (2 ^ (m + 1) : ℝ) := Real.log_le_log (by positivity) hhigh
    _ = M * Real.log 2 := by simp [M, Real.log_pow]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]) (by dsimp [M]; positivity)
    _ = M := mul_one _
  have hd : b - a ≤ 1 / (2 : ℝ) ^ m := calc
    b - a = Real.log (((x : ℝ) + 1) / x) := (Real.log_div (by positivity) hx.ne').symm
    _ ≤ ((x : ℝ) + 1) / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 1 / x := by field_simp <;> ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hlow
  have hq : b * b + a * b + a * a ≤ 10 * M ^ 2 := by
    have hb0 := ha.trans hab
    have haM := hab.trans hb
    nlinarith [mul_self_le_mul_self hb0 hb, mul_self_le_mul_self ha haM,
      mul_le_mul haM hb hb0 (ha.trans haM), sq_nonneg M]
  simp only [Nat.cast_add, Nat.cast_one]
  change b ^ 3 - a ^ 3 ≤ 10 * M ^ 2 / 2 ^ m
  calc
    _ = (b - a) * (b * b + a * b + a * a) := by ring
    _ ≤ (1 / (2 : ℝ) ^ m) * (10 * M ^ 2) :=
      mul_le_mul hd hq (by have := ha.trans hab; positivity) (by positivity)
    _ = _ := by ring
