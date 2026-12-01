import OMAStatements.S_mo_250339

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  let q : ℝ := 1 / b
  have hq : 0 < q := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hb)) (2 * a))
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  change ‖a ^ (n + 1) * q ^ (2 ^ (n + 1))‖ ≤ (1 / 2 : ℝ) * ‖a ^ n * q ^ (2 ^ n)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow : N ≤ 2 ^ n := hn.trans (Nat.lt_two_pow_self (n := n)).le
  have hab : 2 * a ≤ b ^ (2 ^ n) := hN _ hpow
  have hqle : a * q ^ (2 ^ n) ≤ 1 / 2 := by
    dsimp [q]
    rw [one_div_pow]
    have hpos : 0 < b ^ (2 ^ n) := by positivity
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      _ = (2 * a) / b ^ (2 ^ n) := by ring
      _ ≤ 1 := (div_le_one hpos).2 hab
  rw [pow_succ a, pow_succ (2 : ℕ), Nat.mul_two, pow_add]
  calc
    _ = (a * q ^ (2 ^ n)) * (a ^ n * q ^ (2 ^ n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hqle (by positivity)
