import OMAStatements.S_mo_452101

open OMA.S_mo_452101


namespace OMA.S_mo_452101

lemma summable_inv_pow_sub_pow {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hne : a ≠ b) :
    Summable (fun n : ℕ => 1 / (a ^ (n+1) - b ^ (n+1))) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · -- `a < b`
    have hsub : 0 < b - a := sub_pos.mpr hab
    have hgeom : Summable (fun n : ℕ => (1 / (b - a)) * (1 / b) ^ n) := by
      have hr : (1 / b) < 1 := (div_lt_one (zero_lt_one.trans hb)).mpr hb
      exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine Summable.of_norm_bounded hgeom ?_
    intro n
    have hpowpos : 0 < b ^ n := pow_pos (zero_lt_one.trans hb) n
    have hdenpos : 0 < b ^ (n + 1) - a ^ (n + 1) := by
      have h1 : a ^ (n+1) ≤ a * b ^ n := by
        calc
          a ^ (n+1) = a * a ^ n := by ring
          _ ≤ a * b ^ n := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt (zero_lt_one.trans ha)) hab.le n)
              (le_of_lt (zero_lt_one.trans ha))
      have h2 : a * b ^ n < b * b ^ n := by
        exact mul_lt_mul_of_pos_right hab hpowpos
      have h3 : b * b ^ n = b ^ (n+1) := by ring
      linarith
    have hle : 1 / (b ^ (n+1) - a ^ (n+1)) ≤ 1 / ((b - a) * b ^ n) := by
      have h1 : a ^ (n+1) ≤ a * b ^ n := by
        calc
          a ^ (n+1) = a * a ^ n := by ring
          _ ≤ a * b ^ n := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt (zero_lt_one.trans ha)) hab.le n)
              (le_of_lt (zero_lt_one.trans ha))
      have h3 : b * b ^ n = b ^ (n+1) := by ring
      have hden : (b - a) * b ^ n ≤ b ^ (n+1) - a ^ (n+1) := by
        nlinarith
      exact one_div_le_one_div_of_le (mul_pos hsub hpowpos) hden
    calc
      ‖1 / (a ^ (n+1) - b ^ (n+1))‖ = 1 / (b ^ (n+1) - a ^ (n+1)) := by
        rw [Real.norm_eq_abs, abs_of_neg (one_div_neg.mpr (by linarith)), one_div, one_div,
          ← inv_neg]
        congr 1
        ring
      _ ≤ 1 / ((b - a) * b ^ n) := hle
      _ = (1 / (b - a)) * (1 / b) ^ n := by
        rw [div_pow, one_pow]
        field_simp [hsub.ne', hb.ne']
  · -- `b < a`
    have hsub : 0 < a - b := sub_pos.mpr hba
    have hgeom : Summable (fun n : ℕ => (1 / (a - b)) * (1 / a) ^ n) := by
      have hr : (1 / a) < 1 := (div_lt_one (zero_lt_one.trans ha)).mpr ha
      exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine Summable.of_norm_bounded hgeom ?_
    intro n
    have hpowpos : 0 < a ^ n := pow_pos (zero_lt_one.trans ha) n
    have hdenpos : 0 < a ^ (n + 1) - b ^ (n + 1) := by
      have h1 : b ^ (n+1) ≤ b * a ^ n := by
        calc
          b ^ (n+1) = b * b ^ n := by ring
          _ ≤ b * a ^ n := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt (zero_lt_one.trans hb)) hba.le n)
              (le_of_lt (zero_lt_one.trans hb))
      have h2 : b * a ^ n < a * a ^ n := by
        exact mul_lt_mul_of_pos_right hba hpowpos
      have h3 : a * a ^ n = a ^ (n+1) := by ring
      linarith
    have hle : 1 / (a ^ (n+1) - b ^ (n+1)) ≤ 1 / ((a - b) * a ^ n) := by
      have h1 : b ^ (n+1) ≤ b * a ^ n := by
        calc
          b ^ (n+1) = b * b ^ n := by ring
          _ ≤ b * a ^ n := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt (zero_lt_one.trans hb)) hba.le n)
              (le_of_lt (zero_lt_one.trans hb))
      have h3 : a * a ^ n = a ^ (n+1) := by ring
      have hden : (a - b) * a ^ n ≤ a ^ (n+1) - b ^ (n+1) := by
        nlinarith
      exact one_div_le_one_div_of_le (mul_pos hsub hpowpos) hden
    calc
      ‖1 / (a ^ (n+1) - b ^ (n+1))‖ = 1 / (a ^ (n+1) - b ^ (n+1)) := by
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hdenpos)]
      _ ≤ 1 / ((a - b) * a ^ n) := hle
      _ = (1 / (a - b)) * (1 / a) ^ n := by
        rw [div_pow, one_pow]
        field_simp [hsub.ne', ha.ne']

/-- If `a, b > 1` and `a ≠ b`, then the real series
`∑_{n ≥ 0} 1 / |a^(n+1) - b^(n+1)|` is summable. -/

lemma summable_inv_abs_pow_sub_pow {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hne : a ≠ b) :
    Summable (fun n : ℕ => 1 / |a ^ (n+1) - b ^ (n+1)|) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have h := summable_inv_pow_sub_pow hb ha (ne_of_gt hab)
    refine h.congr ?_
    intro n
    have hsign : a ^ (n+1) - b ^ (n+1) < 0 := by
      have hpow_lt : a ^ (n+1) < b ^ (n+1) :=
        pow_lt_pow_left₀ hab (le_of_lt (zero_lt_one.trans ha)) (Nat.succ_ne_zero n)
      linarith
    rw [abs_of_neg hsign]
    congr 1
    ring
  · have h := summable_inv_pow_sub_pow ha hb hne
    refine h.congr ?_
    intro n
    have hsign : 0 < a ^ (n+1) - b ^ (n+1) := by
      have hpow_lt : b ^ (n+1) < a ^ (n+1) :=
        pow_lt_pow_left₀ hba (le_of_lt (zero_lt_one.trans hb)) (Nat.succ_ne_zero n)
      linarith
    rw [abs_of_pos hsign]

end OMA.S_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  let a : ℝ := ‖x‖
  let b : ℝ := ‖y‖
  have ha : 1 < a := hx
  have hb : 1 < b := hy
  have hne' : a ≠ b := hne
  have hsum_abs : Summable (fun i : ℕ => 1 / |a ^ (i+1) - b ^ (i+1)|) :=
    summable_inv_abs_pow_sub_pow ha hb hne'
  have hnorm : Summable (fun i : ℕ => ‖1 / (x ^ (i+1) - y ^ (i+1))‖) := by
    refine Summable.of_norm_bounded hsum_abs ?_
    intro i
    have ha0 : 0 ≤ a := le_of_lt (zero_lt_one.trans ha)
    have hb0 : 0 ≤ b := le_of_lt (zero_lt_one.trans hb)
    have hpow_ne : a ^ (i+1) ≠ b ^ (i+1) := by
      intro h
      exact hne' ((pow_left_inj₀ ha0 hb0 (Nat.succ_ne_zero i)).mp h)
    have habs_pos : 0 < |a ^ (i+1) - b ^ (i+1)| :=
      abs_pos.mpr (sub_ne_zero.mpr hpow_ne)
    have hlower : |a ^ (i+1) - b ^ (i+1)| ≤ ‖x ^ (i+1) - y ^ (i+1)‖ := by
      calc
        |a ^ (i+1) - b ^ (i+1)| = |‖x ^ (i+1)‖ - ‖y ^ (i+1)‖| := by
          rw [norm_pow, norm_pow]
        _ ≤ ‖x ^ (i+1) - y ^ (i+1)‖ := abs_norm_sub_norm_le _ _
    calc
      ‖‖1 / (x ^ (i+1) - y ^ (i+1))‖‖ = 1 / ‖x ^ (i+1) - y ^ (i+1)‖ := by
        rw [norm_norm, norm_div, norm_one]
      _ ≤ 1 / |a ^ (i+1) - b ^ (i+1)| :=
        one_div_le_one_div_of_le habs_pos hlower
  exact ⟨hnorm.of_norm, hnorm⟩
