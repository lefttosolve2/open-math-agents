import OMAStatements.S_mo_275775

namespace OMA.P_mo_275775

open OMA.S_mo_275775 Real Filter
open scoped Topology

theorem power_eq (m : ℕ) :
    power m = 4 * exp (-(6 * log 4 / ((m:ℝ) * ((m:ℝ) + 1)))) := by
  unfold power charge
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [show log 4 * (1 - 6 / ((m:ℝ) * ((m:ℝ) + 1))) =
      log 4 + -(6 * log 4 / ((m:ℝ) * ((m:ℝ) + 1))) by ring]
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 4)]

theorem beraha_eq (m : ℕ) :
    berahaNext m = 4 - 4 * sin (π / ((m:ℝ) + 1)) ^ 2 := by
  unfold berahaNext
  rw [cos_sq']
  ring

theorem diff_eq (m : ℕ) :
    power m - berahaNext m =
      4 * (sin (π / ((m:ℝ) + 1)) ^ 2 - (1 - exp (-(6 * log 4 / ((m:ℝ) * ((m:ℝ) + 1)))))) := by
  rw [power_eq, beraha_eq]
  ring

theorem exp_neg_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ exp (-y) := by
  have habs : |(-y)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := Real.exp_bound habs (n := 5) (by norm_num)
  have hsum : ∑ i ∈ Finset.range 5, (-y) ^ i / (i.factorial : ℝ) =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hsum, abs_neg, abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).1
  have h4 : 0 ≤ y ^ 4 := by positivity
  have h5 : y ^ 5 ≤ y ^ 4 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  norm_num at h2
  linarith

theorem pi_gt : (31415 / 10000 : ℝ) < π := by
  have := Real.pi_gt_d4
  norm_num at this ⊢
  linarith

theorem log4_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem log4_lt : log 4 < 13863 / 10000 := by
  have := Real.log_two_lt_d9
  norm_num at this
  rw [log4_eq]
  linarith

theorem log4_pos : 0 < log 4 := Real.log_pos (by norm_num)

theorem poly_pos (k : ℕ) :
    0 < (31415 / 10000 : ℝ) ^ 2 * (6 * ((k:ℝ) + 5) ^ 2 - (31415 / 10000) ^ 2) ^ 2 * ((k:ℝ) + 5 - 1) ^ 3
      - 216 * (13863 / 10000) * ((k:ℝ) + 5) ^ 5 * ((k:ℝ) + 5 - 1) ^ 2
      + 648 * (13863 / 10000) ^ 2 * ((k:ℝ) + 5) ^ 4 * ((k:ℝ) + 5 - 1)
      - 1296 * (13863 / 10000) ^ 3 * ((k:ℝ) + 5) ^ 3 := by
  ring_nf
  positivity


theorem strict_core (s : ℝ) (k : ℕ) (hk : s = (k:ℝ) + 5) :
    1 - exp (-(6 * log 4 / ((s - 1) * s))) < sin (π / s) ^ 2 := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hs : 5 ≤ s := by rw [hk]; linarith
  have hpπ := pi_gt
  have hπ4 : π < 3.1416 := Real.pi_lt_d4
  have hL := log4_lt
  have hL0 := log4_pos
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hx0 : 0 ≤ π / s := div_nonneg pi_pos.le hs0.le
  have hx1 : π / s ≤ 1 := by
    rw [div_le_one hs0]
    norm_num at hπ4
    linarith
  have hq0 : 0 < 31415 / 10000 / s := by positivity
  have hqx : 31415 / 10000 / s ≤ π / s := div_le_div_of_nonneg_right hpπ.le hs0.le
  have hq1 : 31415 / 10000 / s ≤ 1 := le_trans hqx hx1
  have hq3 : (31415 / 10000 / s) ^ 3 ≤ 31415 / 10000 / s := by
    have := pow_le_pow_of_le_one hq0.le hq1 (show 1 ≤ 3 by norm_num)
    simpa using this
  have ha0 : 0 < 31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6 := by linarith
  have hid1 : (π / s - (π / s) ^ 3 / 6) - (31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6) =
      (π / s - 31415 / 10000 / s) *
        (1 - ((π / s) ^ 2 + (π / s) * (31415 / 10000 / s) + (31415 / 10000 / s) ^ 2) / 6) := by
    ring
  have hf1 : 0 ≤ 1 - ((π / s) ^ 2 + (π / s) * (31415 / 10000 / s) + (31415 / 10000 / s) ^ 2) / 6 := by
    have e1 : (π / s) ^ 2 ≤ 1 := by nlinarith
    have e2 : (π / s) * (31415 / 10000 / s) ≤ 1 := by nlinarith
    have e3 : (31415 / 10000 / s) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hax : 31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6 ≤ π / s - (π / s) ^ 3 / 6 := by
    have := mul_nonneg (sub_nonneg.mpr hqx) hf1
    linarith
  have hsin : 31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6 ≤ sin (π / s) :=
    le_trans hax (sin_ge_sub_cube hx0)
  have hsin2 : (31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6) ^ 2 ≤ sin (π / s) ^ 2 :=
    pow_le_pow_left₀ ha0.le hsin 2
  have hN : 20 ≤ (s - 1) * s := by nlinarith
  have hN0 : 0 < (s - 1) * s := by linarith
  have hy0 : 0 ≤ 6 * log 4 / ((s - 1) * s) := by positivity
  have hyY : 6 * log 4 / ((s - 1) * s) ≤ 6 * (13863 / 10000) / ((s - 1) * s) :=
    div_le_div_of_nonneg_right (by linarith) hN0.le
  have hY1 : 6 * (13863 / 10000) / ((s - 1) * s) ≤ 1 := by
    rw [div_le_one hN0]
    linarith
  have hexp := exp_neg_ge hy0 (le_trans hyY hY1)
  have hid2 : (6 * (13863 / 10000) / ((s - 1) * s) - (6 * (13863 / 10000) / ((s - 1) * s)) ^ 2 / 2
        + (6 * (13863 / 10000) / ((s - 1) * s)) ^ 3 / 6) -
      (6 * log 4 / ((s - 1) * s) - (6 * log 4 / ((s - 1) * s)) ^ 2 / 2
        + (6 * log 4 / ((s - 1) * s)) ^ 3 / 6) =
      (6 * (13863 / 10000) / ((s - 1) * s) - 6 * log 4 / ((s - 1) * s)) *
        (1 - (6 * (13863 / 10000) / ((s - 1) * s) + 6 * log 4 / ((s - 1) * s)) / 2 +
          ((6 * (13863 / 10000) / ((s - 1) * s)) ^ 2 +
            (6 * (13863 / 10000) / ((s - 1) * s)) * (6 * log 4 / ((s - 1) * s)) +
            (6 * log 4 / ((s - 1) * s)) ^ 2) / 6) := by
    ring
  have hf2 : 0 ≤ 1 - (6 * (13863 / 10000) / ((s - 1) * s) + 6 * log 4 / ((s - 1) * s)) / 2 +
          ((6 * (13863 / 10000) / ((s - 1) * s)) ^ 2 +
            (6 * (13863 / 10000) / ((s - 1) * s)) * (6 * log 4 / ((s - 1) * s)) +
            (6 * log 4 / ((s - 1) * s)) ^ 2) / 6 := by
    have e1 : 0 ≤ (6 * (13863 / 10000) / ((s - 1) * s)) ^ 2 := by positivity
    have e2 : 0 ≤ (6 * (13863 / 10000) / ((s - 1) * s)) * (6 * log 4 / ((s - 1) * s)) := by
      positivity
    have e3 : 0 ≤ (6 * log 4 / ((s - 1) * s)) ^ 2 := by positivity
    linarith
  have hmono := mul_nonneg (sub_nonneg.mpr hyY) hf2
  have hP := poly_pos k
  rw [← hk] at hP
  have hden : 0 < 36 * s ^ 6 * (s - 1) ^ 3 := by positivity
  have hid3 : (31415 / 10000 / s - (31415 / 10000 / s) ^ 3 / 6) ^ 2 -
      (6 * (13863 / 10000) / ((s - 1) * s) - (6 * (13863 / 10000) / ((s - 1) * s)) ^ 2 / 2
        + (6 * (13863 / 10000) / ((s - 1) * s)) ^ 3 / 6) =
      ((31415 / 10000 : ℝ) ^ 2 * (6 * s ^ 2 - (31415 / 10000) ^ 2) ^ 2 * (s - 1) ^ 3
        - 216 * (13863 / 10000) * s ^ 5 * (s - 1) ^ 2
        + 648 * (13863 / 10000) ^ 2 * s ^ 4 * (s - 1)
        - 1296 * (13863 / 10000) ^ 3 * s ^ 3) / (36 * s ^ 6 * (s - 1) ^ 3) := by
    field_simp
    ring
  have hkey := div_pos hP hden
  rw [← hid3] at hkey
  linarith

theorem strict (m : ℕ) (hm : 4 ≤ m) : berahaNext m < power m := by
  have hd := diff_eq m
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 4 := ⟨m - 4, by omega⟩
  have hs : ((m:ℝ) + 1) = (k:ℝ) + 5 := by rw [hk]; push_cast; ring
  have hc := strict_core ((m:ℝ) + 1) k hs
  rw [show ((m:ℝ) + 1 - 1) = (m:ℝ) by ring] at hc
  linarith

theorem eq_two : berahaNext 2 = power 2 := by
  norm_num [berahaNext, power, charge, cos_pi_div_three]

theorem four_rpow_half : (4:ℝ) ^ ((1:ℝ) / 2) = 2 := by
  rw [show (4:ℝ) = 2 ^ (2:ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem eq_three : berahaNext 3 = power 3 := by
  have h1 : charge 3 = 1 / 2 := by norm_num [charge]
  have h2 : (π / (((3:ℕ):ℝ) + 1)) = π / 4 := by norm_num
  unfold berahaNext power
  rw [h1, h2, cos_pi_div_four, four_rpow_half, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem part_one (m : ℕ) (hm : 2 ≤ m) :
    berahaNext m ≤ power m ∧ (berahaNext m = power m ↔ m = 2 ∨ m = 3) := by
  rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with h | h | h
  · subst h
    exact ⟨eq_two.le, by simp [eq_two]⟩
  · subst h
    exact ⟨eq_three.le, by simp [eq_three]⟩
  · have hlt := strict m h
    refine ⟨hlt.le, ?_⟩
    constructor
    · intro he
      exact absurd he (ne_of_lt hlt)
    · rintro (h2 | h3) <;> omega

theorem lower_core (s : ℝ) (hs : 4 ≤ s) :
    4 * (π ^ 2 - 6 * log 4) - 4 * π ^ 2 * (1 / s) - 4 / 3 * π ^ 4 * (1 / s) ^ 2 ≤
      (s - 1) * s * (4 * (sin (π / s) ^ 2 - (1 - exp (-(6 * log 4 / ((s - 1) * s)))))) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hN : 0 < (s - 1) * s := mul_pos hs1 hs0
  have hx0 : 0 ≤ π / s := div_nonneg pi_pos.le hs0.le
  have hxs : π / s ≤ 1 := by
    rw [div_le_one hs0]
    linarith [pi_lt_d2]
  have hsin := sin_ge_sub_cube hx0
  have hc : (π / s) ^ 3 ≤ π / s := by
    have := pow_le_pow_of_le_one hx0 hxs (show 1 ≤ 3 by norm_num)
    simpa using this
  have hpos : 0 ≤ π / s - (π / s) ^ 3 / 6 := by linarith
  have hsq : (π / s - (π / s) ^ 3 / 6) ^ 2 ≤ sin (π / s) ^ 2 := pow_le_pow_left₀ hpos hsin 2
  have hexp := one_sub_le_exp_neg (6 * log 4 / ((s - 1) * s))
  have key : (s - 1) * s * (4 * ((π / s - (π / s) ^ 3 / 6) ^ 2 - 6 * log 4 / ((s - 1) * s))) =
      4 * (π ^ 2 - 6 * log 4) - 4 * π ^ 2 * (1 / s) - 4 / 3 * π ^ 4 * (s - 1) / s ^ 3 +
        π ^ 6 * (s - 1) / (9 * s ^ 5) := by
    field_simp
    ring
  have h4 : 4 / 3 * π ^ 4 * (1 / s) ^ 2 - 4 / 3 * π ^ 4 * (s - 1) / s ^ 3 =
      4 / 3 * π ^ 4 / s ^ 3 := by
    field_simp
    ring
  have h4' : 0 ≤ 4 / 3 * π ^ 4 / s ^ 3 := by positivity
  have h6 : 0 ≤ π ^ 6 * (s - 1) / (9 * s ^ 5) := by positivity
  have hmono : (s - 1) * s * (4 * ((π / s - (π / s) ^ 3 / 6) ^ 2 - 6 * log 4 / ((s - 1) * s))) ≤
      (s - 1) * s * (4 * (sin (π / s) ^ 2 - (1 - exp (-(6 * log 4 / ((s - 1) * s)))))) := by
    apply mul_le_mul_of_nonneg_left _ hN.le
    linarith
  linarith

theorem upper_core (s : ℝ) (hs : 4 ≤ s) :
    (s - 1) * s * (4 * (sin (π / s) ^ 2 - (1 - exp (-(6 * log 4 / ((s - 1) * s)))))) ≤
      4 * (π ^ 2 - 6 * log 4) + 144 * log 4 ^ 2 * (1 / s) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hN : 0 < (s - 1) * s := mul_pos hs1 hs0
  have hsin : sin (π / s) ^ 2 ≤ (π / s) ^ 2 := sin_sq_le_sq
  have hL := log4_lt
  have hL0 := log4_pos
  have hy0 : 0 ≤ 6 * log 4 / ((s - 1) * s) := by positivity
  have hy1 : 6 * log 4 / ((s - 1) * s) ≤ 1 := by
    rw [div_le_one hN]
    nlinarith
  have hab := Real.abs_exp_sub_one_sub_id_le (x := -(6 * log 4 / ((s - 1) * s)))
    (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
  have hexp := (abs_le.mp hab).2
  have key : (s - 1) * s * (4 * ((π / s) ^ 2 - (6 * log 4 / ((s - 1) * s) -
      (6 * log 4 / ((s - 1) * s)) ^ 2))) =
      4 * (π ^ 2 - 6 * log 4) - 4 * π ^ 2 * (1 / s) + 144 * log 4 ^ 2 / ((s - 1) * s) := by
    field_simp
    ring
  have hle : 144 * log 4 ^ 2 / ((s - 1) * s) ≤ 144 * log 4 ^ 2 * (1 / s) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) hs0
    nlinarith
  have hmono : (s - 1) * s * (4 * (sin (π / s) ^ 2 - (1 - exp (-(6 * log 4 / ((s - 1) * s)))))) ≤
      (s - 1) * s * (4 * ((π / s) ^ 2 - (6 * log 4 / ((s - 1) * s) -
        (6 * log 4 / ((s - 1) * s)) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ hN.le
    have : (-(6 * log 4 / ((s - 1) * s))) ^ 2 = (6 * log 4 / ((s - 1) * s)) ^ 2 := by ring
    linarith
  have h4 : 0 ≤ 4 * π ^ 2 * (1 / s) := by positivity
  linarith

theorem part_two :
    Tendsto (fun m : ℕ => (m:ℝ) * (m + 1) * (power m - berahaNext m)) atTop
      (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
  have ht : Tendsto (fun m : ℕ => 1 / ((m:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hg : Tendsto (fun m : ℕ => 4 * (π ^ 2 - 6 * log 4) - 4 * π ^ 2 * (1 / ((m:ℝ) + 1)) -
      4 / 3 * π ^ 4 * (1 / ((m:ℝ) + 1)) ^ 2) atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
    have h := ((tendsto_const_nhds (x := 4 * (π ^ 2 - 6 * log 4))).sub
      (ht.const_mul (4 * π ^ 2))).sub ((ht.pow 2).const_mul (4 / 3 * π ^ 4))
    simpa using h
  have hh : Tendsto (fun m : ℕ => 4 * (π ^ 2 - 6 * log 4) + 144 * log 4 ^ 2 * (1 / ((m:ℝ) + 1)))
      atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
    have h := (tendsto_const_nhds (x := 4 * (π ^ 2 - 6 * log 4))).add
      (ht.const_mul (144 * log 4 ^ 2))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have hm1 : (3:ℝ) ≤ m := by exact_mod_cast hm
    have h := lower_core ((m:ℝ) + 1) (by linarith)
    rw [show (m:ℝ) + 1 - 1 = (m:ℝ) by ring] at h
    rw [diff_eq]
    exact h
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have hm1 : (3:ℝ) ≤ m := by exact_mod_cast hm
    have h := upper_core ((m:ℝ) + 1) (by linarith)
    rw [show (m:ℝ) + 1 - 1 = (m:ℝ) by ring] at h
    rw [diff_eq]
    exact h

end OMA.P_mo_275775

theorem OMA.solution : type_of% @OMA.S_mo_275775.main :=
  ⟨OMA.P_mo_275775.part_one, OMA.P_mo_275775.part_two⟩
