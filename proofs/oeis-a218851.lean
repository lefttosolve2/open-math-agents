import OMAStatements.S_oeis_a218851

namespace OMA.X_oeis_a218851

open Real

private noncomputable def scale : ℝ := 2 * sin (1 / 2)
private noncomputable def amplitude (x : ℝ) : ℝ := x + sin x / scale
private noncomputable def lower : ℝ := 2 - 2 * cos (1 / 2)

private lemma half_lt_pi : (1 / 2 : ℝ) < π := by linarith [Real.pi_gt_three]

private lemma scale_pos : 0 < scale := by
  unfold scale
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by norm_num) half_lt_pi)

private lemma half_cos_pos : 0 < cos (1 / 2) := by
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three]

private lemma lower_pos : 0 < lower := by
  have hcos : cos (1 / 2) < cos 0 := by
    apply strictAntiOn_cos
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨by norm_num, half_lt_pi.le⟩
    · norm_num
  rw [cos_zero] at hcos
  unfold lower
  linarith

private lemma amplitude_growth (x : ℝ) : lower ≤ amplitude (x + 2) - amplitude x := by
  have hs : sin (x + 2) - sin x = 2 * cos (x + 1) * sin 1 := by
    rw [sin_sub_sin]
    rw [show (x + 2 - x) / 2 = 1 by ring, show (x + 2 + x) / 2 = x + 1 by ring]
    ring
  have hd : sin 1 = scale * cos (1 / 2) := by
    conv_lhs => rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num, sin_two_mul]
    rfl
  have hf : (sin (x + 2) - sin x) / scale = 2 * cos (x + 1) * cos (1 / 2) := by
    rw [hs, hd]
    field_simp [scale_pos.ne']
  have hc := mul_le_mul_of_nonneg_right (neg_one_le_cos (x + 1)) half_cos_pos.le
  unfold lower amplitude
  rw [sub_div] at hf
  linarith

private lemma large_gap : ∃ N : ℕ, ∀ n ≥ N,
    4 < OMA.S_oeis_a218851.sequence (n + 2) - OMA.S_oeis_a218851.sequence n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / scale) (Real.exp (4 / lower)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : 1 / scale < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNn
  have hexp : Real.exp (4 / lower) < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNn
  have hnpos : (0 : ℝ) < n := (Real.exp_pos _).trans hexp
  have hlog : 4 / lower < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hnpos).mpr hexp
  have hlogpos : 0 < Real.log (n : ℝ) := (div_pos (by norm_num) lower_pos).trans hlog
  have hscaled : 4 < lower * Real.log (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ lower_pos).mp hlog
  have hsin : -(1 / scale) ≤ sin ((n : ℝ) + 2) / scale := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_one_le_sin _) scale_pos.le
  have hpos : 0 ≤ amplitude ((n : ℝ) + 2) := by
    unfold amplitude
    linarith
  have hmono : log (n : ℝ) ≤ log ((n : ℝ) + 2) :=
    (log_lt_log hnpos (by linarith)).le
  have hgrow := mul_le_mul_of_nonneg_right (amplitude_growth n) hlogpos.le
  have hprod := mul_le_mul_of_nonneg_left hmono hpos
  have hdiff : 4 <
      amplitude ((n : ℝ) + 2) * log ((n : ℝ) + 2) - amplitude n * log (n : ℝ) := by
    linarith only [hscaled, hgrow, hprod,
      mul_sub (log (n : ℝ)) (amplitude ((n : ℝ) + 2)) (amplitude n)]
  let x := amplitude n * log (n : ℝ)
  let y := amplitude ((n : ℝ) + 2) * log ((n : ℝ) + 2)
  have hfloor : (2 : ℤ) < ⌊y⌋ - ⌊x⌋ := by
    have hy := Int.lt_floor_add_one y
    have hx := Int.floor_le x
    have hdiff' : 4 < y - x := hdiff
    exact_mod_cast (by linarith : (2 : ℝ) < (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ))
  unfold OMA.S_oeis_a218851.sequence
  push_cast
  change 4 < (2 * ⌊y⌋ + 1) - (2 * ⌊x⌋ + 1)
  omega

end OMA.X_oeis_a218851

open OMA.X_oeis_a218851 in
theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  let b (i : Fin 2) : ℕ := i.val + 1
  have hstrict : StrictMono b := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  obtain ⟨N, hN⟩ := large_gap
  apply (h 2 b (by decide) hstrict (fun i ↦ Nat.zero_lt_succ i.val))
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra! hgt
  have hg := hN n hgt
  have hpair := hn.2 (1 : Fin 2)
  change OMA.S_oeis_a218851.sequence (n + 2) = OMA.S_oeis_a218851.sequence n + 2 * 2 at hpair
  omega
