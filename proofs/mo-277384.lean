import OMAStatements.S_mo_277384

open OMA.S_mo_277384 Set Real

namespace OMA.P_mo_277384

noncomputable def a (t : ℝ) := 1 / t ^ 2

lemma swap_bound {f : ℝ → ℝ} {s t C : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
      |f v - f u| ≤ C * (v - u) ^ (2 / 3 : ℝ))
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - f s| ≤ C * |t - s| ^ (2 / 3 : ℝ) := by
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using h s hs t ht hst
  · rw [abs_sub_comm (f t), abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h t ht s hs hts

lemma mul_diff_bound {u v x y A B : ℝ} (hu : 0 ≤ u) (hy : |y| ≤ 1)
    (hv : |v - u| ≤ A) (hx : u * |y - x| ≤ B) :
    |v * y - u * x| ≤ A + B := by
  rw [show v * y - u * x = (v - u) * y + u * (y - x) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hv
  · simpa [abs_mul, abs_of_nonneg hu] using hx

lemma angle_bound {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s ^ 2 * |a t - a s| ≤ 2 * (t - s) / t := by
  have ht : 0 < t := hs.trans_le hst
  have hsq : s ^ 2 ≤ t ^ 2 := by gcongr
  have ha : a t ≤ a s := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
  rw [abs_of_nonpos (sub_nonpos.mpr ha)]
  unfold a
  apply (le_div_iff₀ ht).2
  have he : s ^ 2 * -(1 / t ^ 2 - 1 / s ^ 2) * t = (t ^ 2 - s ^ 2) / t := by
    field_simp <;> ring
  rw [he]
  apply (div_le_iff₀ ht).2
  nlinarith [sq_nonneg (t - s)]

lemma trig_holder (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hl : ∀ x y, |g x - g y| ≤ |x - y|)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |t ^ 2 * g (a t) - s ^ 2 * g (a s)| ≤ 4 * |t - s| ^ (2 / 3 : ℝ) := by
  apply swap_bound (f := fun u => u ^ 2 * g (a u)) ?_ hs ht
  clear s t hs ht
  intro s hs t ht hst
  have h : 0 ≤ t - s := sub_nonneg.mpr hst
  let r := (t - s) ^ (1 / 3 : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg h _
  have hr3 : r ^ (3 : ℕ) = t - s := by
    rw [show r ^ (3 : ℕ) = (t - s) ^ ((1 / 3 : ℝ) * (3 : ℕ)) from
      (Real.rpow_mul_natCast h (1 / 3) 3).symm]
    norm_num
  have hr2 : r ^ (2 : ℕ) = (t - s) ^ (2 / 3 : ℝ) := by
    rw [show r ^ (2 : ℕ) = (t - s) ^ ((1 / 3 : ℝ) * (2 : ℕ)) from
      (Real.rpow_mul_natCast h (1 / 3) 2).symm]
    norm_num
  rw [← hr2, show (4 : ℝ) * r ^ 2 = 2 * r ^ 2 + 2 * r ^ 2 by ring]
  apply mul_diff_bound (sq_nonneg _) (hg _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs.1 hst 2))]
    have hsmall : r ≤ 1 := by
      dsimp [r]
      exact Real.rpow_le_one h (by linarith [hs.1, ht.2]) (by norm_num)
    nlinarith [mul_nonneg h (show 0 ≤ 2 - (t + s) by linarith [hs.2, ht.2]),
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hsmall)]
  · by_cases hsr : s ≤ r
    · calc
        _ ≤ s ^ 2 * 2 := mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hg (a t), hg (a s)])) (sq_nonneg _)
        _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hsr 2) (by norm_num)
        _ = _ := mul_comm ..
    · by_cases hs0 : s = 0
      · simp [hs0, sq_nonneg]
      have hspos := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      calc
        _ ≤ s ^ 2 * |a t - a s| := mul_le_mul_of_nonneg_left (hl ..) (sq_nonneg _)
        _ ≤ 2 * (t - s) / t := angle_bound hspos hst
        _ ≤ _ := (div_le_iff₀ (hspos.trans_le hst)).2 (by
          nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ t - r by linarith)])

noncomputable def c (t : ℝ) := Real.cos (a t)
noncomputable def s (t : ℝ) := Real.sin (a t)
noncomputable def w₁ (t : ℝ) := t ^ 2 * c t
noncomputable def w₂ (t : ℝ) := t ^ 2 * s t

lemma w₁_bound {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |w₁ v - w₁ u| ≤ 4 * |v - u| ^ (2 / 3 : ℝ) :=
  trig_holder Real.cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le hu hv

lemma w₂_bound {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |w₂ v - w₂ u| ≤ 4 * |v - u| ^ (2 / 3 : ℝ) :=
  trig_holder Real.sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le hu hv

lemma fourth_bound {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |v ^ 4 - u ^ 4| ≤ 4 * |v - u| := by
  have hu0 := hu.1
  have hv0 := hv.1
  rw [show v ^ 4 - u ^ 4 = (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 by positivity)]
  rw [mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) : x ^ n ≤ 1 :=
    pow_le_one₀ hx.1 hx.2
  linarith [hp v hv 3, hp u hu 3, mul_le_one₀ (hp v hv 2) hu.1 hu.2,
    mul_le_one₀ hv.2 (sq_nonneg u) (hp u hu 2)]

noncomputable def q (t x : ℝ) := max 0 (min (x - 1) (t ^ 4))

lemma q_le (t x : ℝ) : q t x ≤ t ^ 4 := max_le (by positivity) (min_le_right ..)

lemma q_diff (u v x y : ℝ) :
    |q v y - q u x| ≤ max |y - x| |v ^ 4 - u ^ 4| := by
  unfold q
  have he : y - 1 - (x - 1) = y - x := by ring
  exact (abs_max_sub_max_le_max ..).trans (max_le
    (by simp) (by simpa only [he] using abs_min_sub_min_le_max (y - 1) (v ^ 4) (x - 1) (u ^ 4)))

lemma coeff_ordered (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hl : ∀ x y, |g x - g y| ≤ |x - y|)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) (x : ℝ) :
    |q v x * g (a v) - q u x * g (a u)| ≤ 6 * (v - u) := by
  rw [show (6 : ℝ) * (v-u) = 4 * (v-u) + 2 * (v-u) by ring]
  apply mul_diff_bound (show 0 ≤ q u x from le_max_left ..) (hg _)
  · simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
      (q_diff u v x x).trans (max_le (by simp) (fourth_bound hu hv))
  · have h : 0 ≤ v - u := sub_nonneg.mpr huv
    rcases eq_or_lt_of_le hu.1 with h0 | hp
    · have hz : q u x = 0 := le_antisymm (by simpa [← h0] using q_le u x) (le_max_left ..)
      rw [hz, zero_mul]
      linarith
    have hvp := hp.trans_le huv
    calc
      _ ≤ u ^ 4 * |a v - a u| :=
        mul_le_mul (q_le ..) (hl ..) (abs_nonneg _) (by positivity)
      _ = u ^ 2 * (u ^ 2 * |a v - a u|) := by ring
      _ ≤ u ^ 2 * (2 * (v - u) / v) := mul_le_mul_of_nonneg_left (angle_bound hp huv) (sq_nonneg _)
      _ ≤ _ := by
        have hsq : u ^ 2 ≤ v := (by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)] : u ^ 2 ≤ u).trans huv
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hvp).2 (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 * (v-u) by positivity))

lemma coeff_time (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hl : ∀ x y, |g x - g y| ≤ |x - y|)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |q v x * g (a v) - q u x * g (a u)| ≤ 6 * |v - u| := by
  rcases le_total u v with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using coeff_ordered g hg hl hu hv h x
  · rw [abs_sub_comm (q v x * g (a v)), abs_sub_comm v, abs_of_nonneg (sub_nonneg.mpr h)]
    exact coeff_ordered g hg hl hv hu h x

noncomputable def f₁ (t : ℝ) := 2 * t ^ 4 * s t
noncomputable def f₂ (t : ℝ) := -(2 * t ^ 4 * c t)
noncomputable def df₁ (t : ℝ) := 8 * t ^ 3 * s t - 4 * t * c t
noncomputable def df₂ (t : ℝ) := -(8 * t ^ 3 * c t) - 4 * t * s t

lemma deriv_angle {t : ℝ} (ht : 0 < t) : HasDerivAt a (-(2 / t ^ 3)) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht.ne')
  convert! h using 1
  norm_num
  field_simp <;> ring

lemma deriv_f₁ {t : ℝ} (ht : 0 < t) : HasDerivAt f₁ (df₁ t) t := by
  unfold f₁ df₁ s c
  convert! ((hasDerivAt_pow 4 t).const_mul 2).mul
    ((Real.hasDerivAt_sin (a t)).comp t (deriv_angle ht)) using 1
  all_goals first | rfl | (simp only [Function.comp_apply]; field_simp <;> ring)

lemma deriv_f₂ {t : ℝ} (ht : 0 < t) : HasDerivAt f₂ (df₂ t) t := by
  unfold f₂ df₂ s c
  convert! (((hasDerivAt_pow 4 t).const_mul 2).mul
    ((Real.hasDerivAt_cos (a t)).comp t (deriv_angle ht))).neg using 1
  all_goals first | rfl | (simp only [Function.comp_apply]; field_simp <;> ring)

lemma q_two (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t 2 = t ^ 4 := by
  have h := pow_le_one₀ ht.1 ht.2 (n := 4)
  simp [q, min_eq_right (show t ^ 4 ≤ (2 : ℝ) - 1 by linarith), max_eq_right (show 0 ≤ t ^ 4 by positivity)]

lemma coeff_cont (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hl : ∀ x y, |g x - g y| ≤ |x - y|) :
    ContinuousOn (fun t => t ^ 4 * g (a t)) (Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := 6)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  change |u ^ 4 * g (a u) - v ^ 4 * g (a v)| ≤ 6 * |u-v|
  rw [← q_two u hu, ← q_two v hv]
  exact coeff_time g hg hl hv hu 2

lemma ortho (t : ℝ) : f₁ t * w₁ t + f₂ t * w₂ t = 0 := by
  unfold f₁ f₂ w₁ w₂
  ring

lemma df_dot (t : ℝ) : df₁ t * w₁ t + df₂ t * w₂ t = -(4 * t ^ 3) := by
  unfold df₁ df₂ w₁ w₂
  calc
    _ = -(4 * t ^ 3) * (s t ^ 2 + c t ^ 2) := by ring
    _ = _ := by rw [show s t ^ 2 + c t ^ 2 = 1 from Real.sin_sq_add_cos_sq _, mul_one]

lemma abs_df (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |df₁ t| ≤ 12 ∧ |df₂ t| ≤ 12 := by
  have ht0 := ht.1
  have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |8 * t ^ 3 * x| + |4 * t * y| ≤ 12 := by
    rw [abs_mul _ x, abs_mul _ y, abs_of_nonneg (show 0 ≤ 8 * t ^ 3 by positivity),
      abs_of_nonneg (show 0 ≤ 4 * t by positivity)]
    linarith [mul_le_of_le_one_right (show 0 ≤ 8 * t ^ 3 by positivity) hx,
      mul_le_of_le_one_right (show 0 ≤ 4 * t by positivity) hy, ht.2]
  constructor
  · exact (abs_sub ..).trans (h _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _))
  · exact (abs_sub ..).trans (by simpa only [abs_neg, c, s] using h _ _ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))

lemma local_error {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u < v) :
    |f₁ u * (w₁ v - w₁ u) + f₂ u * (w₂ v - w₂ u) - (v ^ 4 - u ^ 4)| ≤
      96 * |v - u| ^ (2 / 3 : ℝ) * (v - u) := by
  let F := fun t => f₁ t * w₁ v + f₂ t * w₂ v + t ^ 4
  let D := fun t => df₁ t * w₁ v + df₂ t * w₂ v + 4 * t ^ 3
  have hc₁ := coeff_cont Real.sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le
  have hc₂ := coeff_cont Real.cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le
  have hF : ContinuousOn F (Icc u v) := by
    apply ContinuousOn.mono _ (Icc_subset_Icc hu.1 hv.2)
    have h1 : ContinuousOn f₁ (Icc 0 1) := by
      have h := continuousOn_const.mul hc₁ (f := fun _ : ℝ => (2 : ℝ))
      change ContinuousOn (fun t => 2 * (t ^ 4 * sin (a t))) _ at h
      change ContinuousOn (fun t => 2 * t ^ 4 * sin (a t)) _
      simpa only [mul_assoc] using h
    have h2 : ContinuousOn f₂ (Icc 0 1) := by
      have h := (continuousOn_const.mul hc₂ (f := fun _ : ℝ => (2 : ℝ))).neg
      change ContinuousOn (fun t => -(2 * (t ^ 4 * cos (a t)))) _ at h
      change ContinuousOn (fun t => -(2 * t ^ 4 * cos (a t))) _
      simpa only [mul_assoc] using h
    exact ((h1.mul continuousOn_const).add (h2.mul continuousOn_const)).add (continuous_id.pow 4).continuousOn
  have hD (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt F (D t) t := by
    have hp := hu.1.trans_lt ht.1
    convert! (((deriv_f₁ hp).mul_const (w₁ v)).add ((deriv_f₂ hp).mul_const (w₂ v))).add
      (hasDerivAt_pow 4 t) using 1 <;> norm_num [D, F]
  obtain ⟨k, hk, he⟩ := exists_hasDerivAt_eq_slope F D huv hF hD
  have hb : k ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hk.1.le, hk.2.le.trans hv.2⟩
  have hkv : |v-k| ^ (2 / 3 : ℝ) ≤ |v-u| ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hk.2.le), abs_of_nonneg (sub_nonneg.mpr huv.le)]
      linarith [hk.1]
    · norm_num
  have hbd : |D k| ≤ 96 * |v-u| ^ (2 / 3 : ℝ) := by
    have heq : D k = df₁ k * (w₁ v - w₁ k) + df₂ k * (w₂ v - w₂ k) := by
      dsimp [D]
      linarith [df_dot k]
    rw [heq]
    apply (abs_add_le ..).trans
    have h1 := mul_le_mul (abs_df k hb).1 ((w₁_bound hb hv).trans (mul_le_mul_of_nonneg_left hkv (by norm_num))) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (abs_df k hb).2 ((w₂_bound hb hv).trans (mul_le_mul_of_nonneg_left hkv (by norm_num))) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul]
    linarith
  have heq : f₁ u * (w₁ v - w₁ u) + f₂ u * (w₂ v - w₂ u) - (v ^ 4 - u ^ 4) =
      -(D k * (v-u)) := by
    rw [he, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    dsimp [F]
    linarith [ortho u, ortho v]
  rw [heq, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr huv)]
  exact mul_le_mul_of_nonneg_right (by rwa [abs_of_pos (sub_pos.mpr huv)] at hbd) (sub_nonneg.mpr huv.le)

noncomputable def e : E 1 := PiLp.single 2 0 1
noncomputable def row (u v : ℝ) : MatrixMap 1 2 :=
  u • (PiLp.proj (p := 2) (β := fun _ => ℝ) (0 : Fin 2)).smulRight e +
  v • (PiLp.proj (p := 2) (β := fun _ => ℝ) (1 : Fin 2)).smulRight e

lemma row_apply (u v : ℝ) (z : E 2) : row u v z = (u * z 0 + v * z 1) • e := by
  simp only [row, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, add_smul, mul_smul]

lemma row_sub (u v x y : ℝ) : row u v - row x y = row (u-x) (v-y) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.sub_apply, row_apply, ← sub_smul]
  congr 1
  ring

lemma row_norm (u v : ℝ) : ‖row u v‖ ≤ |u| + |v| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [row_apply, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs, add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z 0) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z 1) (abs_nonneg _)

noncomputable def sig (t : ℝ) (x : E 1) : MatrixMap 1 2 :=
  row (2 * (q t (x 0) * s t)) (-(2 * (q t (x 0) * c t)))

lemma coeff_space {g t : ℝ} (hg : |g| ≤ 1) (x y : E 1) :
    |q t (x 0) * g - q t (y 0) * g| ≤ ‖x-y‖ := by
  rw [← sub_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hg).trans ?_
  have h := q_diff t t (y 0) (x 0)
  simp only [sub_self, abs_zero, max_eq_left (abs_nonneg (x 0 - y 0))] at h
  exact h.trans (PiLp.norm_apply_le (x-y) 0)

lemma sig_admissible : Admissible (d := 1) 1 1 24 (fun _ _ => 0) sig := by
  refine ⟨measurable_const, ?_, ⟨4, ?_⟩, ?_, ?_, ?_⟩
  · have hconst (r : ℝ) : Measurable (fun _ : Icc (0 : ℝ) 1 × E 1 => r) := measurable_const
    have ht : Measurable (fun p : Icc (0 : ℝ) 1 × E 1 => (p.1 : ℝ)) :=
      continuous_subtype_val.measurable.comp measurable_fst
    have hx : Measurable (fun p : Icc (0 : ℝ) 1 × E 1 => p.2 0) :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) (0 : Fin 1)).continuous.measurable.comp measurable_snd
    have hq : Measurable (fun p : Icc (0 : ℝ) 1 × E 1 => q p.1 (p.2 0)) :=
      (hconst 0).max ((hx.sub (hconst 1)).min (ht.pow_const 4))
    have ha : Measurable (fun p : Icc (0 : ℝ) 1 × E 1 => a p.1) :=
      (hconst 1).div (ht.pow_const 2)
    have hs := (hconst 2).mul (hq.mul (Real.continuous_sin.measurable.comp ha))
    have hc := (hconst 2).mul (hq.mul (Real.continuous_cos.measurable.comp ha))
    exact (hs.smul measurable_const).add (hc.neg.smul measurable_const)
  · intro t ht x
    refine ⟨by simp, (row_norm ..).trans ?_⟩
    have h (g : ℝ) (hg : |g| ≤ 1) : |q t (x 0) * g| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ q t (x 0) from le_max_left ..)]
      exact (mul_le_of_le_one_right (show 0 ≤ q t (x 0) from le_max_left ..) hg).trans
        ((q_le ..).trans (pow_le_one₀ ht.1 ht.2))
    simp only [abs_neg, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h (s t) (Real.abs_sin_le_one (a t)), h (c t) (Real.abs_cos_le_one (a t))]
  · intro t ht x y
    simp
  · intro t ht x y
    unfold sig
    rw [row_sub]
    apply (row_norm ..).trans
    simp only [← mul_sub, neg_sub_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs := coeff_space (t := t) (g := s t) (Real.abs_sin_le_one (a t)) x y
    have hc := coeff_space (t := t) (g := c t) (Real.abs_cos_le_one (a t)) y x
    rw [norm_sub_rev y x] at hc
    linarith [norm_nonneg (x-y)]
  · intro u hu v hv x
    unfold sig
    rw [row_sub, Real.rpow_one]
    apply (row_norm ..).trans
    simp only [← mul_sub, neg_sub_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h₁ := coeff_time Real.sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le hu hv (x 0)
    have h₂ := coeff_time Real.cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le hv hu (x 0)
    rw [abs_sub_comm u v] at h₂
    change |q v (x 0) * s v - q u (x 0) * s u| ≤ _ at h₁
    change |q u (x 0) * c u - q v (x 0) * c v| ≤ _ at h₂
    linarith

noncomputable def path (t : ℝ) : E 2 := PiLp.single 2 0 (w₁ t) + PiLp.single 2 1 (w₂ t)
noncomputable def state (f : ℝ → ℝ) (t : ℝ) : E 1 := (1 + f t) • e

lemma path_holder : IsHolderPath 1 (2 / 3) path := by
  refine ⟨8, by norm_num, fun u hu v hv => ?_⟩
  unfold path
  rw [add_sub_add_comm, ← PiLp.single_sub, ← PiLp.single_sub]
  exact (norm_add_le ..).trans (by simpa only [PiLp.norm_single, Real.norm_eq_abs] using
    (show |w₁ v - w₁ u| + |w₂ v - w₂ u| ≤ _ by linarith [w₁_bound hu hv, w₂_bound hu hv]))

lemma state_holder (f : ℝ → ℝ)
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f v - f u| ≤ 4 * |v-u|) :
    IsHolderPath 1 (3 / 5) (state f) := by
  refine ⟨4, by norm_num, fun u hu v hv => ?_⟩
  rw [state, state, ← sub_smul, norm_smul, show ‖e‖ = 1 by simp [e], mul_one,
    Real.norm_eq_abs, add_sub_add_left_eq_sub]
  refine (hf u hu v hv).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h : |v-u| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.1]⟩
  conv_lhs => rw [← Real.rpow_one |v-u|]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by norm_num) (by norm_num)

lemma sig_state (t : ℝ) : sig t (state (fun u => u ^ 4) t) = row (f₁ t) (f₂ t) := by
  have hq : q t (1 + t ^ 4) = t ^ 4 := by
    unfold q
    rw [show (1 : ℝ) + t ^ 4 - 1 = t ^ 4 by ring, min_self, max_eq_right (by positivity)]
  simp [sig, state, e, hq, f₁, f₂, mul_assoc]

lemma sig_const (t : ℝ) : sig t (state (fun _ => 0) t) = 0 := by
  have hq : q t 1 = 0 := by
    simp [q, min_eq_left (show 0 ≤ t ^ 4 by positivity)]
  simp [sig, state, e, hq]
  apply ContinuousLinearMap.ext
  intro z
  rw [row_apply]
  simp

lemma young_fourth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasYoungIntegral (fun u => sig u (state (fun v => v ^ 4) u)) path t (t ^ 4 • e) := by
  intro ε hε
  let δ := (ε / 192) ^ (3 / 2 : ℝ)
  have hp : 0 < ε / 192 := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hp _
  have he : δ ^ (2 / 3 : ℝ) = ε / 192 := by
    dsimp [δ]
    rw [← Real.rpow_mul hp.le]
    norm_num
  refine ⟨δ, hδ, fun n p h0 hn hm => ?_⟩
  have hm' : Monotone (fun i => p (min i n)) := monotone_nat_of_le_succ fun i => by
    by_cases hi : i < n
    · simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using (hm i hi).1.le
    · simp [min_eq_right (by omega : n ≤ i), min_eq_right (by omega : n ≤ i+1)]
  have hpart (i : ℕ) (hi : i ≤ n) : p i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa [h0, min_eq_left hi] using hm' (Nat.zero_le i)
    · exact (show p i ≤ t by simpa [min_eq_left hi, hn] using hm' hi).trans ht.2
  let A := fun i => f₁ (p i) * (w₁ (p (i+1)) - w₁ (p i)) +
    f₂ (p i) * (w₂ (p (i+1)) - w₂ (p i))
  have hsum (g : ℝ → ℝ) : (∑ i ∈ Finset.range n, (g (p (i+1)) - g (p i))) = g t - g 0 := by
    rw [Finset.sum_range_sub (fun i => g (p i)), hn, h0]
  have hnorm : ∀ i, sig (p i) (state (fun v => v ^ 4) (p i)) (path (p (i+1)) - path (p i)) = A i • e := by
    intro i
    rw [sig_state, row_apply]
    simp [A, path, PiLp.single_eq_of_ne, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  simp_rw [hnorm]
  rw [← Finset.sum_smul, ← sub_smul, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs]
  have h4 := hsum (fun u => u ^ 4)
  change (∑ i ∈ Finset.range n, (p (i+1) ^ 4 - p i ^ 4)) = t ^ 4 - (0 : ℝ) ^ 4 at h4
  rw [zero_pow (by decide : 4 ≠ 0), sub_zero] at h4
  rw [← h4, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans_lt
  calc
    _ ≤ ∑ i ∈ Finset.range n, (ε / 2) * (p (i+1) - p i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hb := (hm i hi').1
      refine (local_error (hpart i hi'.le) (hpart (i+1) (Nat.succ_le_of_lt hi')) hb).trans ?_
      rw [abs_of_pos (sub_pos.mpr hb)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hb.le)
      have hp' := Real.rpow_le_rpow (sub_nonneg.mpr hb.le) (hm i hi').2.le (by norm_num : 0 ≤ (2 / 3 : ℝ))
      rw [he] at hp'
      linarith
    _ = (ε / 2) * t := by rw [← Finset.mul_sum, Finset.sum_range_sub p, hn, h0, sub_zero]
    _ < ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr ht.2)]

lemma positive_solution (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hh : IsHolderPath 1 (3 / 5) (state f))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral (fun u => sig u (state f u)) path t (f t • e)) :
    IsSolution 1 (3 / 5) e (fun _ _ => 0) sig path (state f) := by
  refine ⟨hh, fun t => f t • e, state f, fun _ => 0, fun t ht => ⟨hy t ht, ?_, ?_, by simp⟩⟩
  · simp [state, add_smul]
  · intro i
    have hi : i = 0 := Subsingleton.elim .. 
    subst i
    have heq : (fun u => max 0 (-(state f u 0))) '' Icc 0 t = {0} := by
      have h : (fun u => max 0 (-(state f u 0))) = fun _ => 0 := by
        funext u
        have hp := hf u
        have hz : -(state f u 0) ≤ 0 := by
          simp [state, e]
          linarith
        exact max_eq_left hz
      rw [h]
      exact (show (Icc (0 : ℝ) t).Nonempty from ⟨0, le_rfl, ht.1⟩).image_const 0
    simpa [heq] using (isLUB_singleton : IsLUB ({0} : Set ℝ) 0)

end OMA.P_mo_277384

open OMA.P_mo_277384

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277384.main) := by
  intro h
  have h₀ := positive_solution (fun _ => 0) (by simp)
    (state_holder _ (by intro; simp)) (by
      intro t ht ε hε
      refine ⟨1, by norm_num, ?_⟩
      intros
      simpa [sig_const] using hε)
  have h₁ := positive_solution (fun u => u ^ 4) (by intro; positivity)
    (state_holder _ (fun _ hu _ hv => fourth_bound hu hv)) young_fourth
  have he := h 1 2 (by decide) (by decide) 1 (3/5) (2/3) 1 24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    e (by intro i; have : i = 0 := Subsingleton.elim ..; subst i; simp [e])
    _ sig sig_admissible path (by simp [path, w₁, w₂, PiLp.single]) path_holder _ _ h₀ h₁
  have hx := congrArg (fun x : E 1 => x 0) (he (x := 1) (by norm_num))
  norm_num [state, e] at hx
