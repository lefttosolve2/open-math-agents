import OMAStatements.S_mo_99036
open OMA.S_mo_99036
open Real
namespace OMAAux_S_mo_99036
open Real
open Filter Topology MeasureTheory
theorem main_aux : ¬ ((∀ θ₁ θ₂ l : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < π → ∀ r : ℝ → ℝ, Admissible θ₁ θ₂ l r →
      J θ₁ θ₂ r ≤ J θ₁ θ₂ (fun θ => l / sin θ)) ∨
    (∀ θ₁ θ₂ l : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < π → ∀ r : ℝ → ℝ, Admissible θ₁ θ₂ l r →
      J' θ₁ θ₂ r ≤ J' θ₁ θ₂ (fun θ => l / sin θ))) := by
  intro h
  set a : ℝ := π/6 with ha
  set b : ℝ := π/3 with hb
  have hpi := pi_pos
  have ha0 : 0 < a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hb2 : b < π/2 := by rw [hb]; linarith
  have hbpi : b < π := by linarith
  let u : ℝ → ℝ := fun θ => (b - θ) / (b - a)
  let g : ℕ → ℝ → ℝ := fun n θ => b - (b - a) * u θ ^ n
  have hba : 0 < b - a := by linarith
  have hu : ∀ θ ∈ Set.Icc a b, 0 ≤ u θ ∧ u θ ≤ 1 := by
    intro θ hθ
    refine ⟨div_nonneg (by linarith [hθ.2]) hba.le, ?_⟩
    rw [div_le_one hba]
    linarith [hθ.1]
  have hgb : ∀ n, 1 ≤ n → ∀ θ ∈ Set.Icc a b, θ ≤ g n θ ∧ g n θ ≤ b := by
    intro n hn θ hθ
    obtain ⟨h0, h1⟩ := hu θ hθ
    have h2 : u θ ^ n ≤ u θ := by
      have := pow_le_pow_of_le_one h0 h1 hn
      simpa using this
    have h3 : (b - a) * u θ = b - θ := mul_div_cancel₀ _ hba.ne'
    have h4 : (b - a) * u θ ^ n ≤ (b - a) * u θ := mul_le_mul_of_nonneg_left h2 hba.le
    have h5 : 0 ≤ (b - a) * u θ ^ n := mul_nonneg hba.le (pow_nonneg h0 n)
    simp only [g]
    constructor <;> linarith
  have hsinpos : ∀ x, a ≤ x → x ≤ b → 0 < sin x := fun x h1 h2 =>
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsg : ∀ n, 1 ≤ n → ∀ θ ∈ Set.Icc a b, 0 < sin (g n θ) := by
    intro n hn θ hθ
    obtain ⟨h1, h2⟩ := hgb n hn θ hθ
    exact hsinpos _ (le_trans hθ.1 h1) h2
  have hmono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → sin x ≤ sin y := by
    intro x y h1 h2 h3
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
  let r : ℕ → ℝ → ℝ := fun n θ => 1 / sin (g n θ)
  have hga : ∀ n, g n a = a := by
    intro n
    have : u a = 1 := div_self hba.ne'
    simp only [g, this, one_pow]
    ring
  have hgbb : ∀ n, 1 ≤ n → g n b = b := by
    intro n hn
    have : u b = 0 := by simp [u]
    simp only [g, this, zero_pow (by omega : n ≠ 0)]
    ring
  have hgs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g n) := by
    intro n
    exact contDiff_const.sub (contDiff_const.mul (((contDiff_const.sub contDiff_id).div_const _).pow n))
  have hadm : ∀ n, 1 ≤ n → Admissible a b 1 (r n) := by
    intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact contDiffOn_const.div ((contDiff_sin.comp (hgs n)).contDiffOn) (fun θ hθ => (hsg n hn θ hθ).ne')
    · intro θ hθ
      exact one_div_pos.mpr (hsg n hn θ hθ)
    · simp only [r, hga]
      exact one_div_mul_cancel (hsinpos a le_rfl hab.le).ne'
    · simp only [r, hgbb n hn]
      exact one_div_mul_cancel (hsinpos b hab.le le_rfl).ne'
    · intro θ hθ
      have h1 := hsg n hn θ hθ
      simp only [r]
      rw [one_div_mul_eq_div, div_le_one h1]
      exact hmono _ _ hθ.1 (hgb n hn θ hθ).1 (hgb n hn θ hθ).2
  -- derivative of r
  have hdr : ∀ n, 1 ≤ n → ∀ θ ∈ Set.Icc a b, deriv (r n) θ / r n θ = -(cos (g n θ) * deriv (g n) θ / sin (g n θ)) := by
    intro n hn θ hθ
    have h1 := (hsg n hn θ hθ).ne'
    have hg : HasDerivAt (g n) (deriv (g n) θ) θ :=
      (((hgs n).differentiable (by simp)) θ).hasDerivAt
    have h2 : HasDerivAt (r n) (-(cos (g n θ) * deriv (g n) θ) / sin (g n θ) ^ 2) θ := by
      have := hg.sin.inv h1
      have e : r n = fun x => (sin (g n x))⁻¹ := by funext x; simp [r, one_div]
      rw [e]; exact this
    rw [h2.deriv]
    simp only [r]
    field_simp
  have hdg : ∀ n θ, deriv (g n) θ = (n : ℝ) * u θ ^ (n - 1) := by
    intro n θ
    have h1 : HasDerivAt u (-1 / (b - a)) θ := by
      have := ((hasDerivAt_const θ b).sub (hasDerivAt_id θ)).div_const (b - a)
      simp only [zero_sub] at this
      exact this
    have h2 : HasDerivAt (g n) (0 - (b - a) * ((n : ℝ) * u θ ^ (n - 1) * (-1 / (b - a)))) θ :=
      (hasDerivAt_const θ b).sub ((h1.pow n).const_mul (b - a))
    rw [h2.deriv]
    have := hba.ne'
    field_simp
    ring
  have hlim : ∀ θ ∈ Set.Ioc a b, Tendsto (fun n => g n θ) atTop (𝓝 b) ∧
      Tendsto (fun n => deriv (g n) θ) atTop (𝓝 0) := by
    intro θ hθ
    have h0 := (hu θ ⟨hθ.1.le, hθ.2⟩).1
    have h1 : u θ < 1 := by
      simp only [u]
      rw [div_lt_one hba]
      linarith [hθ.1]
    constructor
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (b - a)
      have := this.const_sub b
      simpa [g] using this
    · have key : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * u θ ^ m) atTop (𝓝 0) := by
        have h2 := tendsto_self_mul_const_pow_of_lt_one h0 h1
        have h3 := h2.add (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
        rw [add_zero] at h3
        refine h3.congr fun m => ?_
        ring
      simp only [hdg]
      refine (tendsto_add_atTop_iff_nat 1).mp (key.congr fun m => ?_)
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hsin : ∀ θ ∈ Set.Ioc a b, Tendsto (fun n => sin (g n θ)) atTop (𝓝 (sin b)) := fun θ hθ =>
    (continuous_sin.tendsto b).comp (hlim θ hθ).1
  have hsbpos := hsinpos b hab.le le_rfl
  have hq : ∀ θ ∈ Set.Ioc a b,
      Tendsto (fun n => √(1 + (deriv (r n) θ / r n θ) ^ 2)) atTop (𝓝 1) := by
    intro θ hθ
    have h1 : Tendsto (fun n => deriv (r n) θ / r n θ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => -(cos (g n θ) * deriv (g n) θ / sin (g n θ))) atTop
          (𝓝 (-(cos b * 0 / sin b))) :=
        ((((continuous_cos.tendsto b).comp (hlim θ hθ).1).mul (hlim θ hθ).2).div (hsin θ hθ) hsbpos.ne').neg
      simp only [mul_zero, zero_div, neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hdr n hn θ ⟨hθ.1.le, hθ.2⟩).symm
    have h3 := ((h1.pow 2).const_add 1).sqrt
    simpa using h3
  have hsq : ∀ x : ℝ, 1 ≤ √(1 + x ^ 2) := by
    intro x
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg x]
  have hIoc : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab.le
  have hsa := hsinpos a le_rfl hab.le
  have hbound : ∀ θ ∈ Set.Ioc a b, 1 / sin θ ^ 2 ≤ 1 / sin a ^ 2 := by
    intro θ hθ
    exact one_div_le_one_div_of_le (pow_pos hsa 2) (pow_le_pow_left₀ hsa.le (hmono a θ le_rfl hθ.1.le hθ.2) 2)
  have hcont : ∀ k : ℕ, ContinuousOn (fun θ => 1 / sin θ ^ k) (Set.Icc a b) := fun k =>
    continuousOn_const.div (continuous_sin.pow k).continuousOn
      (fun θ hθ => (pow_pos (hsinpos θ hθ.1 hθ.2) k).ne')
  have hsin1 : ∀ θ ∈ Set.Icc a b, sin θ < 1 := by
    intro θ hθ
    have h1 : sin θ ≤ sin b := hmono θ b hθ.1 hθ.2 le_rfl
    have h2 : sin b < sin (π/2) :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hb2
    rw [sin_pi_div_two] at h2
    linarith
  have hstrict : ∫ θ in a..b, 1 / sin θ ^ 1 < ∫ θ in a..b, 1 / sin θ ^ 2 := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (hcont 1) (hcont 2) (fun θ hθ => ?_) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    · have hs := hsinpos θ hθ.1.le hθ.2
      exact one_div_le_one_div_of_le (pow_pos hs 2)
        (pow_le_pow_of_le_one hs.le (hsin1 θ ⟨hθ.1.le, hθ.2⟩).le one_le_two)
    · refine one_div_lt_one_div_of_lt (pow_pos hsa 2) ?_
      exact pow_lt_pow_right_of_lt_one₀ hsa (hsin1 a ⟨le_rfl, hab.le⟩) one_lt_two
  have hline : ∀ θ ∈ Set.uIcc a b, deriv (fun t : ℝ => 1 / sin t) θ = -cos θ / sin θ ^ 2 := by
    intro θ hθ
    rw [Set.uIcc_of_le hab.le] at hθ
    have h1 := (hsinpos θ hθ.1 hθ.2).ne'
    have e : (fun t : ℝ => 1 / sin t) = fun t => (sin t)⁻¹ := by funext t; rw [one_div]
    rw [e]
    exact ((hasDerivAt_sin θ).inv h1).deriv
  have hsqline : ∀ θ ∈ Set.uIcc a b, √(1 + (-cos θ / sin θ ^ 2 / (1 / sin θ)) ^ 2) = 1 / sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hab.le] at hθ
    have h1 := hsinpos θ hθ.1 hθ.2
    have e : 1 + (-cos θ / sin θ ^ 2 / (1 / sin θ)) ^ 2 = (1 / sin θ) ^ 2 := by
      have := h1.ne'
      field_simp
      linear_combination sin_sq_add_cos_sq θ
    rw [e, sqrt_sq (one_div_pos.mpr h1).le]
  rcases h with h | h
  · have hJl : J a b (fun θ => 1 / sin θ) = ∫ θ in a..b, 1 / sin θ ^ 1 := by
      unfold J
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      have h1 : 0 < sin θ := by
        rw [Set.uIcc_of_le hab.le] at hθ
        exact hsinpos θ hθ.1 hθ.2
      simp only [hline θ hθ, hsqline θ hθ, pow_one]
      have := h1.ne'
      field_simp
    have hJ : Tendsto (fun n => J a b (r n)) atTop (𝓝 (∫ θ in a..b, 1 / sin θ ^ 2)) := by
      unfold J
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 1 / sin a ^ 2) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        intervalIntegrable_const (Eventually.of_forall fun θ hθ => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have : Measurable (r n) := measurable_const.div (continuous_sin.comp (hgs n).continuous).measurable
        exact measurable_const.div ((measurable_sin.pow_const 2).mul
          ((measurable_const.add (((measurable_deriv (r n)).div this).pow_const 2)).sqrt))
      · refine Eventually.of_forall fun θ hθ => ?_
        rw [hIoc] at hθ
        have hs := hsinpos θ hθ.1.le hθ.2
        have h1 := hsq (deriv (r n) θ / r n θ)
        rw [Real.norm_of_nonneg (one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (sqrt_nonneg _)))]
        refine le_trans (one_div_le_one_div_of_le (pow_pos hs 2) ?_) (hbound θ hθ)
        exact le_mul_of_one_le_right (sq_nonneg _) h1
      · rw [hIoc] at hθ
        have hs := hsinpos θ hθ.1.le hθ.2
        have h1 := (hq θ hθ).const_mul (sin θ ^ 2)
        rw [mul_one] at h1
        exact tendsto_const_nhds.div h1 (pow_pos hs 2).ne'
    have : (∫ θ in a..b, 1 / sin θ ^ 2) ≤ J a b (fun θ => 1 / sin θ) := by
      refine le_of_tendsto hJ ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact h a b 1 ha0 hab hbpi (r n) (hadm n hn)
    rw [hJl] at this
    exact absurd hstrict (not_lt.mpr this)
  · have hJl : J' a b (fun θ => 1 / sin θ) = ∫ θ in a..b, 1 / sin θ ^ 2 := by
      unfold J'
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      have h1 : 0 < sin θ := by
        rw [Set.uIcc_of_le hab.le] at hθ
        exact hsinpos θ hθ.1 hθ.2
      have e : √((1 / sin θ) ^ 2 + (-cos θ / sin θ ^ 2) ^ 2) = 1 / sin θ ^ 2 := by
        have e : (1 / sin θ) ^ 2 + (-cos θ / sin θ ^ 2) ^ 2 = (1 / sin θ ^ 2) ^ 2 := by
          have := h1.ne'
          field_simp
          linear_combination sin_sq_add_cos_sq θ
        rw [e, sqrt_sq (one_div_pos.mpr (pow_pos h1 2)).le]
      simp only [hline θ hθ, e]
      have := h1.ne'
      field_simp
    set c : ℝ := 1 / sin b with hc
    have hJ : Tendsto (fun n => J' a b (r n)) atTop (𝓝 (∫ θ in a..b, c * (1 / sin θ ^ 2))) := by
      unfold J'
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 1 / sin a * (1 / sin a ^ 2)) (Eventually.of_forall fun n => ?_) ?_
        intervalIntegrable_const (Eventually.of_forall fun θ hθ => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have : Measurable (r n) := measurable_const.div (continuous_sin.comp (hgs n).continuous).measurable
        exact (measurable_const.div (((this.pow_const 2).add ((measurable_deriv (r n)).pow_const 2)).sqrt)).mul
          ((this.pow_const 2).div (measurable_sin.pow_const 2))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        refine Eventually.of_forall fun θ hθ => ?_
        rw [hIoc] at hθ
        have hθ' : θ ∈ Set.Icc a b := ⟨hθ.1.le, hθ.2⟩
        have hs := hsinpos θ hθ.1.le hθ.2
        have hr : 0 < r n θ := one_div_pos.mpr (hsg n hn θ hθ')
        have hra : r n θ ≤ 1 / sin a := by
          refine one_div_le_one_div_of_le hsa (hmono _ _ le_rfl ?_ (hgb n hn θ hθ').2)
          exact le_trans hθ.1.le (hgb n hn θ hθ').1
        have h1 : r n θ ≤ √(r n θ ^ 2 + deriv (r n) θ ^ 2) := by
          refine le_sqrt_of_sq_le ?_
          nlinarith [sq_nonneg (deriv (r n) θ)]
        rw [Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.mpr (sqrt_nonneg _)) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
        have h2 : 1 / √(r n θ ^ 2 + deriv (r n) θ ^ 2) * (r n θ ^ 2 / sin θ ^ 2)
            ≤ 1 / r n θ * (r n θ ^ 2 / sin θ ^ 2) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hr h1) (div_nonneg (sq_nonneg _) (sq_nonneg _))
        have h3 : 1 / r n θ * (r n θ ^ 2 / sin θ ^ 2) = r n θ * (1 / sin θ ^ 2) := by
          have := hr.ne'
          field_simp
        rw [h3] at h2
        refine le_trans h2 (mul_le_mul hra (hbound θ hθ) (one_div_nonneg.mpr (sq_nonneg _)) (one_div_nonneg.mpr hsa.le))
      · rw [hIoc] at hθ
        have hθ' : θ ∈ Set.Icc a b := ⟨hθ.1.le, hθ.2⟩
        have hs := hsinpos θ hθ.1.le hθ.2
        have hr : Tendsto (fun n => r n θ) atTop (𝓝 c) :=
          tendsto_const_nhds.div (hsin θ hθ) hsbpos.ne'
        have h1 := hr.mul (hq θ hθ)
        rw [mul_one] at h1
        have h2 : Tendsto (fun n => √(r n θ ^ 2 + deriv (r n) θ ^ 2)) atTop (𝓝 c) := by
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hr' : 0 < r n θ := one_div_pos.mpr (hsg n hn θ hθ')
          have e : r n θ ^ 2 + deriv (r n) θ ^ 2 = r n θ ^ 2 * (1 + (deriv (r n) θ / r n θ) ^ 2) := by
            have := hr'.ne'
            field_simp
          rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hr'.le]
        have hc0 : c ≠ 0 := (one_div_pos.mpr hsbpos).ne'
        have h3 := ((tendsto_const_nhds (x := (1:ℝ))).div h2 hc0).mul ((hr.pow 2).div_const (sin θ ^ 2))
        have e : 1 / c * (c ^ 2 / sin θ ^ 2) = c * (1 / sin θ ^ 2) := by field_simp
        rw [e] at h3
        exact h3
    have h1 : (∫ θ in a..b, c * (1 / sin θ ^ 2)) ≤ J' a b (fun θ => 1 / sin θ) := by
      refine le_of_tendsto hJ ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact h a b 1 ha0 hab hbpi (r n) (hadm n hn)
    rw [hJl, intervalIntegral.integral_const_mul] at h1
    have hc1 : 1 < c := by
      rw [hc, lt_div_iff₀ hsbpos, one_mul]
      exact hsin1 b ⟨hab.le, le_rfl⟩
    have hpos : 0 < ∫ θ in a..b, 1 / sin θ ^ 2 := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun θ hθ => ?_) hab
      · exact (hcont 2).intervalIntegrable_of_Icc hab.le
      · exact one_div_pos.mpr (pow_pos (hsinpos θ hθ.1.le hθ.2.le) 2)
    exact absurd h1 (not_le.mpr (lt_mul_of_one_lt_left hpos hc1))
end OMAAux_S_mo_99036

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by exact @OMAAux_S_mo_99036.main_aux
