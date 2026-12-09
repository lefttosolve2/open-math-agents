import OMAStatements.S_mo_249231

open OMA.S_mo_249231
open MeasureTheory Set

lemma bergDist_zero (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    bergDist n z 0 = Real.arcosh (1 / Real.sqrt (1 - ‖z‖ ^ 2)) := by
  unfold bergDist
  simp

lemma ball_iff {s r : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : 0 ≤ r) :
    Real.arcosh (1 / Real.sqrt (1 - s ^ 2)) < r ↔ s < Real.sinh r / Real.cosh r := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hsh : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr
  have hcs : Real.cosh r ^ 2 = Real.sinh r ^ 2 + 1 := Real.cosh_sq r
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hq : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1
  have hx : 0 < 1 / Real.sqrt (1 - s ^ 2) := by positivity
  have hrc : r = Real.arcosh (Real.cosh r) := (Real.arcosh_cosh hr).symm
  have e1 : Real.arcosh (1 / Real.sqrt (1 - s ^ 2)) < r ↔
      1 / Real.sqrt (1 - s ^ 2) < Real.cosh r := by
    conv_lhs => rw [hrc]
    exact Real.arcosh_lt_arcosh hx hc
  have h2 : 1 < Real.cosh r * Real.sqrt (1 - s ^ 2) ↔ 1 < Real.cosh r ^ 2 * (1 - s ^ 2) := by
    rw [← sq_lt_sq₀ zero_le_one (by positivity)]
    simp [mul_pow, Real.sq_sqrt h1.le]
  have h3 : s * Real.cosh r < Real.sinh r ↔ s ^ 2 * Real.cosh r ^ 2 < Real.sinh r ^ 2 := by
    rw [← sq_lt_sq₀ (by positivity) hsh, mul_pow]
  rw [e1, div_lt_iff₀ hq, lt_div_iff₀ hc, h2, h3]
  constructor <;> intro h <;> nlinarith


lemma berg_ball_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    {z : EuclideanSpace ℂ (Fin n) | ‖z‖ < 1 ∧ bergDist n z 0 < r} =
      Metric.ball 0 (Real.sinh r / Real.cosh r) := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hρ : Real.sinh r / Real.cosh r < 1 := (div_lt_one hc).mpr (Real.sinh_lt_cosh r)
  ext z
  simp only [Set.mem_ofPred_eq, mem_ball_zero_iff]
  constructor
  · rintro ⟨hz, hd⟩
    rw [bergDist_zero] at hd
    exact (ball_iff (norm_nonneg z) hz hr).mp hd
  · intro h
    have hz : ‖z‖ < 1 := lt_trans h hρ
    exact ⟨hz, by rw [bergDist_zero]; exact (ball_iff (norm_nonneg z) hz hr).mpr h⟩

lemma radial_int (m : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫ y in (0:ℝ)..ρ, y ^ (2 * m + 1) * ((1 - y ^ 2) ^ (m + 2))⁻¹ =
      (ρ ^ 2 / (1 - ρ ^ 2)) ^ (m + 1) / (2 * (m + 1)) := by
  have hne : ∀ x ∈ Set.uIcc (0:ℝ) ρ, 1 - x ^ 2 ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    have : x < 1 := lt_of_le_of_lt hx.2 h1
    nlinarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) ρ,
      HasDerivAt (fun x : ℝ => (x ^ 2 / (1 - x ^ 2)) ^ (m + 1) / (2 * (m + 1)))
        (x ^ (2 * m + 1) * ((1 - x ^ 2) ^ (m + 2))⁻¹) x := by
    intro x hx
    have ha := hne x hx
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using h1.const_sub 1
    have h3 := (h1.div h2 ha).pow (m + 1)
    have h4 := h3.div_const (2 * ((m : ℝ) + 1))
    refine HasDerivAt.congr_deriv h4 ?_
    simp only [Pi.div_apply, Nat.add_sub_cancel, div_pow]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact pow_ne_zero _ (hne x hx)


lemma vol_formula (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    bergVol (m + 1) r =
      volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) *
        Real.sinh r ^ (2 * (m + 1)) := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hsh : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr
  have hcs : Real.cosh r ^ 2 = Real.sinh r ^ 2 + 1 := Real.cosh_sq r
  have hρ0 : 0 ≤ Real.sinh r / Real.cosh r := div_nonneg hsh hc.le
  have hρ1 : Real.sinh r / Real.cosh r < 1 := (div_lt_one hc).mpr (Real.sinh_lt_cosh r)
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin (m + 1))) = 2 * (m + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
    simp
  unfold bergVol
  rw [berg_ball_eq _ hr]
  set ρ := Real.sinh r / Real.cosh r with hρ
  set g : ℝ → ℝ := fun s => (1 - s ^ 2) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) with hg
  have e1 : ∫ z in Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ,
      (1 - ‖z‖ ^ 2) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) =
      ∫ z : EuclideanSpace ℂ (Fin (m + 1)), (Set.Iio ρ).indicator g ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext z
    simp [Set.indicator, hg]
  rw [e1, integral_fun_norm_addHaar volume, hdim]
  have e2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * (m + 1) - 1) • (Set.Iio ρ).indicator g y =
      ∫ y in (0 : ℝ)..ρ, y ^ (2 * m + 1) * ((1 - y ^ 2) ^ (m + 2))⁻¹ := by
    have hpw : ∀ y : ℝ, y ^ (2 * (m + 1) - 1) • (Set.Iio ρ).indicator g y =
        (Set.Iio ρ).indicator (fun y : ℝ => y ^ (2 * m + 1) * ((1 - y ^ 2) ^ (m + 2))⁻¹) y := by
      intro y
      have hp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hz : (-(((m + 1 : ℕ) : ℤ) + 1)) = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
      by_cases h : y < ρ
      · rw [Set.indicator_of_mem (show y ∈ Set.Iio ρ from h),
          Set.indicator_of_mem (show y ∈ Set.Iio ρ from h)]
        simp only [smul_eq_mul, hg, hp, hz, zpow_neg, zpow_natCast]
      · simp [h]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => hpw y),
      setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ0]
  rw [e2, radial_int m hρ0 hρ1]
  have e3 : ρ ^ 2 / (1 - ρ ^ 2) = Real.sinh r ^ 2 := by
    rw [hρ, div_pow]
    field_simp
    nlinarith
  rw [e3, ← pow_mul]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  push_cast
  ring


lemma growth_le {a b M : ℝ} (_ha : 0 < a) (hb : 0 < b)
    (h : ∀ r : ℝ, 1 ≤ r → a ^ r ≤ M * b ^ r) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hq : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hq
  have hk1 : (a / b) ^ k ≤ (a / b) ^ (k + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ k)
  have h1 := h ((k + 1 : ℕ) : ℝ) (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  rw [Real.rpow_natCast, Real.rpow_natCast] at h1
  have h2 : (a / b) ^ (k + 1) * b ^ (k + 1) ≤ M * b ^ (k + 1) := by
    rw [← mul_pow, div_mul_cancel₀ _ hb.ne']
    exact h1
  have h3 : (a / b) ^ (k + 1) ≤ M := le_of_mul_le_mul_right h2 (by positivity)
  linarith

lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      C⁻¹ * Real.exp (2 * n * r) ≤ bergVol n r ∧ bergVol n r ≤ C * Real.exp (2 * n * r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hvb : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) := by
    unfold Measure.real
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      (measure_ball_lt_top).ne
  set vb := volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) with hvbdef
  set a : ℝ := (1 - Real.exp (-2)) / 2 with ha
  have ha0 : 0 < a := by
    have : Real.exp (-2) < 1 := by simp
    rw [ha]; linarith
  set c1 := vb * a ^ (2 * (m + 1)) with hc1
  set c2 := vb * (1 / 2) ^ (2 * (m + 1)) with hc2
  have hc1p : 0 < c1 := by positivity
  refine ⟨max (1 / c1) (max c2 1), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro r hr
  have hr0 : 0 ≤ r := by linarith
  rw [vol_formula m hr0]
  have hexp : Real.exp (2 * ((m + 1 : ℕ) : ℝ) * r) = Real.exp r ^ (2 * (m + 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp]
  have hsh : Real.sinh r = (Real.exp r - Real.exp (-r)) / 2 := Real.sinh_eq r
  have hup : Real.sinh r ≤ (1 / 2) * Real.exp r := by
    rw [hsh]; have := Real.exp_pos (-r); linarith
  have hlow : a * Real.exp r ≤ Real.sinh r := by
    rw [hsh, ha]
    have : Real.exp (-r) ≤ Real.exp (-2) * Real.exp r := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hsh0 : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr0
  have hup' : Real.sinh r ^ (2 * (m + 1)) ≤ (1 / 2) ^ (2 * (m + 1)) * Real.exp r ^ (2 * (m + 1)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hsh0 hup _
  have hlow' : a ^ (2 * (m + 1)) * Real.exp r ^ (2 * (m + 1)) ≤ Real.sinh r ^ (2 * (m + 1)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlow _
  have hE : 0 < Real.exp r ^ (2 * (m + 1)) := by positivity
  constructor
  · have hKp : 0 < max (1 / c1) (max c2 1) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have h1 : (max (1 / c1) (max c2 1))⁻¹ ≤ c1 :=
      (inv_le_comm₀ hKp hc1p).mpr (by rw [← one_div]; exact le_max_left _ _)
    calc (max (1 / c1) (max c2 1))⁻¹ * Real.exp r ^ (2 * (m + 1))
        ≤ c1 * Real.exp r ^ (2 * (m + 1)) := by gcongr
      _ = vb * (a ^ (2 * (m + 1)) * Real.exp r ^ (2 * (m + 1))) := by rw [hc1]; ring
      _ ≤ vb * Real.sinh r ^ (2 * (m + 1)) := by gcongr
  · have h2 : c2 ≤ max (1 / c1) (max c2 1) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc vb * Real.sinh r ^ (2 * (m + 1))
        ≤ vb * ((1 / 2) ^ (2 * (m + 1)) * Real.exp r ^ (2 * (m + 1))) := by gcongr
      _ = c2 * Real.exp r ^ (2 * (m + 1)) := by rw [hc2]; ring
      _ ≤ max (1 / c1) (max c2 1) * Real.exp r ^ (2 * (m + 1)) := by gcongr

theorem OMA.solution : type_of% @OMA.S_mo_249231.main := by
  intro n hn
  obtain ⟨C, hC1, hC⟩ := bounds n hn
  refine ⟨⟨C, hC1, hC⟩, ?_⟩
  rintro l hl ⟨C0, hC01, hC0⟩
  have hE : (0 : ℝ) < Real.exp (2 * n) := Real.exp_pos _
  have hexp : ∀ r : ℝ, Real.exp (2 * n * r) = Real.exp (2 * n) ^ r := by
    intro r; rw [Real.exp_mul]
  have hC0pos : 0 < C0 := by linarith
  have hCpos : 0 < C := by linarith
  apply le_antisymm
  · apply growth_le hl hE (M := C0 * C)
    intro r hr
    have h1 := (hC0 r hr).1
    have h2 := (hC r hr).2
    rw [hexp] at h2
    have h3 : l ^ r ≤ C0 * bergVol n r := by
      have := mul_le_mul_of_nonneg_left h1 hC0pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC0pos.ne', one_mul] at this
    calc l ^ r ≤ C0 * bergVol n r := h3
      _ ≤ C0 * (C * Real.exp (2 * n) ^ r) := by gcongr
      _ = C0 * C * Real.exp (2 * n) ^ r := by ring
  · apply growth_le hE hl (M := C0 * C)
    intro r hr
    have h1 := (hC r hr).1
    have h2 := (hC0 r hr).2
    rw [hexp] at h1
    have h3 : Real.exp (2 * n) ^ r ≤ C * bergVol n r := by
      have := mul_le_mul_of_nonneg_left h1 hCpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
    calc Real.exp (2 * n) ^ r ≤ C * bergVol n r := h3
      _ ≤ C * (C0 * l ^ r) := by gcongr
      _ = C0 * C * l ^ r := by ring
