import OMAStatements.S_mo_306030

namespace OscillatingSystem

open Filter Topology Set OMA.S_mo_306030

noncomputable def sine (t : ℝ) : ℝ := Real.sin (10 * t)

noncomputable def cosine (t : ℝ) : ℝ := Real.cos (10 * t)

noncomputable def factor (t : ℝ) : ℝ := Real.exp (sine t / 10)

noncomputable def energy (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  1280 * (y t ^ 2 - x t ^ 2) + 20 * (cosine t * x t * y t) -
    sine t * cosine t * y t ^ 2

lemma sine_deriv (t : ℝ) : HasDerivAt sine (10 * cosine t) t := by
  apply ((hasDerivAt_id t).const_mul (10 : ℝ)).sin.congr_deriv
  simp [cosine, mul_comm]

lemma cosine_deriv (t : ℝ) : HasDerivAt cosine (-10 * sine t) t := by
  apply ((hasDerivAt_id t).const_mul (10 : ℝ)).cos.congr_deriv
  simp [sine, neg_mul, mul_comm]

lemma change_variables {x₁ x₂ : ℝ → ℝ}
    (h : solves (1 / 1000) 10 x₁ x₂) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun u => factor u * x₁ u)
      (-(factor t * x₁ t) + cosine t * (factor t * x₂ t)) t ∧
    HasDerivAt (fun u => factor u * x₂ u)
      (-(1 / 1000) * (factor t * x₂ t) + cosine t * (factor t * x₁ t)) t := by
  have he : HasDerivAt factor (factor t * cosine t) t := by
    exact ((sine_deriv t).div_const 10).exp.congr_deriv (by unfold factor; ring)
  obtain ⟨h₁, h₂⟩ := h t ht
  constructor
  · apply (he.mul h₁).congr_deriv
    unfold cosine
    ring
  · apply (he.mul h₂).congr_deriv
    unfold cosine
    ring

lemma quadratic_nonneg {s c : ℝ} (hs : |s| ≤ 1) (hc : |c| ≤ 1) (x y : ℝ) :
    0 ≤ (2560 + 20 * c ^ 2) * x ^ 2 + (186 / 25 + s * c / 500) * y ^ 2 +
      (-200 * s - (1001 / 50) * c - 2 * s * c ^ 2) * (x * y) := by
  have hsc : |s * c| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hs hc (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 1)
  have hscc : |s * c ^ 2| ≤ 1 := by
    rw [pow_two, ← mul_assoc, abs_mul]
    simpa using mul_le_mul hsc hc (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 1)
  have hb : |(-200 * s - (1001 / 50) * c - 2 * s * c ^ 2 : ℝ)| ≤ 225 := by
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
    obtain ⟨hsc₁, hsc₂⟩ := abs_le.mp hscc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxx := mul_nonneg (sq_nonneg c) (sq_nonneg x)
  have hyy : 0 ≤ (186 / 25 + s * c / 500 - 7) * y ^ 2 :=
    mul_nonneg (by linarith [(abs_le.mp hsc).1]) (sq_nonneg y)
  rcases le_total 0 (x * y) with h | h
  · have hxy := mul_nonneg
      (show 0 ≤ (-200 * s - (1001 / 50) * c - 2 * s * c ^ 2) + 225 by
        linarith [(abs_le.mp hb).1]) h
    nlinarith only [hxx, hyy, hxy, sq_nonneg x, sq_nonneg y, sq_nonneg (18 * x - y)]
  · have hxy := mul_nonneg
      (show 0 ≤ 225 - (-200 * s - (1001 / 50) * c - 2 * s * c ^ 2) by
        linarith [(abs_le.mp hb).2]) (neg_nonneg.mpr h)
    nlinarith only [hxx, hyy, hxy, sq_nonneg x, sq_nonneg y, sq_nonneg (18 * x + y)]

lemma energy_deriv {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-x t + cosine t * y t) t)
    (hy : HasDerivAt y (-(1 / 1000) * y t + cosine t * x t) t) :
    HasDerivAt (energy x y)
      ((2560 + 20 * (cosine t) ^ 2) * (x t) ^ 2 +
        (186 / 25 + sine t * cosine t / 500) * (y t) ^ 2 +
        (-200 * sine t - (1001 / 50) * cosine t - 2 * sine t * (cosine t) ^ 2) *
          (x t * y t)) t := by
  have hd := (((hy.pow 2).sub (hx.pow 2)).const_mul 1280).add
    ((((cosine_deriv t).mul hx).mul hy).const_mul 20) |>.sub
      (((sine_deriv t).mul (cosine_deriv t)).mul (hy.pow 2))
  apply hd.congr_deriv
  have htrig : sine t ^ 2 + cosine t ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  simp only [Pi.mul_apply, Pi.pow_apply]
  linear_combination (10 * (y t) ^ 2) * htrig

lemma bounded_mul_zero {b f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0))
    (B : ℝ) (hB : ∀ t, |b t| ≤ B) :
    Tendsto (fun t => b t * f t) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun t => B * |f t|)
  · intro t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB t) (abs_nonneg _)
  · simpa only [abs_zero, mul_zero] using tendsto_const_nhds.mul h.abs

lemma energy_tendsto {x y : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto (energy x y) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t => y t ^ 2 - x t ^ 2) atTop (𝓝 0) := by
    simpa using (hy.pow 2).sub (hx.pow 2)
  have h₂ := bounded_mul_zero (b := cosine) hx 1 (fun t => Real.abs_cos_le_one _)
  have h₃ : Tendsto (fun t => sine t * cosine t * y t ^ 2) atTop (𝓝 0) := by
    apply bounded_mul_zero (B := 1)
    · simpa using hy.pow 2
    · intro t
      rw [abs_mul]
      simpa [sine, cosine] using mul_le_mul (Real.abs_sin_le_one (10 * t)) (Real.abs_cos_le_one (10 * t))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  unfold energy
  simpa using (((tendsto_const_nhds (x := (1280 : ℝ))).mul h₁).add
    ((tendsto_const_nhds (x := (20 : ℝ))).mul (h₂.mul hy))).sub h₃

end OscillatingSystem

open Filter Topology Set OMA.S_mo_306030 OscillatingSystem

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306030.main) := by
  intro claim
  obtain ⟨δ, hδ, h⟩ := claim (1 / 1000) 10 (by norm_num) (by norm_num)
  have hr : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨x₁, x₂, h₁, h₂, hd, hl₁, hl₂⟩ := h (δ / 2) (δ / 2) hr hr
  let x := fun t => factor t * x₁ t
  let y := fun t => factor t * x₂ t
  have hb (t : ℝ) : |factor t| ≤ Real.exp (1 / 10) := by
    unfold factor
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by
      have hs : sine t ≤ 1 := Real.sin_le_one _
      linarith)
  have hderiv (t : ℝ) (ht : 0 ≤ t) :=
    energy_deriv (x := x) (y := y) (t := t)
      (change_variables hd t ht).1 (change_variables hd t ht).2
  have hmono : MonotoneOn (energy x y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact quadratic_nonneg (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) _ _
  have hlim := energy_tendsto (bounded_mul_zero hl₁ _ hb) (bounded_mul_zero hl₂ _ hb)
  have hnonpos : energy x y 0 ≤ 0 := ge_of_tendsto hlim <| (eventually_ge_atTop 0).mono
    fun t ht => hmono (by simp) ht ht
  have hpos : 0 < energy x y 0 := by
    simp [energy, x, y, factor, sine, cosine, h₁, h₂]
    positivity
  exact hpos.not_ge hnonpos
