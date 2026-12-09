import OMAStatements.S_mo_351845

open OMA.S_mo_351845 Real Complex

lemma fourier_unique (s : ℝ → ℂ) (hs : Continuous s) (hper : Function.Periodic s (2 * π))
    (h : ∀ k : ℤ, ∫ θ in (0 : ℝ)..2 * π, s θ * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0) :
    ∀ θ, s θ = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let S : C(AddCircle (2 * π), ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr hs⟩
  have hS : ∀ x : ℝ, S (x : AddCircle (2 * π)) = s x := fun x => rfl
  have hc : ∀ n : ℤ, fourierCoeff S n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral S n 0]
    have key : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π)) • S (x : AddCircle (2 * π)) =
        s x * Complex.exp (-(n : ℂ) * x * Complex.I) := by
      intro x
      rw [fourier_coe_apply, hS, smul_eq_mul, mul_comm]
      congr 1
      have : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      push_cast
      field_simp
    simp only [zero_add, key]
    rw [h n, smul_zero]
  have h2 := tsum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ S)
  simp only [fourierCoeff_toLp, hc, norm_zero] at h2
  have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2 * π)) S
  have h3 : ∫ t : AddCircle (2 * π), ‖S t‖ ^ 2 ∂AddCircle.haarAddCircle = 0 := by
    have h2' : ∫ t : AddCircle (2 * π),
        ‖((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ S : MeasureTheory.Lp ℂ 2
          (AddCircle.haarAddCircle (T := 2 * π))) : AddCircle (2 * π) → ℂ) t‖ ^ 2
          ∂AddCircle.haarAddCircle = 0 := by
      rw [← h2]; simp
    rw [← h2']
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  have hcont : Continuous fun t : AddCircle (2 * π) => ‖S t‖ ^ 2 := by fun_prop
  have h4 : (fun t : AddCircle (2 * π) => ‖S t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] 0 := by
    rw [← MeasureTheory.integral_eq_zero_iff_of_nonneg (fun t => by positivity)]
    · exact h3
    · exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h5 : (fun t : AddCircle (2 * π) => ‖S t‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq _ hcont continuous_const).mp h4
  intro θ
  have := congr_fun h5 (θ : AddCircle (2 * π))
  simpa [hS] using this


lemma int_exp (n : ℤ) (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((n : ℂ) * θ * Complex.I) = 0 := by
  have hc : ((n : ℂ) * Complex.I) ≠ 0 := by
    simp [hn]
  have key : ∀ θ : ℝ, Complex.exp ((n : ℂ) * θ * Complex.I) =
      Complex.exp (((n : ℂ) * Complex.I) * θ) := by
    intro θ; congr 1; ring
  simp_rw [key]
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp (((n : ℂ) * Complex.I) * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show ((n : ℂ) * Complex.I) * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [h1]
  simp

lemma exp_g_surj (g : ℝ → ℝ) (hg : Continuous g)
    (hper : ∀ θ, g (θ + 2 * π) = g θ + 2 * π) (z : Circle) : ∃ θ, Circle.exp (g θ) = z := by
  obtain ⟨y, rfl⟩ := Circle.exp_surjective z
  have hpi : 0 < 2 * π := by positivity
  set n : ℤ := ⌊(y - g 0) / (2 * π)⌋ with hn
  have h1 : (n : ℝ) ≤ (y - g 0) / (2 * π) := Int.floor_le _
  have h2 : (y - g 0) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have h3 : g 0 + n * (2 * π) ≤ y := by
    have := (le_div_iff₀ hpi).mp h1; linarith
  have h4 : y < g 0 + (n + 1) * (2 * π) := by
    have := (div_lt_iff₀ hpi).mp h2; linarith
  have hg2 : g (2 * π) = g 0 + 2 * π := by simpa using hper 0
  have hmem : y - n * (2 * π) ∈ Set.Icc (g 0) (g (2 * π)) :=
    ⟨by linarith, by rw [hg2]; linarith⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hpi.le hg.continuousOn hmem
  refine ⟨θ, ?_⟩
  rw [hθ]
  exact Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩

lemma part1 (k₀ : ℤ) (f : Circle → ℂ) (hk : 0 ≤ k₀) (hf : Continuous f)
    (hline : ∃ a b : ℂ, ∀ z, ∃ t : ℝ, f z = a + t * b) (hh : IsHarm k₀ f) :
    ∃ c : ℂ, ∀ z, f z = c := by
  obtain ⟨a, b, hab⟩ := hline
  obtain ⟨g, hgc, hgm, hgp, hint⟩ := hh
  by_cases hb : b = 0
  · refine ⟨a, fun z => ?_⟩
    obtain ⟨t, ht⟩ := hab z
    rw [ht, hb]; simp
  set h : ℝ → ℂ := fun θ => f (Circle.exp (g θ)) with hh_def
  have hhc : Continuous h := hf.comp (Circle.exp.continuous.comp hgc)
  set r : ℝ → ℝ := fun θ => ((h θ - a) / b).re with hr
  have hrc : Continuous r := by
    simp only [hr]; fun_prop
  have hhr : ∀ θ, h θ = a + (r θ : ℂ) * b := by
    intro θ
    obtain ⟨t, ht⟩ := hab (Circle.exp (g θ))
    have h0 : h θ = a + t * b := ht
    have h' : (h θ - a) / b = (t : ℂ) := by
      rw [h0, add_sub_cancel_left, mul_div_assoc, div_self hb, mul_one]
    have hrt : r θ = t := by simp only [hr, h', Complex.ofReal_re]
    rw [hrt]; exact h0
  have hrp : ∀ θ, r (θ + 2 * π) = r θ := by
    intro θ
    have : h (θ + 2 * π) = h θ := by
      simp only [hh_def, hgp, Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [hr, this]
  have hcE : ∀ k : ℤ, Continuous fun θ : ℝ => Complex.exp (-(k : ℂ) * θ * Complex.I) := by
    intro k; fun_prop
  have hz : ∀ k : ℤ, k ≠ 0 → ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(k : ℂ) * θ * Complex.I) = 0 := by
    intro k hk0
    have := int_exp (-k) (by omega)
    simpa using this
  have hneg : ∀ k : ℤ, k < 0 →
      ∫ θ in (0 : ℝ)..2 * π, (r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0 := by
    intro k hk0
    have h1 := hint k (by omega)
    have h2 : (fun θ : ℝ => f (Circle.exp (g θ)) * Complex.exp (-(k : ℂ) * θ * Complex.I)) =
        fun θ : ℝ => a * Complex.exp (-(k : ℂ) * θ * Complex.I) +
          b * ((r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I)) := by
      funext θ
      have := hhr θ
      simp only [hh_def] at this
      rw [this]; ring
    rw [h2, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hz k (by omega), mul_zero, zero_add] at h1
    · rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 hb
      · exact h3
    · exact ((continuous_const.mul (hcE k))).intervalIntegrable _ _
    · exact (continuous_const.mul ((Complex.continuous_ofReal.comp hrc).mul (hcE k))).intervalIntegrable _ _
  have hpos : ∀ k : ℤ, 0 < k →
      ∫ θ in (0 : ℝ)..2 * π, (r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0 := by
    intro k hk0
    have h1 := hneg (-k) (by omega)
    have h2 : ∀ θ : ℝ, (r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I) =
        (starRingEnd ℂ) ((r θ : ℂ) * Complex.exp (-((-k : ℤ) : ℂ) * θ * Complex.I)) := by
      intro θ
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, Complex.conj_I]
    simp_rw [h2]
    rw [intervalIntegral.integral_of_le (by positivity)] at h1 ⊢
    rw [integral_conj, h1, map_zero]
  have hall : ∀ k : ℤ, k ≠ 0 →
      ∫ θ in (0 : ℝ)..2 * π, (r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0 := by
    intro k hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · exact hneg k h
    · exact hpos k h
  set m : ℂ := (∫ θ in (0 : ℝ)..2 * π, (r θ : ℂ)) / (2 * π) with hm
  have hs : ∀ k : ℤ, ∫ θ in (0 : ℝ)..2 * π,
      ((r θ : ℂ) - m) * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const]
      · rw [hm]
        have : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
        simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp
        ring
      · exact (Complex.continuous_ofReal.comp hrc).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
    · have e1 : (fun θ : ℝ => ((r θ : ℂ) - m) * Complex.exp (-(k : ℂ) * θ * Complex.I)) =
          fun θ => (r θ : ℂ) * Complex.exp (-(k : ℂ) * θ * Complex.I) -
            m * Complex.exp (-(k : ℂ) * θ * Complex.I) := by
        funext θ; ring
      rw [e1, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hall k hk0,
        hz k hk0, mul_zero, sub_zero]
      · exact ((Complex.continuous_ofReal.comp hrc).mul (hcE k)).intervalIntegrable _ _
      · exact (continuous_const.mul (hcE k)).intervalIntegrable _ _
  have hsc : Continuous fun θ : ℝ => (r θ : ℂ) - m :=
    (Complex.continuous_ofReal.comp hrc).sub continuous_const
  have hsp : Function.Periodic (fun θ : ℝ => (r θ : ℂ) - m) (2 * π) := by
    intro θ; simp only [hrp]
  have hconst := fourier_unique _ hsc hsp hs
  refine ⟨a + m * b, fun z => ?_⟩
  obtain ⟨θ, rfl⟩ := exp_g_surj g hgc hgp z
  have h1 := hhr θ
  have h2 : (r θ : ℂ) = m := by
    have := hconst θ
    simpa [sub_eq_zero] using this
  simp only [hh_def] at h1
  rw [h1, h2]

lemma part2a : IsHarm (-1) (fun z : Circle => ((z : ℂ).re : ℂ)) := by
  refine ⟨id, continuous_id, strictMono_id, fun θ => rfl, ?_⟩
  intro k hk
  have key : ∀ θ : ℝ, (((Circle.exp (id θ) : Circle) : ℂ).re : ℂ) *
      Complex.exp (-(k : ℂ) * θ * Complex.I) =
      (1 / 2) * Complex.exp (((1 - k : ℤ) : ℂ) * θ * Complex.I) +
      (1 / 2) * Complex.exp (((-1 - k : ℤ) : ℂ) * θ * Complex.I) := by
    intro θ
    have hre : (((Circle.exp (id θ) : Circle) : ℂ).re : ℂ) = Complex.cos θ := by
      rw [id, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.ofReal_cos]
    have e1 : Complex.exp (((1 - k : ℤ) : ℂ) * θ * Complex.I) =
        Complex.exp (θ * Complex.I) * Complex.exp (-(k : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((-1 - k : ℤ) : ℂ) * θ * Complex.I) =
        Complex.exp (-θ * Complex.I) * Complex.exp (-(k : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, hre, Complex.cos]
    ring
  simp_rw [key]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_exp _ (by omega), int_exp _ (by omega)]
  · simp
  · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
  · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _

theorem OMA.solution : type_of% @OMA.S_mo_351845.main := by
  refine ⟨fun k₀ f hk hf hl hh => part1 k₀ f hk hf hl hh, part2a, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 1
  have h2 := hc (Circle.exp Real.pi)
  simp at h1 h2
  have := h1.trans h2.symm
  norm_num at this
