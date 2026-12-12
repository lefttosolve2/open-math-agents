import OMAStatements.S_mo_242882

namespace OMA.P_mo_242882

open OMA.S_mo_242882

/-! ### Part 1: Planar Floquet–Liouville determinant formula -/

private lemma part1 (T : ℝ) (hT : 0 ≤ T)
    (a₁₁ a₁₂ a₂₁ a₂₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ g : ℝ → ℝ)
    (hsys : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt φ₁₁ (a₁₁ t * φ₁₁ t + a₁₂ t * φ₂₁ t) t ∧
      HasDerivAt φ₁₂ (a₁₁ t * φ₁₂ t + a₁₂ t * φ₂₂ t) t ∧
      HasDerivAt φ₂₁ (a₂₁ t * φ₁₁ t + a₂₂ t * φ₂₁ t) t ∧
      HasDerivAt φ₂₂ (a₂₁ t * φ₁₂ t + a₂₂ t * φ₂₂ t) t ∧
      HasDerivAt g (a₁₁ t + a₂₂ t) t)
    (hdet0 : mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ 0 = 1) (hg0 : g 0 = 0) :
    (∀ t ∈ Set.Icc 0 T,
      HasDerivAt (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂)
        ((a₁₁ t + a₂₂ t) * mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t) t) ∧
    (∀ t ∈ Set.Icc 0 T, mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t = Real.exp (g t)) ∧
    0 < mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T ∧
    (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T < 1 ↔ g T < 0) ∧
    (1 < mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T ↔ 0 < g T) := by
  have hdet_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂)
        ((a₁₁ t + a₂₂ t) * mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t) t := by
    intro t ht
    obtain ⟨h11, h12, h21, h22, _⟩ := hsys t ht
    have hraw : HasDerivAt (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂)
        ((a₁₁ t * φ₁₁ t + a₁₂ t * φ₂₁ t) * φ₂₂ t + φ₁₁ t * (a₂₁ t * φ₁₂ t + a₂₂ t * φ₂₂ t) -
          ((a₁₁ t * φ₁₂ t + a₁₂ t * φ₂₂ t) * φ₂₁ t + φ₁₂ t * (a₂₁ t * φ₁₁ t + a₂₂ t * φ₂₁ t))) t :=
      (h11.mul h22).sub (h12.mul h21)
    exact hraw.congr_deriv (by unfold mat2Det; ring)
  have hexp : ∀ t ∈ Set.Icc 0 T, mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t = Real.exp (g t) := by
    intro t ht
    let F : ℝ → ℝ := fun s => mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ s * Real.exp (-g s)
    have hF : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F 0 s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hd := hdet_deriv s hsT
      have hg := (hsys s hsT).2.2.2.2
      have hexp_neg : HasDerivAt (fun u => Real.exp (-g u))
          (Real.exp (-g s) * (-(a₁₁ s + a₂₂ s))) s := hg.neg.exp
      have hmul : HasDerivAt F
          (((a₁₁ s + a₂₂ s) * mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ s) * Real.exp (-g s) +
            mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ s * (Real.exp (-g s) * (-(a₁₁ s + a₂₂ s)))) s :=
        hd.mul hexp_neg
      exact hmul.congr_deriv (by ring)
    have hint : ∫ _ in (0 : ℝ)..t, (0 : ℝ) = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    have hFt : F t = 1 := by
      have hF0 : F 0 = 1 := by simp [F, hdet0, hg0]
      linarith
    calc mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t
        = F t * Real.exp (g t) := by
          simp only [F, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = 1 * Real.exp (g t) := by rw [hFt]
      _ = Real.exp (g t) := one_mul _
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hdetT : mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T = Real.exp (g T) := hexp T hT_mem
  refine ⟨hdet_deriv, hexp, ?_, ?_, ?_⟩
  · rw [hdetT]; exact Real.exp_pos (g T)
  · rw [hdetT, Real.exp_lt_one_iff]
  · rw [hdetT, Real.one_lt_exp_iff]

/-! ### Part 2: Hamiltonian energy drift and divergence cancellation -/

private lemma part2 (ε Hx Hy Hxy P Q Py Qx : ℝ) :
    Hx * (Hy + ε * Q) + Hy * (-Hx - ε * P) = ε * (Hx * Q - Hy * P) ∧
    (Hxy + ε * Qx) + (-Hxy - ε * Py) = ε * (Qx - Py) :=
  ⟨by ring, by ring⟩

/-! ### Part 3: Melnikov return-map stability & geometric contraction -/

private lemma part3a (M' Rh h : ℝ → ℝ) (t₀ m₀ C : ℝ)
    (hm₀ : m₀ ≠ 0) (hC : 0 ≤ C)
    (hh : Filter.Tendsto h (nhds 0) (nhds t₀))
    (hM' : Filter.Tendsto M' (nhds t₀) (nhds m₀))
    (hRh : ∃ δ > 0, ∀ ε, |ε| < δ → |Rh ε| ≤ C) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let μ := 1 + ε * M' (h ε) + ε ^ 2 * Rh ε
      |μ - (1 + ε * m₀)| ≤ (1 / 2 : ℝ) * |ε * m₀| ∧
      (ε * m₀ < 0 → 0 < μ ∧ μ < 1) ∧
      (0 < ε * m₀ → 1 < μ) := by
  have hm₀_pos : 0 < |m₀| := abs_pos.mpr hm₀
  have hcomp : Filter.Tendsto (fun ε => M' (h ε)) (nhds 0) (nhds m₀) := hM'.comp hh
  rw [Metric.tendsto_nhds_nhds] at hcomp
  obtain ⟨δ₁, hδ₁, hM'_bound⟩ := hcomp (|m₀| / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hRh_bound⟩ := hRh
  have hC1 : 0 < C + 1 := by linarith
  set ε₀ : ℝ := min (min δ₁ δ₂) (min (|m₀| / (4 * (C + 1))) (1 / (2 * |m₀|)))
  have hε₀_pos : 0 < ε₀ := by
    apply lt_min (lt_min hδ₁ hδ₂)
    exact lt_min (div_pos hm₀_pos (by linarith)) (div_pos (by norm_num) (by linarith))
  refine ⟨ε₀, hε₀_pos, fun ε _ hε_lt => ?_⟩
  have hε_δ₁ : |ε| < δ₁ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_δ₂ : |ε| < δ₂ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_C : |ε| < |m₀| / (4 * (C + 1)) :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_half : |ε| < 1 / (2 * |m₀|) :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hM'_diff : |M' (h ε) - m₀| < |m₀| / 4 := by
    simpa [Real.dist_eq] using hM'_bound (by simpa [Real.dist_eq] using hε_δ₁)
  have hRh_le : |Rh ε| ≤ C := hRh_bound ε hε_δ₂
  have hrem_le : |ε| * |Rh ε| ≤ |m₀| / 4 := by
    have h1 : |ε| * (C + 1) < |m₀| / 4 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 4 * (C + 1) by linarith)).mp hε_C
      linarith
    have h2 : |ε| * |Rh ε| ≤ |ε| * (C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
    linarith
  have hbound : |(1 + ε * M' (h ε) + ε ^ 2 * Rh ε) - (1 + ε * m₀)| ≤ (1 / 2 : ℝ) * |ε * m₀| := by
    have hrew : (1 + ε * M' (h ε) + ε ^ 2 * Rh ε) - (1 + ε * m₀) =
        ε * (M' (h ε) - m₀) + ε ^ 2 * Rh ε := by ring
    rw [hrew, abs_mul]
    have htri := abs_add_le (ε * (M' (h ε) - m₀)) (ε ^ 2 * Rh ε)
    have ht1 : |ε * (M' (h ε) - m₀)| ≤ |ε| * (|m₀| / 4) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_of_lt hM'_diff) (abs_nonneg ε)
    have ht2 : |ε ^ 2 * Rh ε| ≤ |ε| * (|m₀| / 4) := by
      rw [abs_mul, abs_pow, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrem_le (abs_nonneg ε)
    linarith
  have habs_lt : |ε * m₀| < 1 / 2 := by
    rw [abs_mul]
    have := (lt_div_iff₀ (show (0 : ℝ) < 2 * |m₀| by linarith)).mp hε_half
    linarith
  refine ⟨hbound, ?_, ?_⟩
  · intro hneg
    have habs_neg : |ε * m₀| = -(ε * m₀) := abs_of_neg hneg
    rw [habs_neg] at hbound habs_lt
    have hlo := (abs_le.mp hbound).1
    have hhi := (abs_le.mp hbound).2
    constructor <;> linarith
  · intro hpos
    have habs_pos : |ε * m₀| = ε * m₀ := abs_of_pos hpos
    rw [habs_pos] at hbound
    have hlo := (abs_le.mp hbound).1
    linarith

private lemma part3b (f f' : ℝ → ℝ) (hstar r ρ : ℝ)
    (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hfix : f hstar = hstar)
    (hderiv : ∀ x ∈ Set.Icc (hstar - r) (hstar + r), HasDerivAt f (f' x) x ∧ |f' x| ≤ ρ) :
    ∀ x ∈ Set.Icc (hstar - r) (hstar + r), ∀ n : ℕ,
      |f^[n] x - hstar| ≤ ρ ^ n * |x - hstar| := by
  have hstep : ∀ y ∈ Set.Icc (hstar - r) (hstar + r),
      |f y - hstar| ≤ ρ * |y - hstar| ∧ f y ∈ Set.Icc (hstar - r) (hstar + r) := by
    intro y hy
    have hlip : |f y - hstar| ≤ ρ * |y - hstar| := by
      rcases lt_trichotomy y hstar with hlt | rfl | hgt
      · have hcont : ContinuousOn f (Set.Icc y hstar) := fun z hz =>
          (hderiv z ⟨le_trans hy.1 hz.1, le_trans hz.2 (by linarith)⟩).1.continuousAt.continuousWithinAt
        have hd : ∀ z ∈ Set.Ioo y hstar, HasDerivAt f (f' z) z := fun z hz =>
          (hderiv z ⟨le_trans hy.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) (by linarith)⟩).1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
        have hc_mem : c ∈ Set.Icc (hstar - r) (hstar + r) :=
          ⟨le_trans hy.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) (by linarith)⟩
        have hfc : |f' c| ≤ ρ := (hderiv c hc_mem).2
        have heq : f' c * (hstar - y) = f hstar - f y := by
          have hne : hstar - y ≠ 0 := by linarith
          exact (eq_div_iff hne).mp hslope
        have hdiff : f y - hstar = -(f' c * (hstar - y)) := by linarith [hfix]
        rw [hdiff, abs_neg, abs_mul, abs_sub_comm hstar y]
        exact mul_le_mul_of_nonneg_right hfc (abs_nonneg _)
      · simp [hfix]
      · have hcont : ContinuousOn f (Set.Icc hstar y) := fun z hz =>
          (hderiv z ⟨le_trans (by linarith) hz.1, le_trans hz.2 hy.2⟩).1.continuousAt.continuousWithinAt
        have hd : ∀ z ∈ Set.Ioo hstar y, HasDerivAt f (f' z) z := fun z hz =>
          (hderiv z ⟨le_trans (by linarith) (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩).1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hd
        have hc_mem : c ∈ Set.Icc (hstar - r) (hstar + r) :=
          ⟨le_trans (by linarith) (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
        have hfc : |f' c| ≤ ρ := (hderiv c hc_mem).2
        have heq : f' c * (y - hstar) = f y - f hstar := by
          have hne : y - hstar ≠ 0 := by linarith
          exact (eq_div_iff hne).mp hslope
        have hdiff : f y - hstar = f' c * (y - hstar) := by linarith [hfix]
        rw [hdiff, abs_mul]
        exact mul_le_mul_of_nonneg_right hfc (abs_nonneg _)
    refine ⟨hlip, ?_⟩
    have hy_abs : |y - hstar| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfy_abs : |f y - hstar| ≤ r := by
      calc |f y - hstar| ≤ ρ * |y - hstar| := hlip
        _ ≤ 1 * r := mul_le_mul (le_of_lt hρ1) hy_abs (abs_nonneg _) (by norm_num)
        _ = r := one_mul r
    exact ⟨by linarith [(abs_le.mp hfy_abs).1], by linarith [(abs_le.mp hfy_abs).2]⟩
  have hind : ∀ x ∈ Set.Icc (hstar - r) (hstar + r), ∀ n : ℕ,
      |f^[n] x - hstar| ≤ ρ ^ n * |x - hstar| ∧
        f^[n] x ∈ Set.Icc (hstar - r) (hstar + r) := by
    intro x hx n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hstep (f^[n] x) ih.2
      refine ⟨?_, h2⟩
      calc |f (f^[n] x) - hstar| ≤ ρ * |f^[n] x - hstar| := h1
        _ ≤ ρ * (ρ ^ n * |x - hstar|) := mul_le_mul_of_nonneg_left ih.1 hρ0
        _ = ρ ^ (n + 1) * |x - hstar| := by rw [pow_succ', mul_assoc]
  exact fun x hx n => (hind x hx n).1

/-! ### Part 4: Exact Abelian & divergence integrals and Gelfand–Leray / Floquet coupling -/

private lemma int_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ => θ / 2 - Real.sin θ * Real.cos θ / 2
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    exact (h1.sub h2).congr_deriv (by nlinarith [Real.sin_sq_add_cos_sq θ])
  have hint : IntervalIntegrable (fun θ => Real.sin θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, Real.sin_two_pi, Real.sin_zero]

private lemma int_cos_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ => θ / 2 + Real.sin θ * Real.cos θ / 2
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    exact (h1.add h2).congr_deriv (by nlinarith [Real.sin_sq_add_cos_sq θ])
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, Real.sin_two_pi, Real.sin_zero]

private lemma int_cos_sq_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 4 := by
  let F : ℝ → ℝ := fun θ =>
    θ / 8 + (Real.sin θ ^ 2 - Real.cos θ ^ 2) * Real.sin θ * Real.cos θ / 8
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos θ ^ 2 * Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => x / 8) (1 / 8) θ := (hasDerivAt_id θ).div_const 8
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have hsq : HasDerivAt (fun x => Real.sin x ^ 2 - Real.cos x ^ 2)
        (2 * Real.sin θ ^ 1 * Real.cos θ - 2 * Real.cos θ ^ 1 * (-Real.sin θ)) θ :=
      (hs.pow 2).sub (hc.pow 2)
    have h2 : HasDerivAt (fun x => (Real.sin x ^ 2 - Real.cos x ^ 2) * Real.sin x * Real.cos x / 8)
        ((((2 * Real.sin θ ^ 1 * Real.cos θ - 2 * Real.cos θ ^ 1 * (-Real.sin θ)) * Real.sin θ +
            (Real.sin θ ^ 2 - Real.cos θ ^ 2) * Real.cos θ) * Real.cos θ +
          (Real.sin θ ^ 2 - Real.cos θ ^ 2) * Real.sin θ * (-Real.sin θ)) / 8) θ :=
      ((hsq.mul hs).mul hc).div_const 8
    exact (h1.add h2).congr_deriv (by
      have hpy : (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 = 1 := by
        rw [Real.sin_sq_add_cos_sq θ]; ring
      linarith [hpy])
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma int_cos_pow4 :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
  let F : ℝ → ℝ := fun θ =>
    3 * θ / 8 + (2 * Real.cos θ ^ 2 + 3) * Real.sin θ * Real.cos θ / 8
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 4) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => 3 * x / 8) (3 * 1 / 8) θ :=
      ((hasDerivAt_id θ).const_mul 3).div_const 8
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have hinner : HasDerivAt (fun x => 2 * Real.cos x ^ 2 + 3)
        (2 * (2 * Real.cos θ ^ 1 * (-Real.sin θ))) θ :=
      ((hc.pow 2).const_mul 2).add_const 3
    have h2 : HasDerivAt (fun x => (2 * Real.cos x ^ 2 + 3) * Real.sin x * Real.cos x / 8)
        ((((2 * (2 * Real.cos θ ^ 1 * (-Real.sin θ))) * Real.sin θ +
            (2 * Real.cos θ ^ 2 + 3) * Real.cos θ) * Real.cos θ +
          (2 * Real.cos θ ^ 2 + 3) * Real.sin θ * (-Real.sin θ)) / 8) θ :=
      ((hinner.mul hs).mul hc).div_const 8
    exact (h1.add h2).congr_deriv (by
      have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc 3 * 1 / 8 +
            (((2 * (2 * Real.cos θ ^ 1 * -Real.sin θ)) * Real.sin θ +
                (2 * Real.cos θ ^ 2 + 3) * Real.cos θ) * Real.cos θ +
              (2 * Real.cos θ ^ 2 + 3) * Real.sin θ * -Real.sin θ) / 8
          = 3 / 8 + (2 * Real.cos θ ^ 4 + 3 * Real.cos θ ^ 2 -
              (6 * Real.cos θ ^ 2 + 3) * Real.sin θ ^ 2) / 8 := by ring
        _ = 3 / 8 + (2 * Real.cos θ ^ 4 + 3 * Real.cos θ ^ 2 -
              (6 * Real.cos θ ^ 2 + 3) * (1 - Real.cos θ ^ 2)) / 8 := by rw [hs2]
        _ = Real.cos θ ^ 4 := by ring)
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 4)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 4).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma int_cos_pow4_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 * Real.sin θ ^ 2 = Real.pi / 8 := by
  have hderiv_red : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => -(Real.sin x * Real.cos x ^ 5) / 6)
        (Real.cos θ ^ 4 * Real.sin θ ^ 2 - Real.cos θ ^ 4 / 6) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h1 : HasDerivAt (fun x => -(Real.sin x * Real.cos x ^ 5) / 6)
        (-(Real.cos θ * Real.cos θ ^ 5 +
          Real.sin θ * (5 * Real.cos θ ^ 4 * (-Real.sin θ))) / 6) θ :=
      ((hs.mul (hc.pow 5)).neg).div_const 6
    exact h1.congr_deriv (by
      have hpy := Real.sin_sq_add_cos_sq θ
      have hmul : Real.cos θ ^ 4 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = Real.cos θ ^ 4 := by
        rw [hpy, mul_one]
      linarith [hmul])
  have hint_c4s2 : IntervalIntegrable (fun θ => Real.cos θ ^ 4 * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 4).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hint_c4 : IntervalIntegrable (fun θ => Real.cos θ ^ 4 / 6)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 4).div_const 6).intervalIntegrable 0 (2 * Real.pi)
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos θ ^ 4 * Real.sin θ ^ 2 - Real.cos θ ^ 4 / 6) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_red (hint_c4s2.sub hint_c4)]
    simp [Real.sin_two_pi, Real.sin_zero]
  rw [intervalIntegral.integral_sub hint_c4s2 hint_c4, intervalIntegral.integral_div,
    int_cos_pow4] at hzero
  linarith

private lemma lienardAbelian_eq (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardAbelian c₀ c₁ c₂ t = -Real.pi * t * (2 * c₀ + c₁ * t + c₂ * t ^ 2) := by
  unfold lienardAbelian lienardP
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hpow4 : Real.sqrt (2 * t) ^ 4 = 4 * t ^ 2 := by
    calc Real.sqrt (2 * t) ^ 4 = (Real.sqrt (2 * t) ^ 2) ^ 2 := by ring
      _ = (2 * t) ^ 2 := by rw [hsq]
      _ = 4 * t ^ 2 := by ring
  have hpow6 : Real.sqrt (2 * t) ^ 6 = 8 * t ^ 3 := by
    calc Real.sqrt (2 * t) ^ 6 = (Real.sqrt (2 * t) ^ 2) ^ 3 := by ring
      _ = (2 * t) ^ 3 := by rw [hsq]
      _ = 8 * t ^ 3 := by ring
  have hfn : (fun θ =>
      (c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos θ) ^ 2 +
        c₂ * (Real.sqrt (2 * t) * Real.cos θ) ^ 4) *
        (Real.sqrt (2 * t) * Real.sin θ) * (-(Real.sqrt (2 * t) * Real.sin θ))) =
      fun θ =>
        (-2 * c₀ * t) * Real.sin θ ^ 2 +
        ((-4 * c₁ * t ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
          (-8 * c₂ * t ^ 3) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) := by
    funext θ
    calc (c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos θ) ^ 2 +
            c₂ * (Real.sqrt (2 * t) * Real.cos θ) ^ 4) *
            (Real.sqrt (2 * t) * Real.sin θ) * (-(Real.sqrt (2 * t) * Real.sin θ))
        = (-c₀ * Real.sqrt (2 * t) ^ 2) * Real.sin θ ^ 2 +
          ((-c₁ * Real.sqrt (2 * t) ^ 4) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
            (-c₂ * Real.sqrt (2 * t) ^ 6) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) := by ring
      _ = (-2 * c₀ * t) * Real.sin θ ^ 2 +
          ((-4 * c₁ * t ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
            (-8 * c₂ * t ^ 3) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) := by
          rw [hsq, hpow4, hpow6]; ring
  rw [hfn]
  have hi1 : IntervalIntegrable (fun θ => (-2 * c₀ * t) * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ => (-4 * c₁ * t ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).const_mul _).intervalIntegrable
      0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun θ => (-8 * c₂ * t ^ 3) * (Real.cos θ ^ 4 * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.pow 4).mul (Real.continuous_sin.pow 2)).const_mul _).intervalIntegrable
      0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3),
    intervalIntegral.integral_add hi2 hi3,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    int_sin_sq, int_cos_sq_sin_sq, int_cos_pow4_sin_sq]
  ring

private lemma lienardDivIntegral_eq (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardDivIntegral c₀ c₁ c₂ t = Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) := by
  unfold lienardDivIntegral
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hpow4 : Real.sqrt (2 * t) ^ 4 = 4 * t ^ 2 := by
    calc Real.sqrt (2 * t) ^ 4 = (Real.sqrt (2 * t) ^ 2) ^ 2 := by ring
      _ = (2 * t) ^ 2 := by rw [hsq]
      _ = 4 * t ^ 2 := by ring
  have hfn : (fun θ =>
      -(c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos θ) ^ 2 +
        c₂ * (Real.sqrt (2 * t) * Real.cos θ) ^ 4)) =
      fun θ => (-c₀) + ((-2 * c₁ * t) * Real.cos θ ^ 2 + (-4 * c₂ * t ^ 2) * Real.cos θ ^ 4) := by
    funext θ
    calc -(c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos θ) ^ 2 +
            c₂ * (Real.sqrt (2 * t) * Real.cos θ) ^ 4)
        = (-c₀) + ((-c₁ * Real.sqrt (2 * t) ^ 2) * Real.cos θ ^ 2 +
            (-c₂ * Real.sqrt (2 * t) ^ 4) * Real.cos θ ^ 4) := by ring
      _ = (-c₀) + ((-2 * c₁ * t) * Real.cos θ ^ 2 + (-4 * c₂ * t ^ 2) * Real.cos θ ^ 4) := by
          rw [hsq, hpow4]; ring
  rw [hfn]
  have hi1 : IntervalIntegrable (fun _ : ℝ => -c₀) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun θ => (-2 * c₁ * t) * Real.cos θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun θ => (-4 * c₂ * t ^ 2) * Real.cos θ ^ 4)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 4).const_mul _).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3),
    intervalIntegral.integral_add hi2 hi3,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    int_cos_sq, int_cos_pow4]
  simp only [smul_eq_mul]
  ring

private lemma part4 (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardAbelian c₀ c₁ c₂ t = -Real.pi * t * (2 * c₀ + c₁ * t + c₂ * t ^ 2) ∧
    lienardDivIntegral c₀ c₁ c₂ t = Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) ∧
    HasDerivAt (lienardAbelian c₀ c₁ c₂) (lienardDivIntegral c₀ c₁ c₂ t) t ∧
    lienardAbelian (-1) 1 0 2 = 0 ∧
    lienardDivIntegral (-1) 1 0 2 = -(2 * Real.pi) ∧
    lienardAbelian 1 (-3) 1 1 = 0 ∧
    lienardAbelian 1 (-3) 1 2 = 0 ∧
    0 < lienardDivIntegral 1 (-3) 1 1 ∧
    lienardDivIntegral 1 (-3) 1 2 < 0 := by
  have hA := lienardAbelian_eq c₀ c₁ c₂ t ht
  have hD := lienardDivIntegral_eq c₀ c₁ c₂ t ht
  have hderiv : HasDerivAt (lienardAbelian c₀ c₁ c₂) (lienardDivIntegral c₀ c₁ c₂ t) t := by
    have hev : lienardAbelian c₀ c₁ c₂ =ᶠ[nhds t]
        fun s => -Real.pi * s * (2 * c₀ + c₁ * s + c₂ * s ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact lienardAbelian_eq c₀ c₁ c₂ s hs
    have hpoly : HasDerivAt (fun s => -Real.pi * s * (2 * c₀ + c₁ * s + c₂ * s ^ 2))
        (Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2)) t := by
      have hid := hasDerivAt_id t
      have h1 : HasDerivAt (fun s => -Real.pi * s) (-Real.pi * 1) t := hid.const_mul (-Real.pi)
      have h2 : HasDerivAt (fun s => 2 * c₀ + c₁ * s + c₂ * s ^ 2)
          (0 + c₁ * 1 + c₂ * (2 * t ^ 1 * 1)) t :=
        ((hasDerivAt_const t (2 * c₀)).add (hid.const_mul c₁)).add ((hid.pow 2).const_mul c₂)
      exact (h1.mul h2).congr_deriv (by ring)
    rw [hD]
    exact hpoly.congr_of_eventuallyEq hev
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨hA, hD, hderiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lienardAbelian_eq (-1) 1 0 2 (by norm_num)]; ring
  · rw [lienardDivIntegral_eq (-1) 1 0 2 (by norm_num)]; ring
  · rw [lienardAbelian_eq 1 (-3) 1 1 (by norm_num)]; ring
  · rw [lienardAbelian_eq 1 (-3) 1 2 (by norm_num)]; ring
  · rw [lienardDivIntegral_eq 1 (-3) 1 1 (by norm_num)]; nlinarith
  · rw [lienardDivIntegral_eq 1 (-3) 1 2 (by norm_num)]; nlinarith

end OMA.P_mo_242882

theorem OMA.solution : type_of% @OMA.S_mo_242882.main :=
  ⟨fun T hT a₁₁ a₁₂ a₂₁ a₂₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ g hsys hdet0 hg0 =>
     OMA.P_mo_242882.part1 T hT a₁₁ a₁₂ a₂₁ a₂₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ g hsys hdet0 hg0,
   fun ε Hx Hy Hxy P Q Py Qx =>
     OMA.P_mo_242882.part2 ε Hx Hy Hxy P Q Py Qx,
   ⟨fun M' Rh h t₀ m₀ C hm₀ hC hh hM' hRh =>
      OMA.P_mo_242882.part3a M' Rh h t₀ m₀ C hm₀ hC hh hM' hRh,
    fun f f' hstar r ρ hr hρ0 hρ1 hfix hderiv =>
      OMA.P_mo_242882.part3b f f' hstar r ρ hr hρ0 hρ1 hfix hderiv⟩,
   fun c₀ c₁ c₂ t ht => OMA.P_mo_242882.part4 c₀ c₁ c₂ t ht⟩
