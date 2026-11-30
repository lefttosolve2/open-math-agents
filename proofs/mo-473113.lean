import OMAStatements.S_mo_473113
import Mathlib

namespace Mo473113

private def denom (x : Fin 3 → ℝ) : ℝ :=
  (x 1 - x 0 ^ 2) ^ 2 + (x 2 - x 0 ^ 3) ^ 2 + x 0 ^ 8

private noncomputable def f (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 9 / denom x

private lemma f_zero : f 0 = 0 := by
  simp [f, denom]

private lemma denom_nonneg (x : Fin 3 → ℝ) : 0 ≤ denom x := by
  unfold denom
  positivity

private lemma denom_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < denom x := by
  refine lt_of_le_of_ne (denom_nonneg x) ?_
  intro h
  apply hx
  have h1 : (x 1 - x 0 ^ 2) ^ 2 = 0 := by
    unfold denom at h
    nlinarith [sq_nonneg (x 1 - x 0 ^ 2), sq_nonneg (x 2 - x 0 ^ 3), pow_nonneg (sq_nonneg (x 0)) 4]
  have h2 : (x 2 - x 0 ^ 3) ^ 2 = 0 := by
    unfold denom at h
    nlinarith [sq_nonneg (x 1 - x 0 ^ 2), sq_nonneg (x 2 - x 0 ^ 3), pow_nonneg (sq_nonneg (x 0)) 4]
  have h3 : x 0 ^ 8 = 0 := by
    unfold denom at h
    nlinarith [sq_nonneg (x 1 - x 0 ^ 2), sq_nonneg (x 2 - x 0 ^ 3), pow_nonneg (sq_nonneg (x 0)) 4]
  have hx0 : x 0 = 0 := (pow_eq_zero_iff (by norm_num : 8 ≠ 0)).mp h3
  have hx1 : x 1 = 0 := by
    have : x 1 - x 0 ^ 2 = 0 := sq_eq_zero_iff.mp h1
    rw [hx0] at this
    linarith
  have hx2 : x 2 = 0 := by
    have : x 2 - x 0 ^ 3 = 0 := sq_eq_zero_iff.mp h2
    rw [hx0] at this
    linarith
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

private lemma abs_f_le (x : Fin 3 → ℝ) : |f x| ≤ |x 0| := by
  by_cases hx0 : x 0 = 0
  · simp [f, hx0]
  · have hx8 : 0 < x 0 ^ 8 := by positivity
    have hle : x 0 ^ 8 ≤ denom x := by
      unfold denom
      nlinarith [sq_nonneg (x 1 - x 0 ^ 2), sq_nonneg (x 2 - x 0 ^ 3)]
    have hpos : 0 < denom x := lt_of_lt_of_le hx8 hle
    rw [f, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_pow]
    have h8 : |x 0| ^ 8 = x 0 ^ 8 := by
      have : |x 0| ^ 2 = x 0 ^ 2 := sq_abs (x 0)
      calc
        |x 0| ^ 8 = (|x 0| ^ 2) ^ 4 := by ring
        _ = (x 0 ^ 2) ^ 4 := by rw [this]
        _ = x 0 ^ 8 := by ring
    calc
      |x 0| ^ 9 = |x 0| * |x 0| ^ 8 := by ring
      _ = |x 0| * x 0 ^ 8 := by rw [h8]
      _ ≤ |x 0| * denom x := mul_le_mul_of_nonneg_left hle (abs_nonneg _)

private lemma f_continuous : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    rw [f_zero, dist_zero_right, Real.norm_eq_abs]
    have h0 : |y 0| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have h1 : ‖y‖ < ε := by simpa [dist_zero_right] using hy
    exact lt_of_le_of_lt (le_trans (abs_f_le y) h0) h1
  · have hnum : ContinuousAt (fun y : Fin 3 → ℝ => y 0 ^ 9) x :=
      ((continuous_apply (0 : Fin 3)).pow 9).continuousAt
    have hden : ContinuousAt denom x := by
      unfold denom
      have c0 : Continuous (fun y : Fin 3 → ℝ => y 0) := continuous_apply 0
      have c1 : Continuous (fun y : Fin 3 → ℝ => y 1) := continuous_apply 1
      have c2 : Continuous (fun y : Fin 3 → ℝ => y 2) := continuous_apply 2
      exact (((c1.sub (c0.pow 2)).pow 2).add ((c2.sub (c0.pow 3)).pow 2) |>.add (c0.pow 8)).continuousAt
    exact hnum.div hden (denom_pos_of_ne_zero hx).ne'

private lemma f_rational :
    ∃ p q : MvPolynomial (Fin 3) ℝ, q ≠ 0 ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x q ≠ 0 →
        f x = MvPolynomial.eval x p / MvPolynomial.eval x q := by
  refine ⟨MvPolynomial.X 0 ^ 9,
    (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) ^ 2 +
      (MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3) ^ 2 + MvPolynomial.X 0 ^ 8, ?_, ?_⟩
  · intro hq
    have h1 := congr_arg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) hq
    simp at h1
  · intro x _
    simp [f, denom]

private lemma vec2_decomp (u : Fin 2 → ℝ) :
    u = u 0 • (![1, 0] : Fin 2 → ℝ) + u 1 • (![0, 1] : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma linear_map_decomp (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (u : Fin 2 → ℝ) :
    φ u = u 0 • φ ![1, 0] + u 1 • φ ![0, 1] := by
  conv_lhs => rw [vec2_decomp u]
  rw [map_add, map_smul, map_smul]

private lemma exists_hyperplane (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ u : Fin 2 → ℝ, a * φ u 0 + b * φ u 1 + c * φ u 2 = 0 := by
  set v : Fin 3 → ℝ := φ ![1, 0]
  set w : Fin 3 → ℝ := φ ![0, 1]
  have hlin : ∀ a b c : ℝ,
      a * v 0 + b * v 1 + c * v 2 = 0 →
      a * w 0 + b * w 1 + c * w 2 = 0 →
      ∀ u : Fin 2 → ℝ, a * φ u 0 + b * φ u 1 + c * φ u 2 = 0 := by
    intro a b c hv hw u
    rw [linear_map_decomp φ u]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u 0 * hv + u 1 * hw
  set c0 : ℝ := v 1 * w 2 - v 2 * w 1
  set c1 : ℝ := v 2 * w 0 - v 0 * w 2
  set c2 : ℝ := v 0 * w 1 - v 1 * w 0
  by_cases hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0
  · refine ⟨c0, c1, c2, hc, hlin c0 c1 c2 ?_ ?_⟩ <;> simp only [c0, c1, c2] <;> ring
  · push Not at hc
    rcases hc with ⟨hc0, hc1, hc2⟩
    by_cases hv0 : v 0 ≠ 0
    · refine ⟨v 1, -v 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hv0)), hlin _ _ _ ?_ ?_⟩
      · ring
      · simp only [c2] at hc2
        linarith
    · push Not at hv0
      by_cases hv1 : v 1 ≠ 0
      · refine ⟨0, v 2, -v 1, Or.inr (Or.inr (neg_ne_zero.mpr hv1)), hlin _ _ _ ?_ ?_⟩
        · ring
        · simp only [c0] at hc0
          linarith
      · push Not at hv1
        by_cases hv2 : v 2 ≠ 0
        · refine ⟨1, 0, 0, Or.inl one_ne_zero, hlin _ _ _ ?_ ?_⟩
          · simp [hv0]
          · have hw0 : w 0 = 0 := by
              have : v 2 * w 0 = 0 := by
                simp only [c1, hv0] at hc1
                linarith
              exact (mul_eq_zero.mp this).resolve_left hv2
            simp [hw0]
        · push Not at hv2
          by_cases hw0 : w 0 ≠ 0
          · refine ⟨w 1, -w 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hw0)), hlin _ _ _ ?_ ?_⟩
            · simp [hv0, hv1]
            · ring
          · push Not at hw0
            refine ⟨1, 0, 0, Or.inl one_ne_zero, hlin _ _ _ ?_ ?_⟩
            · simp [hv0]
            · simp [hw0]

private lemma cubic_lower_bound (α β : ℝ) :
    ∃ K > 0, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → K * t ^ 6 ≤ (α * t + β * t ^ 2 - t ^ 3) ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ
      refine ⟨1, one_pos, 1, one_pos, ?_⟩
      intro t _
      nlinarith [sq_nonneg (t ^ 3)]
    · refine ⟨β ^ 2 / 4, by positivity, min 1 (|β| / 2), by positivity, ?_⟩
      intro t ht
      have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
      have ht2 : |t| ≤ |β| / 2 := le_trans ht (min_le_right _ _)
      have hdiff : |β| / 2 ≤ |β - t| := by
        have htri := abs_sub_abs_le_abs_sub β t
        linarith
      have hsq : β ^ 2 / 4 ≤ (β - t) ^ 2 := by
        have h1 : (|β| / 2) ^ 2 ≤ |β - t| ^ 2 := by nlinarith [abs_nonneg β, abs_nonneg (β - t)]
        rw [div_pow, sq_abs, sq_abs] at h1
        linarith
      have ht2le : t ^ 2 ≤ 1 := by
        have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
        simpa [sq_abs] using this
      have hpow : t ^ 6 ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
      have hfact : (0 * t + β * t ^ 2 - t ^ 3) ^ 2 = t ^ 4 * (β - t) ^ 2 := by ring
      rw [hfact]
      nlinarith [sq_nonneg (t ^ 2), sq_nonneg β]
  · refine ⟨α ^ 2 / 4, by positivity, min 1 (|α| / (2 * (|β| + 1))), by positivity, ?_⟩
    intro t ht
    have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
    have ht2 : |t| ≤ |α| / (2 * (|β| + 1)) := le_trans ht (min_le_right _ _)
    have hdenpos : (0 : ℝ) < 2 * (|β| + 1) := by positivity
    have hmul : |t| * (2 * (|β| + 1)) ≤ |α| := (le_div_iff₀ hdenpos).mp ht2
    have hrem : |β * t - t ^ 2| ≤ |α| / 2 := by
      have h1 : |β * t - t ^ 2| ≤ |β * t| + |t ^ 2| := abs_sub _ _
      have h2 : |β * t| = |β| * |t| := abs_mul β t
      have h3 : |t ^ 2| ≤ |t| := by
        rw [abs_pow]
        nlinarith [abs_nonneg t]
      linarith
    have hdiff : |α| / 2 ≤ |α + (β * t - t ^ 2)| := by
      have htri := abs_sub_abs_le_abs_sub α (-(β * t - t ^ 2))
      rw [abs_neg, sub_neg_eq_add] at htri
      linarith
    have hsq : α ^ 2 / 4 ≤ (α + β * t - t ^ 2) ^ 2 := by
      have h1 : (|α| / 2) ^ 2 ≤ |α + (β * t - t ^ 2)| ^ 2 := by
        nlinarith [abs_nonneg α, abs_nonneg (α + (β * t - t ^ 2))]
      rw [div_pow, sq_abs, sq_abs] at h1
      have h3 : α + (β * t - t ^ 2) = α + β * t - t ^ 2 := by ring
      linarith [h3 ▸ h1]
    have ht2le : t ^ 2 ≤ 1 := by
      have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
      simpa [sq_abs] using this
    have hpow : t ^ 6 ≤ t ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have hfact : (α * t + β * t ^ 2 - t ^ 3) ^ 2 = t ^ 2 * (α + β * t - t ^ 2) ^ 2 := by ring
    rw [hfact]
    nlinarith [sq_nonneg t, sq_nonneg α]

private lemma quad_lower_bound (α : ℝ) :
    ∃ K > 0, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → K * t ^ 6 ≤ (α * t - t ^ 2) ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro t ht
    have ht2le : t ^ 2 ≤ 1 := by
      have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
      simpa [sq_abs] using this
    have hpow : t ^ 6 ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
    nlinarith
  · refine ⟨α ^ 2 / 4, by positivity, min 1 (|α| / 2), by positivity, ?_⟩
    intro t ht
    have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
    have ht2 : |t| ≤ |α| / 2 := le_trans ht (min_le_right _ _)
    have hdiff : |α| / 2 ≤ |α - t| := by
      have htri := abs_sub_abs_le_abs_sub α t
      linarith
    have hsq : α ^ 2 / 4 ≤ (α - t) ^ 2 := by
      have h1 : (|α| / 2) ^ 2 ≤ |α - t| ^ 2 := by nlinarith [abs_nonneg α, abs_nonneg (α - t)]
      rw [div_pow, sq_abs, sq_abs] at h1
      linarith
    have ht2le : t ^ 2 ≤ 1 := by
      have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
      simpa [sq_abs] using this
    have hpow : t ^ 6 ≤ t ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have hfact : (α * t - t ^ 2) ^ 2 = t ^ 2 * (α - t) ^ 2 := by ring
    rw [hfact]
    nlinarith [sq_nonneg t, sq_nonneg α]

private lemma abs_f_le_of_denom_lower {x : Fin 3 → ℝ} {K : ℝ} (hK : 0 < K)
    (hden : K * x 0 ^ 6 ≤ denom x) : |f x| ≤ K⁻¹ * |x 0| ^ 3 := by
  by_cases hx0 : x 0 = 0
  · simp [f, hx0]
  · have hx6 : 0 < K * x 0 ^ 6 := by positivity
    have hpos : 0 < denom x := lt_of_lt_of_le hx6 hden
    rw [f, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_pow]
    have h6 : |x 0| ^ 6 = x 0 ^ 6 := by
      have : |x 0| ^ 2 = x 0 ^ 2 := sq_abs (x 0)
      calc
        |x 0| ^ 6 = (|x 0| ^ 2) ^ 3 := by ring
        _ = (x 0 ^ 2) ^ 3 := by rw [this]
        _ = x 0 ^ 6 := by ring
    have hmul : K⁻¹ * |x 0| ^ 3 * (K * x 0 ^ 6) ≤ K⁻¹ * |x 0| ^ 3 * denom x :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have heq : K⁻¹ * |x 0| ^ 3 * (K * x 0 ^ 6) = |x 0| ^ 9 := by
      rw [← h6]
      field_simp [hK.ne']
    linarith

private lemma hyperplane_bound {a b c : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ x : Fin 3 → ℝ,
      a * x 0 + b * x 1 + c * x 2 = 0 → |x 0| ≤ δ → |f x| ≤ C * |x 0| ^ 3 := by
  by_cases hc : c ≠ 0
  · set α : ℝ := -a / c
    set β : ℝ := -b / c
    obtain ⟨K, hK, δ, hδ, hcub⟩ := cubic_lower_bound α β
    refine ⟨(1 + β ^ 2) / K, by positivity, δ, hδ, ?_⟩
    intro x hplane hx0
    have hx2 : x 2 = α * x 0 + β * x 1 := by
      dsimp only [α, β]
      field_simp [hc]
      linarith
    have hident : (1 + β ^ 2) * ((x 1 - x 0 ^ 2) ^ 2 + (x 2 - x 0 ^ 3) ^ 2) =
        (α * x 0 + β * x 0 ^ 2 - x 0 ^ 3) ^ 2 +
          ((x 1 - x 0 ^ 2) + β * (x 2 - x 0 ^ 3)) ^ 2 := by
      rw [hx2]
      ring
    have hsq : (α * x 0 + β * x 0 ^ 2 - x 0 ^ 3) ^ 2 ≤
        (1 + β ^ 2) * denom x := by
      unfold denom
      have h8 : 0 ≤ (1 + β ^ 2) * x 0 ^ 8 := by positivity
      nlinarith [sq_nonneg ((x 1 - x 0 ^ 2) + β * (x 2 - x 0 ^ 3))]
    have hK' : 0 < K / (1 + β ^ 2) := by positivity
    have hden : K / (1 + β ^ 2) * x 0 ^ 6 ≤ denom x := by
      have h1 : K * x 0 ^ 6 ≤ (1 + β ^ 2) * denom x := le_trans (hcub (x 0) hx0) hsq
      have hpos : (0 : ℝ) < 1 + β ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith
    have hres := abs_f_le_of_denom_lower hK' hden
    rwa [inv_div] at hres
  · push Not at hc
    by_cases hb : b ≠ 0
    · set α : ℝ := -a / b
      obtain ⟨K, hK, δ, hδ, hquad⟩ := quad_lower_bound α
      refine ⟨K⁻¹, by positivity, δ, hδ, ?_⟩
      intro x hplane hx0
      have hx1 : x 1 = α * x 0 := by
        rw [hc] at hplane
        dsimp only [α]
        field_simp [hb]
        linarith
      have hden : K * x 0 ^ 6 ≤ denom x := by
        have h1 : (α * x 0 - x 0 ^ 2) ^ 2 ≤ denom x := by
          unfold denom
          rw [hx1]
          nlinarith [sq_nonneg (x 2 - x 0 ^ 3), pow_nonneg (sq_nonneg (x 0)) 4]
        exact le_trans (hquad (x 0) hx0) h1
      exact abs_f_le_of_denom_lower hK hden
    · push Not at hb
      have ha : a ≠ 0 := by
        rcases habc with h | h | h
        · exact h
        · exact absurd hb h
        · exact absurd hc h
      refine ⟨1, one_pos, 1, one_pos, ?_⟩
      intro x hplane _
      have hx0 : x 0 = 0 := by
        rw [hb, hc] at hplane
        have : a * x 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left ha
      simp [f, hx0]

private lemma hasFDerivAt_f_comp (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    HasFDerivAt (f ∘ φ) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [Function.comp_apply, zero_add, map_zero, f_zero, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨a, b, c, habc, hplane⟩ := exists_hyperplane φ
  obtain ⟨C, hC, δ, hδ, hbound⟩ := hyperplane_bound habc
  set M : ℝ := |φ ![1, 0] 0| + |φ ![0, 1] 0| + 1
  have hM : 0 < M := by positivity
  set η : ℝ := min (δ / M) (min 1 (ε / (C * M ^ 3)))
  have hη : 0 < η := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) hη] with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hu_le_δ : ‖u‖ ≤ δ / M := le_of_lt (lt_of_lt_of_le hu (min_le_left _ _))
  have hu_le_1 : ‖u‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hu_le_ε : ‖u‖ ≤ ε / (C * M ^ 3) :=
    le_of_lt (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hφ0 : |φ u 0| ≤ M * ‖u‖ := by
    have hu_eq : φ u 0 = u 0 * φ ![1, 0] 0 + u 1 * φ ![0, 1] 0 := by
      rw [linear_map_decomp φ u]
      simp
    have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
    have hu1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
    calc
      |φ u 0| = |u 0 * φ ![1, 0] 0 + u 1 * φ ![0, 1] 0| := by rw [hu_eq]
      _ ≤ |u 0 * φ ![1, 0] 0| + |u 1 * φ ![0, 1] 0| := abs_add_le _ _
      _ = |u 0| * |φ ![1, 0] 0| + |u 1| * |φ ![0, 1] 0| := by rw [abs_mul, abs_mul]
      _ ≤ ‖u‖ * |φ ![1, 0] 0| + ‖u‖ * |φ ![0, 1] 0| := by
        gcongr
      _ ≤ M * ‖u‖ := by
        simp only [M]
        nlinarith [norm_nonneg u]
  have hφ0_δ : |φ u 0| ≤ δ := by
    calc
      |φ u 0| ≤ M * ‖u‖ := hφ0
      _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left hu_le_δ hM.le
      _ = δ := mul_div_cancel₀ δ hM.ne'
  have h1 : |f (φ u)| ≤ C * |φ u 0| ^ 3 := hbound (φ u) (hplane u) hφ0_δ
  have h2 : C * |φ u 0| ^ 3 ≤ C * (M * ‖u‖) ^ 3 := by
    gcongr
  have h3 : (M * ‖u‖) ^ 3 = M ^ 3 * ‖u‖ ^ 3 := mul_pow M ‖u‖ 3
  have h4 : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h5 : C * M ^ 3 * ‖u‖ ≤ ε := by
    have hCM : 0 < C * M ^ 3 := by positivity
    exact (le_div_iff₀' hCM).mp hu_le_ε
  have h6 : C * (M * ‖u‖) ^ 3 ≤ ε * ‖u‖ := by
    rw [h3]
    calc
      C * (M ^ 3 * ‖u‖ ^ 3) = (C * M ^ 3) * ‖u‖ ^ 3 := by ring
      _ ≤ (C * M ^ 3) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (C * M ^ 3 * ‖u‖) * ‖u‖ := by ring
      _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg u)
  simpa [Real.norm_eq_abs] using le_trans (le_trans h1 h2) h6

private lemma not_differentiableAt_f : ¬ DifferentiableAt ℝ f 0 := by
  intro hf
  set L : (Fin 3 → ℝ) →L[ℝ] ℝ := fderiv ℝ f 0
  have hL : HasFDerivAt f L 0 := hf.hasFDerivAt
  have hLzero : L = 0 := by
    ext v
    let φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun u => u 0 • v
        map_add' := fun u₁ u₂ => by simp [add_smul]
        map_smul' := fun r u => by simp [mul_smul] }
    have hcomp1 : HasFDerivAt (f ∘ φ) (L.comp φ.toContinuousLinearMap) 0 := by
      have hφ : HasFDerivAt (fun u : Fin 2 → ℝ => φ u) φ.toContinuousLinearMap 0 :=
        φ.toContinuousLinearMap.hasFDerivAt
      have h0 : φ 0 = 0 := map_zero φ
      exact HasFDerivAt.comp (0 : Fin 2 → ℝ) (h0 ▸ hL) hφ
    have hcomp2 : HasFDerivAt (f ∘ φ) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := hasFDerivAt_f_comp φ
    have heq : L.comp φ.toContinuousLinearMap = 0 := hcomp1.unique hcomp2
    have hval := congr_arg (fun T : (Fin 2 → ℝ) →L[ℝ] ℝ => T ![1, 0]) heq
    simpa [φ] using hval
  rw [hLzero] at hL
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL
  simp only [zero_add, f_zero, sub_zero, zero_apply] at hL
  rw [Asymptotics.isLittleO_iff] at hL
  have hev := hL (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set t : ℝ := min (ε / 2) (1 / 2)
  have htpos : 0 < t := by positivity
  have htε : t < ε := by
    have : t ≤ ε / 2 := min_le_left _ _
    linarith
  have ht1 : t ≤ 1 := by
    have : t ≤ 1 / 2 := min_le_right _ _
    linarith
  set x : Fin 3 → ℝ := ![t, t ^ 2, t ^ 3]
  have hx0 : x 0 = t := rfl
  have hx1 : x 1 = t ^ 2 := rfl
  have hx2 : x 2 = t ^ 3 := rfl
  have hnorm : ‖x‖ = t := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg htpos.le]
      intro i
      fin_cases i
      · simp [hx0, abs_of_pos htpos]
      · simp [hx1, abs_of_pos htpos]
        nlinarith
      · simp [hx2, abs_of_pos htpos]
        nlinarith [sq_nonneg t]
    · have h0 := norm_le_pi_norm x 0
      simpa [hx0, Real.norm_eq_abs, abs_of_pos htpos] using h0
  have hdist : dist x 0 < ε := by
    rw [dist_zero_right, hnorm]
    exact htε
  have hfx : f x = t := by
    rw [f, denom, hx0, hx1, hx2]
    field_simp [htpos.ne']
    ring
  have hle := hball hdist
  rw [hfx, hnorm, Real.norm_eq_abs, abs_of_pos htpos] at hle
  linarith

end Mo473113

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473113.main) := by
  intro h
  exact Mo473113.not_differentiableAt_f
    (h Mo473113.f Mo473113.f_continuous Mo473113.f_rational
      (fun φ => (Mo473113.hasFDerivAt_f_comp φ).differentiableAt))
