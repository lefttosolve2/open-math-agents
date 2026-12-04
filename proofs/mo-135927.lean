import OMAStatements.S_mo_135927
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-135927`: in dimension `d = 1`, take `P = Metric.closedBall 0 2` and the symmetric
probability measure `μ = (1/4)(δ_{e} + δ_{-e} + δ_{√2 e} + δ_{-√2 e})` supported in `P`. Its real
Fourier transform is `transform μ ξ = (1/2) cos(2π t) + (1/2) cos(2π √2 t)` where `t = ⟪ξ, e⟫`.
Since `√2` is irrational, the two cosines can never both equal `-1`, so `transform μ ξ > -1` for
every `ξ`. On the other hand, using the odd Pell convergents `(1 - √2)^(2k+1) = a_k - b_k √2` and
setting `η_k = (b_k / 2) • e`, we obtain `transform μ η_k → -1`, so no global minimizer exists.
-/

open MeasureTheory OMA.S_mo_135927

private def pell : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => (3 * (pell k).1 + 4 * (pell k).2, 2 * (pell k).1 + 3 * (pell k).2)

private lemma pell_odd (k : ℕ) : Odd (pell k).1 ∧ Odd (pell k).2 := by
  induction k with
  | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨3 * a + 4 * b + 3, by dsimp only [pell]; omega⟩,
      ⟨2 * a + 3 * b + 2, by dsimp only [pell]; omega⟩⟩

private lemma pell_diff (k : ℕ) :
    ((pell k).1 : ℝ) - ((pell k).2 : ℝ) * Real.sqrt 2 = (1 - Real.sqrt 2) ^ (2 * k + 1) := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : (1 - Real.sqrt 2) ^ (2 * (k + 1) + 1) =
        (3 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ (2 * k + 1) := by
      have h2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by
        calc (1 - Real.sqrt 2) ^ 2 = 1 - 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
          _ = 3 - 2 * Real.sqrt 2 := by rw [hsq]; ring
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add, h2]
    rw [hpow, ← ih]
    dsimp only [pell]
    calc ((3 * (pell k).1 + 4 * (pell k).2 : ℕ) : ℝ) -
          ((2 * (pell k).1 + 3 * (pell k).2 : ℕ) : ℝ) * Real.sqrt 2
        = 3 * ((pell k).1 : ℝ) + 2 * ((pell k).2 : ℝ) * Real.sqrt 2 ^ 2 -
            (2 * ((pell k).1 : ℝ) + 3 * ((pell k).2 : ℝ)) * Real.sqrt 2 := by
          rw [hsq]; push_cast; ring
      _ = (3 - 2 * Real.sqrt 2) * (((pell k).1 : ℝ) - ((pell k).2 : ℝ) * Real.sqrt 2) := by ring

private lemma lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  let e : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hee : inner ℝ e e = 1 := by
    rw [PiLp.inner_apply]
    simp [e]
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hee]
    nlinarith [norm_nonneg e]
  let x₁ : Space 1 := e
  let x₂ : Space 1 := (Real.sqrt 2) • e
  let P : Set (Space 1) := Metric.closedBall (0 : Space 1) 2
  have hcompact : IsCompact P := isCompact_closedBall 0 2
  have hconvex : Convex ℝ P := convex_closedBall 0 2
  have hinterior : (interior P).Nonempty :=
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 2, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hsymm : ∀ x : Space 1, x ∈ P ↔ -x ∈ P := by
    intro x
    simp [P, Metric.mem_closedBall]
  have hx1_mem : x₁ ∈ P := by
    dsimp only [P]
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [he_norm]
  have hx2_mem : x₂ ∈ P := by
    dsimp only [P]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  let w : ENNReal := ENNReal.ofReal (1 / 4)
  let μ : Measure (Space 1) :=
    w • Measure.dirac x₁ + w • Measure.dirac (-x₁) +
    w • Measure.dirac x₂ + w • Measure.dirac (-x₂)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, mul_one, w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have hsum : (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num
    rw [hsum, ENNReal.ofReal_one]
  have hx1_not : x₁ ∉ Pᶜ := fun hm => hm hx1_mem
  have hnx1_not : -x₁ ∉ Pᶜ := fun hm => hm ((hsymm x₁).mp hx1_mem)
  have hx2_not : x₂ ∉ Pᶜ := fun hm => hm hx2_mem
  have hnx2_not : -x₂ ∉ Pᶜ := fun hm => hm ((hsymm x₂).mp hx2_mem)
  have hsupport : μ Pᶜ = 0 := by
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator_of_notMem hx1_not, Set.indicator_of_notMem hnx1_not,
      Set.indicator_of_notMem hx2_not, Set.indicator_of_notMem hnx2_not, mul_zero, add_zero]
  have hreflect : Measure.map (fun x : Space 1 => -x) μ = μ := by
    simp only [μ, Measure.map_add _ _ measurable_neg, Measure.map_smul,
      Measure.map_dirac' measurable_neg, neg_neg]
    ac_rfl
  obtain ⟨ξ, hξ⟩ := @h 1 P hcompact hconvex hinterior hsymm μ hprob hsupport hreflect
  have htr : ∀ ζ : Space 1, transform μ ζ =
      (1 / 2) * Real.cos (2 * Real.pi * inner ℝ ζ e) +
      (1 / 2) * Real.cos (2 * Real.pi * Real.sqrt 2 * inner ℝ ζ e) := by
    intro ζ
    let g : Space 1 → ℝ := fun x => Real.cos (2 * Real.pi * inner ℝ ζ x)
    have hg_cont : Continuous g :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
    have hdirac : ∀ z : Space 1, Integrable g (w • Measure.dirac z) := fun z =>
      ((integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure ENNReal.ofReal_ne_top
    have h12 := (hdirac x₁).add_measure (hdirac (-x₁))
    have h123 := h12.add_measure (hdirac x₂)
    change ∫ x, g x ∂μ = _
    dsimp only [μ]
    rw [integral_add_measure h123 (hdirac (-x₂)), integral_add_measure h12 (hdirac x₂),
      integral_add_measure (hdirac x₁) (hdirac (-x₁))]
    simp only [integral_smul_measure, integral_dirac, w,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), smul_eq_mul]
    have hg_neg : ∀ z : Space 1, g (-z) = g z := fun z => by
      dsimp only [g]
      rw [inner_neg_right, mul_neg, Real.cos_neg]
    rw [hg_neg x₁, hg_neg x₂]
    dsimp only [g, x₁, x₂]
    rw [real_inner_smul_right]
    have hm : 2 * Real.pi * (Real.sqrt 2 * inner ℝ ζ e) =
        2 * Real.pi * Real.sqrt 2 * inner ℝ ζ e := by ring
    rw [hm]
    ring
  have hgt : -1 < transform μ ξ := by
    by_contra hle
    push Not at hle
    let t : ℝ := inner ℝ ξ e
    have htrξ : transform μ ξ =
        (1 / 2) * Real.cos (2 * Real.pi * t) +
        (1 / 2) * Real.cos (2 * Real.pi * Real.sqrt 2 * t) := htr ξ
    have hb1 : -1 ≤ Real.cos (2 * Real.pi * t) := (abs_le.mp (Real.abs_cos_le_one _)).1
    have hb2 : -1 ≤ Real.cos (2 * Real.pi * Real.sqrt 2 * t) := (abs_le.mp (Real.abs_cos_le_one _)).1
    have hc1 : Real.cos (2 * Real.pi * t) = -1 := by linarith
    have hc2 : Real.cos (2 * Real.pi * Real.sqrt 2 * t) = -1 := by linarith
    obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hc1
    obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.mp hc2
    have hm' : 2 * t = 2 * (m : ℝ) + 1 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc Real.pi * (2 * t) = 2 * Real.pi * t := by ring
        _ = Real.pi + (m : ℝ) * (2 * Real.pi) := hm.symm
        _ = Real.pi * (2 * (m : ℝ) + 1) := by ring
    have hn' : 2 * Real.sqrt 2 * t = 2 * (n : ℝ) + 1 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc Real.pi * (2 * Real.sqrt 2 * t) = 2 * Real.pi * Real.sqrt 2 * t := by ring
        _ = Real.pi + (n : ℝ) * (2 * Real.pi) := hn.symm
        _ = Real.pi * (2 * (n : ℝ) + 1) := by ring
    have hm_ne : (2 * m + 1 : ℤ) ≠ 0 := by omega
    have hm_ne_r : ((2 * m + 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    have hrat : Real.sqrt 2 = ((2 * n + 1 : ℤ) : ℝ) / ((2 * m + 1 : ℤ) : ℝ) := by
      rw [eq_div_iff hm_ne_r]
      push_cast
      calc Real.sqrt 2 * (2 * (m : ℝ) + 1) = Real.sqrt 2 * (2 * t) := by rw [hm']
        _ = 2 * Real.sqrt 2 * t := by ring
        _ = 2 * (n : ℝ) + 1 := hn'
    exact (irrational_iff_ne_rational _).mp irrational_sqrt_two (2 * n + 1) (2 * m + 1) hm_ne hrat
  let ε : ℝ := transform μ ξ + 1
  have hε_pos : 0 < ε := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / ε + 1)
  have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast lt_two_pow k
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have habs12 : |1 - Real.sqrt 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let δ : ℝ := (((pell k).1 : ℝ) - ((pell k).2 : ℝ) * Real.sqrt 2) * Real.pi
  have hdelta_lt : |δ| < ε := by
    have h1 : |δ| = |1 - Real.sqrt 2| ^ (2 * k + 1) * Real.pi := by
      dsimp only [δ]
      rw [abs_mul, pell_diff, abs_pow, abs_of_pos Real.pi_pos]
    have h2 : |1 - Real.sqrt 2| ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) habs12 _
    have h3 : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (1 / 2 : ℝ) ^ k < ε / Real.pi := by
      rw [one_div_pow, div_lt_div_iff₀ (by positivity) Real.pi_pos]
      have hlt : Real.pi / ε < (2 : ℝ) ^ k := lt_trans (by linarith) hk2
      have hmul : Real.pi < (2 : ℝ) ^ k * ε := (div_lt_iff₀ hε_pos).mp hlt
      linarith
    have h5 : |1 - Real.sqrt 2| ^ (2 * k + 1) < ε / Real.pi := lt_of_le_of_lt (h2.trans h3) h4
    rw [h1]
    have h6 : |1 - Real.sqrt 2| ^ (2 * k + 1) * Real.pi < (ε / Real.pi) * Real.pi :=
      mul_lt_mul_of_pos_right h5 Real.pi_pos
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h6
  let η : Space 1 := (((pell k).2 : ℝ) / 2) • e
  have hη_inner : inner ℝ η e = ((pell k).2 : ℝ) / 2 := by
    dsimp only [η]
    rw [real_inner_smul_left, hee, mul_one]
  obtain ⟨⟨ra, hra⟩, ⟨rb, hrb⟩⟩ := pell_odd k
  have hcos1 : Real.cos (2 * Real.pi * inner ℝ η e) = -1 := by
    rw [hη_inner, hrb]
    have heq : 2 * Real.pi * (((2 * rb + 1 : ℕ) : ℝ) / 2) = (rb : ℕ) * (2 * Real.pi) + Real.pi := by
      push_cast; ring
    rw [heq]
    exact Real.cos_nat_mul_two_pi_add_pi rb
  have hcos2 : Real.cos (2 * Real.pi * Real.sqrt 2 * inner ℝ η e) = -Real.cos δ := by
    rw [hη_inner]
    have heq : 2 * Real.pi * Real.sqrt 2 * (((pell k).2 : ℝ) / 2) =
        (Real.pi - δ) + (ra : ℤ) * (2 * Real.pi) := by
      dsimp only [δ]
      rw [hra]
      push_cast
      ring
    rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
  have hcos_ge : 1 - |δ| ≤ Real.cos δ := by
    have hlip := Real.abs_cos_sub_cos_le δ 0
    rw [Real.cos_zero, sub_zero] at hlip
    linarith [(abs_le.mp hlip).1]
  have htrη : transform μ η ≤ -1 + |δ| / 2 := by
    rw [htr η, hcos1, hcos2]
    linarith
  have hmin : transform μ ξ ≤ transform μ η := hξ η
  have hdn : 0 ≤ |δ| := abs_nonneg δ
  linarith
