import OMAStatements.S_arxiv_1811_05300

namespace OMA.P_arxiv_1811_05300

open OMA.S_arxiv_1811_05300

private lemma freq_pos (n : ℕ) : 0 < frequency n := by
  unfold frequency
  positivity

private lemma summable_heat_freq {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n : ℕ => heatWeight δ t n * frequency n) := by
  set c : ℝ := t * δ * (Real.pi / 2) ^ 2
  have hc : 0 < c := by positivity
  -- Compare with geometric series (1 / 2) * (exp (-c))^n via frequency n ^ 2 ≥ (2n+1) * (π/2)^2
  -- Actually exp(-c * (2n+1)^2) * (2n+1) ≤ C * exp(-c * n)
  have hgeom : Summable (fun n : ℕ => (Real.pi / (2 * c)) * (Real.exp (-c)) ^ n) := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun n => by
    unfold heatWeight frequency; positivity) (fun n => ?_) hgeom
  unfold heatWeight frequency
  have hfreq_sq : -(t * δ) * (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) ^ 2 =
      -(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp only [c]; ring
  rw [hfreq_sq]
  -- Use x ≤ exp(x) for x = c * (2n+1) and (2n+1)^2 = (2n+1)*(2n+1) ≥ (2n+1) + n
  have hn_ineq : ((2 * n + 1 : ℕ) : ℝ) + (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (2 * n + 1 : ℕ) + n ≤ (2 * n + 1 : ℕ) ^ 2 := by
      have : (2 * n + 1) ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by ring
      nlinarith
    exact_mod_cast this
  have hlin : c * ((2 * n + 1 : ℕ) : ℝ) ≤ Real.exp (c * ((2 * n + 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (c * ((2 * n + 1 : ℕ) : ℝ))]
  have hexp_le : Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ))) * (Real.exp (-c)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hprod_le : Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ))) * ((2 * n + 1 : ℕ) : ℝ) ≤ c⁻¹ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h1 : ((2 * n + 1 : ℕ) : ℝ) * c ≤ Real.exp (c * ((2 * n + 1 : ℕ) : ℝ)) := by linarith
    have h2 : ((2 * n + 1 : ℕ) : ℝ) ≤ c⁻¹ * Real.exp (c * ((2 * n + 1 : ℕ) : ℝ)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      exact h1
    linarith
  have hpos_rhs : 0 ≤ (Real.exp (-c)) ^ n := pow_nonneg (Real.exp_nonneg _) n
  have hstep1 : Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * ((2 * n + 1 : ℕ) : ℝ) ≤
      c⁻¹ * (Real.exp (-c)) ^ n := by
    calc Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * ((2 * n + 1 : ℕ) : ℝ)
        ≤ (Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ))) * (Real.exp (-c)) ^ n) * ((2 * n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ))) * ((2 * n + 1 : ℕ) : ℝ)) * (Real.exp (-c)) ^ n := by ring
      _ ≤ c⁻¹ * (Real.exp (-c)) ^ n := mul_le_mul_of_nonneg_right hprod_le hpos_rhs
  have hpi : 0 ≤ Real.pi / 4 := by positivity
  calc Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) / 2 *
        (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2))
      = (Real.exp (-(c * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * ((2 * n + 1 : ℕ) : ℝ)) * (Real.pi / 4) := by ring
    _ ≤ (c⁻¹ * (Real.exp (-c)) ^ n) * (Real.pi / 4) := mul_le_mul_of_nonneg_right hstep1 hpi
    _ ≤ (Real.pi / (2 * c)) * (Real.exp (-c)) ^ n := by
        have hle : c⁻¹ * (Real.pi / 4) ≤ Real.pi / (2 * c) := by
          have h1 : c⁻¹ * (Real.pi / 4) = Real.pi / (4 * c) := by
            field_simp [ne_of_gt hc]
          rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        nlinarith [hpos_rhs]

private lemma summable_heat {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n : ℕ => heatWeight δ t n) := by
  have h := summable_heat_freq hδ ht
  have hpi : 0 < Real.pi / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun n => by unfold heatWeight; positivity) (fun n => ?_)
    (h.mul_left (Real.pi / 2)⁻¹)
  have hge : Real.pi / 2 ≤ frequency n := by
    unfold frequency
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * n)
    nlinarith
  have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
  calc heatWeight δ t n = (Real.pi / 2)⁻¹ * (heatWeight δ t n * (Real.pi / 2)) := by
        field_simp [ne_of_gt hpi]
    _ ≤ (Real.pi / 2)⁻¹ * (heatWeight δ t n * frequency n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hge hw

private lemma hasDerivAt_kernel_sin_left {δ t x y : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun z => kernel Real.sin δ t z y)
      (∑' n : ℕ, heatWeight δ t n * frequency n * Real.cos (frequency n * x) * Real.sin (frequency n * y)) x := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_heat_freq hδ ht) isOpen_univ isPreconnected_univ
    (g := fun n z => heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * y))
    (g' := fun n z => heatWeight δ t n * frequency n * Real.cos (frequency n * z) * Real.sin (frequency n * y))
    (y₀ := x) ?_ ?_ (Set.mem_univ x) ?_ (Set.mem_univ x)
  · intro n z _
    have h1 : HasDerivAt (fun w => Real.sin (frequency n * w)) (Real.cos (frequency n * z) * frequency n) z := by
      have := (Real.hasDerivAt_sin (frequency n * z)).comp z ((hasDerivAt_id z).const_mul (frequency n))
      exact this.congr_deriv (by ring)
    have h2 := (h1.const_mul (heatWeight δ t n)).mul_const (Real.sin (frequency n * y))
    exact h2.congr_deriv (by ring)
  · intro n z _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    have hf : 0 ≤ frequency n := le_of_lt (freq_pos n)
    rw [abs_of_nonneg hw, abs_of_nonneg hf]
    have hc : |Real.cos (frequency n * z)| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin (frequency n * y)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : heatWeight δ t n * frequency n * |Real.cos (frequency n * z)| ≤ heatWeight δ t n * frequency n :=
      mul_le_of_le_one_right (mul_nonneg hw hf) hc
    exact (mul_le_of_le_one_right (by positivity) hs).trans h1
  · refine Summable.of_norm_bounded (summable_heat hδ ht) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    rw [abs_of_nonneg hw]
    have h1 : heatWeight δ t n * |Real.sin (frequency n * x)| ≤ heatWeight δ t n :=
      mul_le_of_le_one_right hw (Real.abs_sin_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1

private lemma hasDerivAt_kernel_cos_right {δ t x y : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun z => kernel Real.cos δ t x z)
      (∑' n : ℕ, -(heatWeight δ t n * frequency n * Real.cos (frequency n * x) * Real.sin (frequency n * y))) y := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_heat_freq hδ ht) isOpen_univ isPreconnected_univ
    (g := fun n z => heatWeight δ t n * Real.cos (frequency n * x) * Real.cos (frequency n * z))
    (g' := fun n z => -(heatWeight δ t n * frequency n * Real.cos (frequency n * x) * Real.sin (frequency n * z)))
    (y₀ := y) ?_ ?_ (Set.mem_univ y) ?_ (Set.mem_univ y)
  · intro n z _
    have h1 : HasDerivAt (fun w => Real.cos (frequency n * w)) (-Real.sin (frequency n * z) * frequency n) z := by
      have := (Real.hasDerivAt_cos (frequency n * z)).comp z ((hasDerivAt_id z).const_mul (frequency n))
      exact this.congr_deriv (by ring)
    have h2 := h1.const_mul (heatWeight δ t n * Real.cos (frequency n * x))
    exact h2.congr_deriv (by ring)
  · intro n z _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    have hf : 0 ≤ frequency n := le_of_lt (freq_pos n)
    rw [abs_of_nonneg hw, abs_of_nonneg hf]
    have h1 : heatWeight δ t n * frequency n * |Real.cos (frequency n * x)| ≤ heatWeight δ t n * frequency n :=
      mul_le_of_le_one_right (mul_nonneg hw hf) (Real.abs_cos_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1
  · refine Summable.of_norm_bounded (summable_heat hδ ht) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    rw [abs_of_nonneg hw]
    have h1 : heatWeight δ t n * |Real.cos (frequency n * x)| ≤ heatWeight δ t n :=
      mul_le_of_le_one_right hw (Real.abs_cos_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1

private lemma hasDerivAt_kernel_cos_left {δ t x y : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun z => kernel Real.cos δ t z y)
      (∑' n : ℕ, -(heatWeight δ t n * frequency n * Real.sin (frequency n * x) * Real.cos (frequency n * y))) x := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_heat_freq hδ ht) isOpen_univ isPreconnected_univ
    (g := fun n z => heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * y))
    (g' := fun n z => -(heatWeight δ t n * frequency n * Real.sin (frequency n * z) * Real.cos (frequency n * y)))
    (y₀ := x) ?_ ?_ (Set.mem_univ x) ?_ (Set.mem_univ x)
  · intro n z _
    have h1 : HasDerivAt (fun w => Real.cos (frequency n * w)) (-Real.sin (frequency n * z) * frequency n) z := by
      have := (Real.hasDerivAt_cos (frequency n * z)).comp z ((hasDerivAt_id z).const_mul (frequency n))
      exact this.congr_deriv (by ring)
    have h2 := (h1.const_mul (heatWeight δ t n)).mul_const (Real.cos (frequency n * y))
    exact h2.congr_deriv (by ring)
  · intro n z _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    have hf : 0 ≤ frequency n := le_of_lt (freq_pos n)
    rw [abs_of_nonneg hw, abs_of_nonneg hf]
    have h1 : heatWeight δ t n * frequency n * |Real.sin (frequency n * z)| ≤ heatWeight δ t n * frequency n :=
      mul_le_of_le_one_right (mul_nonneg hw hf) (Real.abs_sin_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
  · refine Summable.of_norm_bounded (summable_heat hδ ht) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    rw [abs_of_nonneg hw]
    have h1 : heatWeight δ t n * |Real.cos (frequency n * x)| ≤ heatWeight δ t n :=
      mul_le_of_le_one_right hw (Real.abs_cos_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1

private lemma hasDerivAt_kernel_sin_right {δ t x y : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun z => kernel Real.sin δ t x z)
      (∑' n : ℕ, heatWeight δ t n * frequency n * Real.sin (frequency n * x) * Real.cos (frequency n * y)) y := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_heat_freq hδ ht) isOpen_univ isPreconnected_univ
    (g := fun n z => heatWeight δ t n * Real.sin (frequency n * x) * Real.sin (frequency n * z))
    (g' := fun n z => heatWeight δ t n * frequency n * Real.sin (frequency n * x) * Real.cos (frequency n * z))
    (y₀ := y) ?_ ?_ (Set.mem_univ y) ?_ (Set.mem_univ y)
  · intro n z _
    have h1 : HasDerivAt (fun w => Real.sin (frequency n * w)) (Real.cos (frequency n * z) * frequency n) z := by
      have := (Real.hasDerivAt_sin (frequency n * z)).comp z ((hasDerivAt_id z).const_mul (frequency n))
      exact this.congr_deriv (by ring)
    have h2 := h1.const_mul (heatWeight δ t n * Real.sin (frequency n * x))
    exact h2.congr_deriv (by ring)
  · intro n z _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    have hf : 0 ≤ frequency n := le_of_lt (freq_pos n)
    rw [abs_of_nonneg hw, abs_of_nonneg hf]
    have h1 : heatWeight δ t n * frequency n * |Real.sin (frequency n * x)| ≤ heatWeight δ t n * frequency n :=
      mul_le_of_le_one_right (mul_nonneg hw hf) (Real.abs_sin_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
  · refine Summable.of_norm_bounded (summable_heat hδ ht) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    rw [abs_of_nonneg hw]
    have h1 : heatWeight δ t n * |Real.sin (frequency n * x)| ≤ heatWeight δ t n :=
      mul_le_of_le_one_right hw (Real.abs_sin_le_one _)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1

theorem solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  constructor
  · rw [(hasDerivAt_kernel_sin_left (x := x) (y := y) hδ ht).deriv,
      (hasDerivAt_kernel_cos_right (x := x) (y := y) hδ ht).deriv, tsum_neg, neg_neg]
  · rw [(hasDerivAt_kernel_cos_left (x := x) (y := y) hδ ht).deriv,
      (hasDerivAt_kernel_sin_right (x := x) (y := y) hδ ht).deriv, tsum_neg]

end OMA.P_arxiv_1811_05300

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main :=
  OMA.P_arxiv_1811_05300.solution
