import OMAStatements.S_mo_315834

open Set Filter Topology

namespace OMA.S_mo_315834_Proof

private noncomputable def f (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2) - Real.cos (2 * x)

private noncomputable def f' (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2) + 2 * Real.sin (2 * x)

private noncomputable def f'' (x : ℝ) : ℝ :=
  1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) + 4 * Real.cos (2 * x)

private lemma hasDerivAt_f (x : ℝ) : HasDerivAt f (f' x) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hne : 1 + x ^ 2 ≠ 0 := ne_of_gt hpos
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    simpa using hsq.const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    have h := h1.sqrt hne
    convert h using 1
    have hsne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hsne]
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h := h2.cos
    convert h using 1
    ring
  have hsub := hsqrt.sub hcos
  have heq : x / Real.sqrt (1 + x ^ 2) - -2 * Real.sin (2 * x) = f' x := by
    unfold f'
    ring
  rw [← heq]
  exact hsub

private lemma deriv_f_eq : deriv f = f' := by
  ext x
  exact (hasDerivAt_f x).deriv

private lemma hasDerivAt_f' (x : ℝ) : HasDerivAt f' (f'' x) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hne : 1 + x ^ 2 ≠ 0 := ne_of_gt hpos
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt hspos
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    simpa using hsq.const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsne]
  have hdiv : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + t ^ 2))
      (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
    have h := (hasDerivAt_id x).div hsqrt hsne
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have heq : (1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        Real.sqrt (1 + x ^ 2) ^ 2 = 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
      rw [hsq]
      field_simp [hsne, hne]
      nlinarith [hsq]
    rw [← heq]
    exact h
  have hsin : HasDerivAt (fun t : ℝ => 2 * Real.sin (2 * t)) (4 * Real.cos (2 * x)) x := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h := h2.sin.const_mul 2
    have heq : 2 * (Real.cos (2 * x) * 2) = 4 * Real.cos (2 * x) := by ring
    rw [← heq]
    exact h
  exact hdiv.add hsin

private lemma f_even (x : ℝ) : f (-x) = f x := by
  unfold f
  rw [neg_sq, mul_neg, Real.cos_neg]

private lemma f_zero : f 0 = 0 := by
  simp [f]

private lemma main_proof : ∃ g : ℝ → ℝ,
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧
    ¬ ConvexOn ℝ Set.univ g ∧
    (∀ x : ℝ, x ≠ 0 → g 0 < g x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin g x ∧ IsLocalMin g y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv g x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv g)) := by
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => (hasDerivAt_f x).differentiableAt
  · rw [deriv_f_eq]
    exact fun x => (hasDerivAt_f' x).differentiableAt
  · intro hconv
    have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ Real.pi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 := by ring
    rw [hpt, f_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hmid
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlhs : 2 ≤ f (Real.pi / 2) := by
      unfold f
      have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
        have : 2 * (Real.pi / 2) = Real.pi := by ring
        rw [this, Real.cos_pi]
      have hsq : 1 ≤ Real.sqrt (1 + (Real.pi / 2) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith
      linarith
    have hrhs : f Real.pi < 4 := by
      unfold f
      have hcos : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
      have hsq : Real.sqrt (1 + Real.pi ^ 2) < 5 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      linarith
    linarith
  · intro x hx
    rw [f_zero]
    unfold f
    have hgt : 1 < Real.sqrt (1 + x ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith [sq_pos_of_ne_zero hx]
    have hcos : Real.cos (2 * x) ≤ 1 := Real.cos_le_one _
    linarith
  · have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hcomp : IsCompact (Icc (Real.pi / 2) (3 * Real.pi / 2)) := isCompact_Icc
    have hne : (Icc (Real.pi / 2) (3 * Real.pi / 2)).Nonempty :=
      ⟨Real.pi, by linarith, by linarith⟩
    have hcont : ContinuousOn f (Icc (Real.pi / 2) (3 * Real.pi / 2)) :=
      (Differentiable.continuous fun x => (hasDerivAt_f x).differentiableAt).continuousOn
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont
    have hf_pi : f Real.pi < 2.4 := by
      unfold f
      rw [Real.cos_two_pi]
      have hsq : Real.sqrt (1 + Real.pi ^ 2) < 3.4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      linarith
    have hf_left : 2.5 < f (Real.pi / 2) := by
      unfold f
      have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
        have : 2 * (Real.pi / 2) = Real.pi := by ring
        rw [this, Real.cos_pi]
      have hsq : 1.5 < Real.sqrt (1 + (Real.pi / 2) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]
        nlinarith
      linarith
    have hf_right : f Real.pi < f (3 * Real.pi / 2) := by
      unfold f
      have hcos : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
        have : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_pi]
      rw [Real.cos_two_pi, hcos]
      have hsq : Real.sqrt (1 + Real.pi ^ 2) ≤ Real.sqrt (1 + (3 * Real.pi / 2) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    have hle_pi : f x₀ ≤ f Real.pi := hx₀_min ⟨by linarith, by linarith⟩
    have hx₀_ne_left : x₀ ≠ Real.pi / 2 := by
      intro h; rw [h] at hle_pi; linarith
    have hx₀_ne_right : x₀ ≠ 3 * Real.pi / 2 := by
      intro h; rw [h] at hle_pi; linarith
    have hx₀_ioo : x₀ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
      ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_left.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_right⟩
    have hloc : IsLocalMin f x₀ := by
      apply Filter.eventually_of_mem (Ioo_mem_nhds hx₀_ioo.1 hx₀_ioo.2)
      intro y hy
      exact hx₀_min ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hloc_neg : IsLocalMin f (-x₀) := by
      have hnhds : Ioo (-(3 * Real.pi / 2)) (-(Real.pi / 2)) ∈ 𝓝 (-x₀) :=
        Ioo_mem_nhds (by linarith [hx₀_ioo.2]) (by linarith [hx₀_ioo.1])
      apply Filter.eventually_of_mem hnhds
      intro y hy
      rw [f_even, ← f_even y]
      exact hx₀_min ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨x₀, -x₀, by linarith [hx₀_ioo.1], by linarith [hx₀_ioo.1], by linarith [hx₀_ioo.1],
      hloc, hloc_neg⟩
  · refine ⟨3, fun x => ?_⟩
    rw [deriv_f_eq, Real.norm_eq_abs]
    unfold f'
    have h1 : |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
          div_le_one (Real.sqrt_pos.mpr (by positivity))]
      rw [Real.le_sqrt (abs_nonneg x) (by positivity), sq_abs]
      linarith
    have h2 : |2 * Real.sin (2 * x)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.abs_sin_le_one (2 * x)]
    calc |x / Real.sqrt (1 + x ^ 2) + 2 * Real.sin (2 * x)|
        ≤ |x / Real.sqrt (1 + x ^ 2)| + |2 * Real.sin (2 * x)| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add h1 h2
      _ = 3 := by norm_num
  · refine ⟨5, ?_⟩
    rw [deriv_f_eq]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_f' x).differentiableAt)
    intro x
    rw [(hasDerivAt_f' x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_ofNat, Real.norm_eq_abs]
    unfold f''
    have hden_ge : 1 ≤ (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by
      have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith
      have h2 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith
      nlinarith
    have h1 : |1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      exact hden_ge
    have h2 : |4 * Real.cos (2 * x)| ≤ 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Real.abs_cos_le_one (2 * x)]
    calc |1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) + 4 * Real.cos (2 * x)|
        ≤ |1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))| + |4 * Real.cos (2 * x)| := abs_add_le _ _
      _ ≤ 1 + 4 := add_le_add h1 h2
      _ = 5 := by norm_num

end OMA.S_mo_315834_Proof

theorem OMA.solution : type_of% @OMA.S_mo_315834.main :=
  OMA.S_mo_315834_Proof.main_proof
