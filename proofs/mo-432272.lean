import OMAStatements.S_mo_432272

-- Problem: For $\Phi$ a majorant of $1_{[-1/2,1/2]}$, how small can the total variation of $\widehat\Phi$ be?
-- Upstream: formal-conjectures statements/mo-432272.lean:0 (declaration OMA.S_mo_432272.main)
-- Credit: @lettucrisp
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set FourierTransform Real Filter Topology BigOperators

namespace OMA_mo432272

noncomputable section

/-! ### Part 1: Elementary trigonometric and polynomial inequalities for the extremizer -/

private lemma sin_ge_id_div_half_pi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.sin (π / 2 * t) := by
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < t := by
    by_contra h0
    have : t = 0 := by linarith
    subst this; simp at hlt
  have ht_lt1 : t < 1 := by
    by_contra h1
    have : t = 1 := by linarith
    subst this; simp at hlt
  let h : ℝ → ℝ := fun s => Real.sin (π / 2 * s) - s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (π / 2 * Real.cos (π / 2 * s) - 1) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (π / 2)
    have h2 := h1.sin
    exact (h2.sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hcont : Continuous h := by fun_prop
  obtain ⟨c₁, ⟨hc1_lo, hc1_hi⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope h
    (fun s => π / 2 * Real.cos (π / 2 * s) - 1) ht_pos hcont.continuousOn
    (fun s _ => hh_deriv s)
  obtain ⟨c₂, ⟨hc2_lo, hc2_hi⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope h
    (fun s => π / 2 * Real.cos (π / 2 * s) - 1) ht_lt1 hcont.continuousOn
    (fun s _ => hh_deriv s)
  have h0 : h 0 = 0 := by simp [h]
  have h1 : h 1 = 0 := by simp [h]
  have hht : h t < 0 := by dsimp [h]; linarith
  have hc1_neg : π / 2 * Real.cos (π / 2 * c₁) - 1 < 0 := by
    rw [hc1_eq, h0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hht ht_pos
  have hc2_pos : 0 < π / 2 * Real.cos (π / 2 * c₂) - 1 := by
    rw [hc2_eq, h1, zero_sub]
    exact div_pos (by linarith) (by linarith)
  have hcos_lt : Real.cos (π / 2 * c₂) < Real.cos (π / 2 * c₁) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · nlinarith [Real.pi_pos]
  nlinarith [Real.pi_pos]

private lemma cos_ge_one_sub_sq {y : ℝ} (hy : 0 ≤ y) : 1 - y ^ 2 / 2 ≤ Real.cos y := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (z - Real.sin z) z := by
    intro z
    have d1 := Real.hasDerivAt_cos z
    have d2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-z) z := by
      exact (((hasDerivAt_pow 2 z).div_const 2).const_sub 1).congr_deriv (by ring)
    exact (d1.sub d2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [interior_Ici] at hz
        rw [(hderiv z).deriv]
        linarith [Real.sin_le (le_of_lt hz)])
  have := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  simp at this
  linarith

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
      (Real.cos z - (1 - z ^ 2 / 2)) z := by
    intro z
    have d1 := Real.hasDerivAt_sin z
    have d2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - z ^ 2 / 2) z := by
      exact ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv (by ring)
    exact d1.sub d2
  have hmono : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [interior_Ici] at hz
        rw [(hderiv z).deriv]
        linarith [cos_ge_one_sub_sq (le_of_lt hz)])
  have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  simp at this
  linarith

private lemma cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h4 : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have hderiv : ∀ z : ℝ, HasDerivAt (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
        (Real.sin z - (z - z ^ 3 / 6)) z := by
      intro z
      have d1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-z + z ^ 3 / 6) z := by
        have da := ((hasDerivAt_pow 2 z).div_const 2).const_sub 1
        have db := (hasDerivAt_pow 4 z).div_const 24
        exact (da.add db).congr_deriv (by ring)
      exact (d1.sub (Real.hasDerivAt_cos z)).congr_deriv (by ring)
    have hmono : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Ici] at hz
          rw [(hderiv z).deriv]
          linarith [sin_ge_sub_cube (le_of_lt hz)])
    have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    simp at this
    linarith
  have h5 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
    intro y hy
    have hderiv : ∀ z : ℝ, HasDerivAt (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
        ((1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) z := by
      intro z
      have d1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - z ^ 2 / 2 + z ^ 4 / 24) z := by
        have da := (hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)
        have db := (hasDerivAt_pow 5 z).div_const 120
        exact (da.add db).congr_deriv (by ring)
      exact d1.sub (Real.hasDerivAt_sin z)
    have hmono : MonotoneOn (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Ici] at hz
          rw [(hderiv z).deriv]
          linarith [h4 z (le_of_lt hz)])
    have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    simp at this
    linarith
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      ((z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) z := by
    intro z
    have d1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
        (-(z - z ^ 3 / 6 + z ^ 5 / 120)) z := by
      have da := ((hasDerivAt_pow 2 z).div_const 2).const_sub 1
      have db := (hasDerivAt_pow 4 z).div_const 24
      have dc := (hasDerivAt_pow 6 z).div_const 720
      exact ((da.add db).sub dc).congr_deriv (by ring)
    exact ((Real.hasDerivAt_cos z).sub d1).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [interior_Ici] at hz
        rw [(hderiv z).deriv]
        linarith [h5 z (le_of_lt hz)])
  have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  simp at this
  linarith

private lemma cos_half_pi_ge_middle {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) * (1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4) ≤
      Real.cos (π / 2 * t) := by
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith
  have hpi3_hi : π ^ 3 < (31.01 : ℝ) := by nlinarith
  have hpi4_lo : (97.39 : ℝ) < π ^ 4 := by nlinarith
  have hpi6_hi : π ^ 6 < (962 : ℝ) := by nlinarith
  by_cases ht_half : t ≤ 1 / 2
  · have hcos := cos_ge_deg6 (show 0 ≤ π / 2 * t by nlinarith)
    have hpoly : (1 - t ^ 2) * (1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4) ≤
        1 - (π / 2 * t) ^ 2 / 2 + (π / 2 * t) ^ 4 / 24 - (π / 2 * t) ^ 6 / 720 := by
      set u := t ^ 2
      have hu0 : 0 ≤ u := sq_nonneg t
      have hu1 : u ≤ 1 / 4 := by nlinarith
      have hdiff : (1 - (π / 2 * t) ^ 2 / 2 + (π / 2 * t) ^ 4 / 24 - (π / 2 * t) ^ 6 / 720) -
          (1 - t ^ 2) * (1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4) =
          u * ((126 / 100 - π ^ 2 / 8) + (π ^ 4 / 384 - (π / 4 - 48 / 100)) * u +
               ((π / 4 - 74 / 100) - π ^ 6 / 46080) * u ^ 2) := by
        dsimp [u]; ring
      have hc0 : (0.026 : ℝ) ≤ 126 / 100 - π ^ 2 / 8 := by linarith
      have hc1 : (-0.06 : ℝ) ≤ π ^ 4 / 384 - (π / 4 - 48 / 100) := by linarith
      have hc2 : (0.02 : ℝ) ≤ (π / 4 - 74 / 100) - π ^ 6 / 46080 := by linarith
      have hinner : 0 ≤ (126 / 100 - π ^ 2 / 8) + (π ^ 4 / 384 - (π / 4 - 48 / 100)) * u +
          ((π / 4 - 74 / 100) - π ^ 6 / 46080) * u ^ 2 := by
        nlinarith [sq_nonneg u]
      have : 0 ≤ u * ((126 / 100 - π ^ 2 / 8) + (π ^ 4 / 384 - (π / 4 - 48 / 100)) * u +
          ((π / 4 - 74 / 100) - π ^ 6 / 46080) * u ^ 2) := mul_nonneg hu0 hinner
      linarith
    linarith
  · push Not at ht_half
    set s := 1 - t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 2 := by linarith
    have hcos_eq : Real.cos (π / 2 * t) = Real.sin (π / 2 * s) := by
      rw [show π / 2 * t = π / 2 - π / 2 * s by dsimp [s]; ring, Real.cos_pi_div_two_sub]
    rw [hcos_eq]
    have hsin := sin_ge_sub_cube (show 0 ≤ π / 2 * s by nlinarith)
    have hpoly : (1 - t ^ 2) * (1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4) ≤
        π / 2 * s - (π / 2 * s) ^ 3 / 6 := by
      have ht_eq : t = 1 - s := by dsimp [s]; ring
      rw [ht_eq]
      set b := π / 4 - 74 / 100
      have hb_lo : (0.04537 : ℝ) < b := by dsimp [b]; linarith [hpi_lo]
      have hb_hi : b < (0.04540 : ℝ) := by dsimp [b]; linarith [hpi_hi]
      have hfac : (π / 2 * s - (π / 2 * s) ^ 3 / 6) -
          (1 - (1 - s) ^ 2) * (1 - (26 / 100 : ℝ) * (1 - s) ^ 2 + b * (1 - s) ^ 4) =
          s ^ 2 * ((π / 4 + 8 * b - 104 / 100) +
            (104 / 100 - 16 * b - π ^ 3 / 48) * s +
            (14 * b - 26 / 100) * s ^ 2 +
            (-6 * b) * s ^ 3 + b * s ^ 4) := by
        dsimp [b]; ring
      have hc2 : (0.108 : ℝ) ≤ π / 4 + 8 * b - 104 / 100 := by linarith [hpi_lo, hb_lo]
      have hc3 : (-0.333 : ℝ) ≤ 104 / 100 - 16 * b - π ^ 3 / 48 := by linarith [hb_hi, hpi3_hi]
      have hc4 : (0.375 : ℝ) ≤ 14 * b - 26 / 100 := by linarith [hb_lo]
      have hc5 : (-0.273 : ℝ) ≤ -6 * b := by linarith [hb_hi]
      have hc6 : (0.045 : ℝ) ≤ b := by linarith [hb_lo]
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      have hs4 : 0 ≤ s ^ 4 := by positivity
      have hquad : (0 : ℝ) ≤ 0.108 - 0.333 * s + 0.2385 * s ^ 2 := by
        have hident : 0.108 - 0.333 * s + 0.2385 * s ^ 2 =
            0.2385 * (1 / 2 - s) ^ 2 + 0.0945 * (1 / 2 - s) + 0.001125 := by ring
        rw [hident]
        have hsq : 0 ≤ (1 / 2 - s) ^ 2 := sq_nonneg _
        linarith
      have h34 : 0.2385 * s ^ 2 ≤ (14 * b - 26 / 100) * s ^ 2 + (-6 * b) * s ^ 3 := by
        have hlin : (0.2385 : ℝ) ≤ (14 * b - 26 / 100) + (-6 * b) * s := by
          have : (-0.273 : ℝ) * (1 / 2) ≤ (-6 * b) * s := by nlinarith only [hc5, hs0, hs1]
          linarith [hc4]
        have hmul := mul_le_mul_of_nonneg_right hlin hs2
        linarith
      have h1 : (-0.333 : ℝ) * s ≤ (104 / 100 - 16 * b - π ^ 3 / 48) * s :=
        mul_le_mul_of_nonneg_right hc3 hs0
      have h5 : (0 : ℝ) ≤ b * s ^ 4 := mul_nonneg (by linarith [hc6]) hs4
      have hinner : 0 ≤ (π / 4 + 8 * b - 104 / 100) +
          (104 / 100 - 16 * b - π ^ 3 / 48) * s +
          (14 * b - 26 / 100) * s ^ 2 + (-6 * b) * s ^ 3 + b * s ^ 4 := by
        linarith [hc2, h1, h34, h5, hquad]
      have hmul := mul_nonneg hs2 hinner
      linarith [hfac, hmul]
    linarith

/-! ### Part 2: Explicit extremizer `g₀`, `g`, `f₀`, `f` -/

private def c0 : ℝ := (16 / π ^ 2 + 1) / 2
private def c1 : ℝ := (1 - 16 / π ^ 2) / 2

private lemma c0_add_c1 : c0 + c1 = 1 := by unfold c0 c1; ring
private lemma c0_sub_c1 : c0 - c1 = 16 / π ^ 2 := by unfold c0 c1; ring
private lemma c0_pos : 0 < c0 := by unfold c0; positivity
private lemma c1_neg : c1 < 0 := by
  unfold c1
  have hpi : π < 4 := by linarith [Real.pi_lt_d4]
  have hpi2 : π ^ 2 < 16 := by nlinarith [Real.pi_pos]
  have : 1 < 16 / π ^ 2 := (one_lt_div (sq_pos_of_pos Real.pi_pos)).mpr hpi2
  linarith

private def g0 (ξ : ℝ) : ℝ :=
  if |ξ| ≤ 1 then
    (π ^ 2 / 8) * ((1 - |ξ|) * Real.cos (π * ξ) + Real.sin (π * |ξ|) / π)
  else 0

private def g (ξ : ℝ) : ℝ :=
  c0 * g0 ξ + (c1 / 2) * (g0 (ξ - 1) + g0 (ξ + 1))

private def f0 (x : ℝ) : ℝ :=
  if |x| = 1 / 2 then π ^ 2 / 16
  else (Real.cos (π * x) / (1 - 4 * x ^ 2)) ^ 2

def fExt (x : ℝ) : ℝ :=
  f0 x * (c0 + c1 * Real.cos (2 * π * x))

private lemma g0_even (ξ : ℝ) : g0 (-ξ) = g0 ξ := by
  unfold g0
  simp [abs_neg, Real.cos_neg]

private lemma g0_zero : g0 0 = π ^ 2 / 8 := by
  unfold g0
  simp

private lemma g0_of_ge_one {ξ : ℝ} (h : 1 ≤ |ξ|) : g0 ξ = 0 := by
  unfold g0
  split_ifs with hle
  · have heq : |ξ| = 1 := le_antisymm hle h
    have hcos : Real.cos (π * ξ) = -1 := by
      rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> simp
    rw [heq, mul_one, Real.sin_pi]; ring
  · rfl

private lemma g0_continuous : Continuous g0 := by
  have h1 : Continuous (fun ξ : ℝ =>
      (π ^ 2 / 8) * ((1 - |ξ|) * Real.cos (π * ξ) + Real.sin (π * |ξ|) / π)) := by fun_prop
  have hmatch : ∀ ξ : ℝ, |ξ| = 1 →
      (π ^ 2 / 8) * ((1 - |ξ|) * Real.cos (π * ξ) + Real.sin (π * |ξ|) / π) = 0 := by
    intro ξ h; rw [h, mul_one, Real.sin_pi]; ring
  have heq : g0 = fun ξ => if ξ ∈ Icc (-1 : ℝ) 1 then
      (π ^ 2 / 8) * ((1 - |ξ|) * Real.cos (π * ξ) + Real.sin (π * |ξ|) / π) else 0 := by
    ext ξ; unfold g0
    by_cases h : |ξ| ≤ 1
    · rw [if_pos h, if_pos (Set.mem_Icc.mpr (abs_le.mp h))]
    · rw [if_neg h, if_neg (fun h' => h (abs_le.mpr (Set.mem_Icc.mp h')))]
  rw [heq]
  refine Continuous.if ?_ h1 continuous_const
  intro ξ hξ
  simp only [Set.ofPred_mem_eq] at hξ
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
  rcases hξ with rfl | rfl
  · exact hmatch (-1) (by norm_num)
  · exact hmatch 1 (by norm_num)

private lemma g_continuous : Continuous g := by
  unfold g
  have h2 : Continuous (fun ξ : ℝ => g0 (ξ - 1)) :=
    g0_continuous.comp (continuous_id.sub continuous_const)
  have h3 : Continuous (fun ξ : ℝ => g0 (ξ + 1)) :=
    g0_continuous.comp (continuous_id.add continuous_const)
  exact (continuous_const.mul g0_continuous).add (continuous_const.mul (h2.add h3))

private lemma g_even (ξ : ℝ) : g (-ξ) = g ξ := by
  unfold g
  have h1 : g0 (-ξ) = g0 ξ := g0_even ξ
  have h2 : g0 (-ξ - 1) = g0 (ξ + 1) := by
    rw [show -ξ - 1 = -(ξ + 1) by ring, g0_even]
  have h3 : g0 (-ξ + 1) = g0 (ξ - 1) := by
    rw [show -ξ + 1 = -(ξ - 1) by ring, g0_even]
  rw [h1, h2, h3]; ring

private lemma g_eq_zero_of_two_le {ξ : ℝ} (h : 2 ≤ |ξ|) : g ξ = 0 := by
  unfold g
  have h1 : 1 ≤ |ξ| := by linarith
  have h2 : 1 ≤ |ξ - 1| := by
    rcases le_or_gt 0 ξ with h0 | h0
    · rw [abs_of_nonneg h0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h0] at h
      rw [abs_of_neg (by linarith)]; linarith
  have h3 : 1 ≤ |ξ + 1| := by
    rcases le_or_gt 0 ξ with h0 | h0
    · rw [abs_of_nonneg h0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h0] at h
      rw [abs_of_neg (by linarith)]; linarith
  rw [g0_of_ge_one h1, g0_of_ge_one h2, g0_of_ge_one h3]; ring

private lemma g_zero : g 0 = c0 * (π ^ 2 / 8) := by
  unfold g
  rw [g0_zero, zero_sub, zero_add, g0_of_ge_one (by norm_num), g0_of_ge_one (by norm_num)]
  ring

private lemma g_one : g 1 = (c1 / 2) * (π ^ 2 / 8) := by
  unfold g
  rw [g0_of_ge_one (by norm_num), sub_self, g0_zero, g0_of_ge_one (by norm_num)]
  ring

private lemma g0_antitoneOn : AntitoneOn g0 (Icc 0 1) := by
  let h : ℝ → ℝ := fun ξ => (π ^ 2 / 8) * ((1 - ξ) * Real.cos (π * ξ) + Real.sin (π * ξ) / π)
  have heq : EqOn g0 h (Icc 0 1) := by
    intro ξ hξ
    unfold g0
    have habs : |ξ| = ξ := abs_of_nonneg hξ.1
    rw [if_pos (by rw [habs]; exact hξ.2), habs]
  have hderiv : ∀ ξ : ℝ, HasDerivAt h (-(π ^ 3 / 8) * (1 - ξ) * Real.sin (π * ξ)) ξ := by
    intro ξ
    have d1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub 1
    have d2 : HasDerivAt (fun x : ℝ => Real.cos (π * x)) (-Real.sin (π * ξ) * π) ξ := by
      have hlin : HasDerivAt (fun x : ℝ => π * x) π ξ := by
        simpa using (hasDerivAt_id ξ).const_mul π
      exact hlin.cos
    have d3 : HasDerivAt (fun x : ℝ => Real.sin (π * x) / π) (Real.cos (π * ξ)) ξ := by
      have hlin : HasDerivAt (fun x : ℝ => π * x) π ξ := by
        simpa using (hasDerivAt_id ξ).const_mul π
      have hpi : π ≠ 0 := Real.pi_ne_zero
      exact (hlin.sin.div_const π).congr_deriv (by field_simp)
    have dprod := (d1.mul d2).add d3
    exact (dprod.const_mul (π ^ 2 / 8)).congr_deriv (by ring)
  have hanti : AntitoneOn h (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop)
      (fun ξ _ => (hderiv ξ).differentiableAt.differentiableWithinAt)
      (fun ξ hξ => by
        rw [interior_Icc] at hξ
        rw [(hderiv ξ).deriv]
        have hsin : 0 ≤ Real.sin (π * ξ) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, hξ.1]) (by nlinarith [Real.pi_pos, hξ.2])
        have h1 : 0 ≤ 1 - ξ := by linarith [hξ.2]
        have hmul : 0 ≤ (1 - ξ) * Real.sin (π * ξ) := mul_nonneg h1 hsin
        have hpi3 : 0 ≤ π ^ 3 / 8 := by positivity
        nlinarith only [hmul, hpi3])
  intro a ha b hb hab
  rw [heq ha, heq hb]
  exact hanti ha hb hab

private lemma g_antitoneOn_0_1 : AntitoneOn g (Icc 0 1) := by
  intro a ha b hb hab
  unfold g
  have h1 : g0 b ≤ g0 a := g0_antitoneOn ha hb hab
  have h2 : g0 (a - 1) ≤ g0 (b - 1) := by
    rw [← g0_even (a - 1), ← g0_even (b - 1)]
    have ha' : -(a - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : -(b - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    exact g0_antitoneOn hb' ha' (by linarith)
  have h3a : g0 (a + 1) = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith [ha.1])]; linarith [ha.1])
  have h3b : g0 (b + 1) = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.1])
  rw [h3a, h3b]
  nlinarith [c0_pos, c1_neg]

private lemma g_monotoneOn_1_inf : MonotoneOn g (Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  unfold g
  have h1a : g0 a = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; exact ha)
  have h1b : g0 b = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; exact hb)
  have h3a : g0 (a + 1) = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h3b : g0 (b + 1) = 0 := g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [h1a, h1b, h3a, h3b]
  have h2 : g0 (b - 1) ≤ g0 (a - 1) := by
    by_cases hb2 : b ≤ 2
    · exact g0_antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · rw [g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; linarith)]
      by_cases ha2 : a ≤ 2
      · have h10 := g0_antitoneOn (a := a - 1) (b := 1) ⟨by linarith, by linarith⟩
          (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by linarith)
        have hg1 : g0 1 = 0 := g0_of_ge_one (by norm_num)
        linarith
      · rw [g0_of_ge_one (by rw [abs_of_nonneg (by linarith)]; linarith)]
  nlinarith only [h2, c1_neg]

lemma g_variation_le_4 : OMA.S_mo_432272.VariationAtMost (fun ξ => (g ξ : ℂ)) 4 := by
  -- Helper: any step |g y - g x| for x ≤ y is bounded by the variation of the monotone-piece decomposition!
  -- Define cumulative variation V(x) of g on (-∞, x]:
  let V : ℝ → ℝ := fun x =>
    if x ≤ -1 then -g x
    else if x ≤ 0 then -g (-1) + (g x - g (-1))
    else if x ≤ 1 then -g (-1) + (g 0 - g (-1)) + (g 0 - g x)
    else -g (-1) + (g 0 - g (-1)) + (g 0 - g 1) + (g x - g 1)
  have hg_neg1 : g (-1) = g 1 := g_even 1
  have hV_step : ∀ x y : ℝ, x ≤ y → |g y - g x| ≤ V y - V x := by
    -- Suffices to check when x, y lie in the SAME piece, then split across -1, 0, 1!
    have hsame_1 : ∀ x y : ℝ, x ≤ y → y ≤ -1 → |g y - g x| ≤ V y - V x := by
      intro x y hxy hy
      have hx : x ≤ -1 := le_trans hxy hy
      have hgy_le : g y ≤ g x := by
        have := g_monotoneOn_1_inf (by linarith : (1 : ℝ) ≤ -y) (by linarith : (1 : ℝ) ≤ -x) (by linarith)
        rwa [g_even, g_even] at this
      simp only [V, if_pos hx, if_pos hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    have hsame_2 : ∀ x y : ℝ, -1 ≤ x → x ≤ y → y ≤ 0 → |g y - g x| ≤ V y - V x := by
      intro x y hx hxy hy
      have hgx_le : g x ≤ g y := by
        have := g_antitoneOn_0_1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -y ≤ -x)
        rwa [g_even, g_even] at this
      have hVx : V x = -g (-1) + (g x - g (-1)) := by
        dsimp [V]
        by_cases h1 : x ≤ -1
        · rw [if_pos h1]; have : x = -1 := le_antisymm h1 hx; subst this; ring
        · rw [if_neg h1, if_pos (le_trans hxy hy)]
      have hVy : V y = -g (-1) + (g y - g (-1)) := by
        dsimp [V]
        by_cases h1 : y ≤ -1
        · rw [if_pos h1]; have : y = -1 := le_antisymm h1 (le_trans hx hxy); subst this; ring
        · rw [if_neg h1, if_pos hy]
      rw [hVx, hVy, abs_of_nonneg (by linarith)]; linarith
    have hsame_3 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |g y - g x| ≤ V y - V x := by
      intro x y hx hxy hy
      have hgy_le : g y ≤ g x := g_antitoneOn_0_1 ⟨hx, le_trans hxy hy⟩ ⟨le_trans hx hxy, hy⟩ hxy
      have hVx : V x = -g (-1) + (g 0 - g (-1)) + (g 0 - g x) := by
        dsimp [V]
        split_ifs with h1 h2 h3
        · linarith
        · have : x = 0 := le_antisymm h2 hx; subst this; ring
        · rfl
        · linarith
      have hVy : V y = -g (-1) + (g 0 - g (-1)) + (g 0 - g y) := by
        dsimp [V]
        rw [if_neg (by linarith : ¬ y ≤ -1)]
        by_cases h2 : y ≤ 0
        · rw [if_pos h2]; have : y = 0 := le_antisymm h2 (le_trans hx hxy); subst this; ring
        · rw [if_neg h2, if_pos hy]
      rw [hVx, hVy, abs_of_nonpos (by linarith)]; linarith
    have hsame_4 : ∀ x y : ℝ, 1 ≤ x → x ≤ y → |g y - g x| ≤ V y - V x := by
      intro x y hx hxy
      have hgx_le : g x ≤ g y := g_monotoneOn_1_inf hx (le_trans hx hxy) hxy
      have hVx : V x = -g (-1) + (g 0 - g (-1)) + (g 0 - g 1) + (g x - g 1) := by
        dsimp [V]
        split_ifs with h1 h2 h3
        · linarith
        · linarith
        · have : x = 1 := le_antisymm h3 hx; subst this; ring
        · rfl
      have hVy : V y = -g (-1) + (g 0 - g (-1)) + (g 0 - g 1) + (g y - g 1) := by
        dsimp [V]
        split_ifs with h1 h2 h3
        · linarith
        · linarith
        · have : y = 1 := le_antisymm h3 (le_trans hx hxy); subst this; ring
        · rfl
      rw [hVx, hVy, abs_of_nonneg (by linarith)]; linarith
    have hsplit : ∀ a b c : ℝ, |g b - g a| ≤ V b - V a → |g c - g b| ≤ V c - V b →
        |g c - g a| ≤ V c - V a := by
      intro a b c h1 h2
      calc |g c - g a| = |(g c - g b) + (g b - g a)| := by ring_nf
        _ ≤ |g c - g b| + |g b - g a| := abs_add_le _ _
        _ ≤ (V c - V b) + (V b - V a) := add_le_add h2 h1
        _ = V c - V a := by ring
    intro x y hxy
    have h234 : ∀ a b : ℝ, -1 ≤ a → a ≤ b → |g b - g a| ≤ V b - V a := by
      intro a b ha hab
      have h34 : ∀ c d : ℝ, 0 ≤ c → c ≤ d → |g d - g c| ≤ V d - V c := by
        intro c d hc hcd
        by_cases hd1 : d ≤ 1
        · exact hsame_3 c d hc hcd hd1
        · by_cases hc1 : c ≤ 1
          · exact hsplit c 1 d (hsame_3 c 1 hc hc1 le_rfl) (hsame_4 1 d le_rfl (by linarith))
          · exact hsame_4 c d (by linarith) hcd
      by_cases hb0 : b ≤ 0
      · exact hsame_2 a b ha hab hb0
      · by_cases ha0 : a ≤ 0
        · exact hsplit a 0 b (hsame_2 a 0 ha ha0 le_rfl) (h34 0 b le_rfl (by linarith))
        · exact h34 a b (by linarith) hab
    by_cases hy1 : y ≤ -1
    · exact hsame_1 x y hxy hy1
    · by_cases hx1 : x ≤ -1
      · exact hsplit x (-1) y (hsame_1 x (-1) hx1 le_rfl) (h234 (-1) y le_rfl (by linarith))
      · exact h234 x y (by linarith) hxy
  have hV_nonneg : ∀ x : ℝ, 0 ≤ V x := by
    intro x
    have hg_nonpos_tail : ∀ z : ℝ, 1 ≤ z → g z ≤ 0 := by
      intro z hz
      have h1 := g_monotoneOn_1_inf hz (show (1 : ℝ) ≤ max z 2 by linarith [le_max_right z 2]) (le_max_left z 2)
      have h2 : g (max z 2) = 0 := g_eq_zero_of_two_le (by
        rw [abs_of_nonneg (by linarith [le_max_right z 2])]; exact le_max_right z 2)
      linarith
    have hg1_neg : g 1 ≤ 0 := hg_nonpos_tail 1 le_rfl
    have hgx_ge_g1 : ∀ z ∈ Icc (0 : ℝ) 1, g 1 ≤ g z := fun z hz => g_antitoneOn_0_1 hz ⟨by norm_num, le_rfl⟩ hz.2
    have hgx_le_g0 : ∀ z ∈ Icc (0 : ℝ) 1, g z ≤ g 0 := fun z hz => g_antitoneOn_0_1 ⟨le_rfl, by norm_num⟩ hz hz.1
    have hg0_ge_g1 : g 1 ≤ g 0 := hgx_ge_g1 0 ⟨le_rfl, by norm_num⟩
    dsimp [V]
    split_ifs with h1 h2 h3
    · have := hg_nonpos_tail (-x) (by linarith)
      rw [g_even] at this; linarith
    · have := hgx_ge_g1 (-x) ⟨by linarith, by linarith⟩
      rw [g_even] at this; linarith [hg_neg1]
    · have := hgx_le_g0 x ⟨by linarith, h3⟩
      linarith [hg_neg1]
    · have := g_monotoneOn_1_inf (Set.mem_Ici.mpr le_rfl) (show x ∈ Ici 1 from le_of_not_ge h3) (le_of_not_ge h3)
      linarith [hg_neg1]
  have hV_le_4 : ∀ x : ℝ, V x ≤ 4 := by
    intro x
    have hval4 : -g (-1) + (g 0 - g (-1)) + (g 0 - g 1) + (0 - g 1) = 4 := by
      have hpi : π ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
      calc -g (-1) + (g 0 - g (-1)) + (g 0 - g 1) + (0 - g 1)
          = 2 * ((c0 - c1) * (π ^ 2 / 8)) := by rw [hg_neg1, g_zero, g_one]; ring
        _ = 2 * ((16 / π ^ 2) * (π ^ 2 / 8)) := by rw [c0_sub_c1]
        _ = 4 := by field_simp; ring
    have hg1_le : g 1 ≤ 0 := by
      rw [g_one]; nlinarith [c1_neg, sq_pos_of_pos Real.pi_pos]
    have hg0_ge_g1 : g 1 ≤ g 0 := g_antitoneOn_0_1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hV_mono : ∀ a b : ℝ, a ≤ b → V a ≤ V b := by
      intro a b hab
      have := hV_step a b hab
      linarith [abs_nonneg (g b - g a)]
    have hV2 : V (max x 2) = 4 := by
      set y := max x 2
      have hy2 : 2 ≤ y := le_max_right x 2
      have hy0 : g y = 0 := g_eq_zero_of_two_le (by rw [abs_of_nonneg (by linarith)]; exact hy2)
      have h1 : ¬ y ≤ -1 := by linarith
      have h2 : ¬ y ≤ 0 := by linarith
      have h3 : ¬ y ≤ 1 := by linarith
      simp only [V, if_neg h1, if_neg h2, if_neg h3, hy0]
      exact hval4
    exact le_trans (hV_mono x (max x 2) (le_max_left x 2)) (le_of_eq hV2)
  intro u hu n
  calc ∑ j ∈ Finset.range n, ‖(g (u (j + 1)) : ℂ) - (g (u j) : ℂ)‖
      = ∑ j ∈ Finset.range n, |g (u (j + 1)) - g (u j)| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.range n, (V (u (j + 1)) - V (u j)) := by
        apply Finset.sum_le_sum
        intro j _
        exact hV_step (u j) (u (j + 1)) (hu (Nat.le_succ j))
    _ = V (u n) - V (u 0) := Finset.sum_range_sub (fun j => V (u j)) n
    _ ≤ 4 := by linarith [hV_le_4 (u n), hV_nonneg (u 0)]

/-! ### Part 3: Regularity, positivity, lower bound, and integrability of `fExt` and `g` -/

private lemma f0_even (x : ℝ) : f0 (-x) = f0 x := by
  unfold f0
  simp [abs_neg, Real.cos_neg]

private lemma f0_nonneg (x : ℝ) : 0 ≤ f0 x := by
  unfold f0
  split_ifs <;> positivity

private lemma f0_zero : f0 0 = 1 := by
  unfold f0
  simp

private lemma fExt_even (x : ℝ) : fExt (-x) = fExt x := by
  unfold fExt
  rw [f0_even]
  have : 2 * π * -x = -(2 * π * x) := by ring
  rw [this, Real.cos_neg]

lemma fExt_zero : fExt 0 = 1 := by
  unfold fExt
  rw [f0_zero]
  simp [c0_add_c1]

private lemma c0_add_c1_cos_pos (x : ℝ) : 0 < c0 + c1 * Real.cos (2 * π * x) := by
  have h1 : Real.cos (2 * π * x) ≤ 1 := Real.cos_le_one _
  have h2 : c1 * 1 ≤ c1 * Real.cos (2 * π * x) := mul_le_mul_of_nonpos_left h1 (le_of_lt c1_neg)
  linarith [c0_add_c1]

private lemma fExt_nonneg (x : ℝ) : 0 ≤ fExt x :=
  mul_nonneg (f0_nonneg x) (le_of_lt (c0_add_c1_cos_pos x))

private lemma f0_continuousAt_half : ContinuousAt f0 (1 / 2) := by
  have hsin : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [slope, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
  have hlin : Tendsto (fun x : ℝ => π * (1 / 2 - x)) (𝓝[≠] (1 / 2)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ => π * (1 / 2 - x)) := by fun_prop
      simpa using hcont.tendsto (1 / 2) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : 1 / 2 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      exact mul_ne_zero Real.pi_ne_zero hne
  have h1 : Tendsto (fun x : ℝ => Real.sin (π * (1 / 2 - x)) / (π * (1 / 2 - x)))
      (𝓝[≠] (1 / 2)) (𝓝 1) := hsin.comp hlin
  have h2 : Tendsto (fun x : ℝ => π / (2 * (1 + 2 * x))) (𝓝[≠] (1 / 2)) (𝓝 (π / 4)) := by
    have hcont : ContinuousAt (fun x : ℝ => π / (2 * (1 + 2 * x))) (1 / 2) := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    have hval : π / (2 * (1 + 2 * (1 / 2 : ℝ))) = π / 4 := by ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ => (Real.sin (π * (1 / 2 - x)) / (π * (1 / 2 - x)) *
      (π / (2 * (1 + 2 * x)))) ^ 2) (𝓝[≠] (1 / 2)) (𝓝 ((1 * (π / 4)) ^ 2)) :=
    (h1.mul h2).pow 2
  have hval : (1 * (π / 4)) ^ 2 = f0 (1 / 2) := by
    unfold f0
    have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [if_pos this]; ring
  rw [hval] at hprod
  rw [continuousAt_iff_punctured_nhds]
  refine hprod.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)),
    self_mem_nhdsWithin] with x hx hxne
  have hxpos : 0 < x := hx.1
  have habs : |x| ≠ 1 / 2 := by rw [abs_of_pos hxpos]; exact hxne
  unfold f0
  rw [if_neg habs]
  congr 1
  have hcos : Real.cos (π * x) = Real.sin (π * (1 / 2 - x)) := by
    rw [show π * (1 / 2 - x) = π / 2 - π * x by ring, Real.sin_pi_div_two_sub]
  rw [hcos]
  have h1 : 1 / 2 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxne)
  have h2 : 1 + 2 * x ≠ 0 := by linarith
  have h3 : 1 - 4 * x ^ 2 = 2 * (1 / 2 - x) * (1 + 2 * x) := by ring
  rw [h3]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma f0_continuous : Continuous f0 := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : |x| = 1 / 2
  · rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    · exact f0_continuousAt_half
    · have heq : f0 = fun y => f0 (-y) := funext (fun y => (f0_even y).symm)
      rw [heq]
      exact (f0_continuousAt_half.comp_of_eq continuous_neg.continuousAt (by ring))
  · have hopen : IsOpen {y : ℝ | |y| ≠ 1 / 2} :=
      isOpen_ne_fun continuous_abs continuous_const
    have hmem : {y : ℝ | |y| ≠ 1 / 2} ∈ 𝓝 x := hopen.mem_nhds hx
    have hcont : ContinuousAt (fun y : ℝ => (Real.cos (π * y) / (1 - 4 * y ^ 2)) ^ 2) x := by
      have hden : 1 - 4 * x ^ 2 ≠ 0 := by
        intro h0
        have : x ^ 2 = (1 / 2) ^ 2 := by linarith
        have : |x| = 1 / 2 := by
          have hsq : |x| ^ 2 = (1 / 2) ^ 2 := by rw [sq_abs]; exact this
          nlinarith [abs_nonneg x]
        exact hx this
      have hnum : ContinuousAt (fun y : ℝ => Real.cos (π * y)) x := by fun_prop
      have hdenC : ContinuousAt (fun y : ℝ => 1 - 4 * y ^ 2) x := by fun_prop
      exact (hnum.div hdenC hden).pow 2
    refine hcont.congr ?_
    filter_upwards [hmem] with y hy
    unfold f0
    rw [if_neg hy]

lemma fExt_continuous : Continuous fExt :=
  f0_continuous.mul (by fun_prop)

private lemma middle_poly_sq_ge_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ (1 - (26 / 100 : ℝ) * u + (π / 4 - 74 / 100) * u ^ 2) ^ 2 *
      (1 + (16 / π ^ 2 - 1) * u) := by
  set b := π / 4 - 74 / 100
  set A := 16 / π ^ 2 - 1
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_pos : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi2_lo : (9.8690 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hA_lo : (0.6211 : ℝ) < A := by
    dsimp [A]
    have : (1.6211 : ℝ) * π ^ 2 < 16 := by nlinarith
    have := (lt_div_iff₀ hpi2_pos).mpr this
    linarith
  have hA_hi : A < (0.6213 : ℝ) := by
    dsimp [A]
    have : 16 < (1.6213 : ℝ) * π ^ 2 := by nlinarith
    have := (div_lt_iff₀ hpi2_pos).mpr this
    linarith
  have hb_lo : (0.0453 : ℝ) < b := by dsimp [b]; linarith
  have hb_hi : b < (0.0455 : ℝ) := by dsimp [b]; linarith
  have h1A : (1 - 26 / 100 + b) ^ 2 * (1 + A) = 1 := by
    have : 1 - (26 / 100 : ℝ) + b = π / 4 := by dsimp [b]; ring
    rw [this]
    have : 1 + A = 16 / π ^ 2 := by dsimp [A]; ring
    rw [this]
    field_simp
    ring
  set d1 := A - 52 / 100
  set d2 := (676 / 10000 + 2 * b) - (52 / 100) * A
  set d3 := -(52 / 100) * b + (676 / 10000 + 2 * b) * A
  set d4 := b ^ 2 - (52 / 100) * b * A
  set d5 := b ^ 2 * A
  have hsum : d1 + d2 + d3 + d4 + d5 = 0 := by
    have hexp : (1 - (26 / 100 : ℝ) + b) ^ 2 * (1 + A) - 1 = d1 + d2 + d3 + d4 + d5 := by
      dsimp [d1, d2, d3, d4, d5]; ring
    linarith [h1A]
  have hfac : (1 - (26 / 100 : ℝ) * u + b * u ^ 2) ^ 2 * (1 + A * u) - 1 =
      u * (1 - u) * (d1 + (d1 + d2) * u + (d1 + d2 + d3) * u ^ 2 + (-d5) * u ^ 3) := by
    have hpoly : (1 - (26 / 100 : ℝ) * u + b * u ^ 2) ^ 2 * (1 + A * u) - 1 =
        d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 := by
      dsimp [d1, d2, d3, d4, d5]; ring
    rw [hpoly]
    have hd4 : d4 = -(d1 + d2 + d3 + d5) := by linarith
    rw [hd4]
    ring
  have hq0 : (0.100 : ℝ) ≤ d1 := by dsimp [d1]; linarith [hA_lo]
  have hq1 : (-0.065 : ℝ) ≤ d1 + d2 := by dsimp [d1, d2]; linarith [hA_lo, hA_hi, hb_lo]
  have hq2 : (0.010 : ℝ) ≤ d1 + d2 + d3 := by
    dsimp [d1, d2, d3]
    have hba : (0.0453 : ℝ) * 0.6211 ≤ b * A := by nlinarith only [hb_lo, hA_lo]
    have hba2 : b * A ≤ 0.0455 * 0.6213 := by nlinarith only [hb_hi, hA_hi, hb_lo, hA_lo]
    linarith [hA_lo, hA_hi, hb_lo, hb_hi, hba, hba2]
  have hq3 : (-0.002 : ℝ) ≤ -d5 := by
    dsimp [d5]
    have hb2 : b ^ 2 ≤ 0.0455 ^ 2 := by nlinarith only [hb_lo, hb_hi]
    have hprod : b ^ 2 * A ≤ 0.0455 ^ 2 * 0.6213 := by nlinarith only [hb2, hA_lo, hA_hi, sq_nonneg b]
    linarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3_le : u ^ 3 ≤ 1 := by nlinarith only [hu0, hu1, hu2]
  have hu3_nonneg : 0 ≤ u ^ 3 := by positivity
  have ht1 : (-0.065 : ℝ) ≤ (d1 + d2) * u := by
    have : (-0.065 : ℝ) * u ≤ (d1 + d2) * u := mul_le_mul_of_nonneg_right hq1 hu0
    linarith
  have ht2 : (0 : ℝ) ≤ (d1 + d2 + d3) * u ^ 2 := mul_nonneg (by linarith [hq2]) hu2
  have ht3 : (-0.002 : ℝ) ≤ (-d5) * u ^ 3 := by
    have : (-0.002 : ℝ) * u ^ 3 ≤ (-d5) * u ^ 3 := mul_le_mul_of_nonneg_right hq3 hu3_nonneg
    linarith
  have hQ : 0 ≤ d1 + (d1 + d2) * u + (d1 + d2 + d3) * u ^ 2 + (-d5) * u ^ 3 := by
    linarith [hq0, ht1, ht2, ht3]
  have hu1_nonneg : 0 ≤ 1 - u := by linarith
  have hnonneg : 0 ≤ u * (1 - u) *
      (d1 + (d1 + d2) * u + (d1 + d2 + d3) * u ^ 2 + (-d5) * u ^ 3) := by
    exact mul_nonneg (mul_nonneg hu0 hu1_nonneg) hQ
  linarith

private lemma fExt_ge_one_on_Icc : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 1 ≤ fExt x := by
  intro x hx
  have habs_le : |x| ≤ 1 / 2 := abs_le.mpr hx
  by_cases habs_eq : |x| = 1 / 2
  · unfold fExt f0
    rw [if_pos habs_eq]
    have hcos : Real.cos (2 * π * x) = -1 := by
      rcases eq_or_eq_neg_of_abs_eq habs_eq with rfl | rfl
      · rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]
      · rw [show 2 * π * (-(1 / 2 : ℝ)) = -π by ring, Real.cos_neg, Real.cos_pi]
    rw [hcos]
    have hsub : c0 + c1 * -1 = 16 / π ^ 2 := by linarith [c0_sub_c1]
    rw [hsub]
    have hpi2 : π ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
    field_simp; linarith
  · have habs_lt : |x| < 1 / 2 := lt_of_le_of_ne habs_le habs_eq
    set t := 2 * |x|
    have ht0 : 0 ≤ t := by positivity
    have ht_lt : t < 1 := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := le_of_lt ht_lt
    have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hcos_eq : Real.cos (π * x) = Real.cos (π / 2 * t) := by
      dsimp [t]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]; ring_nf
      · rw [abs_of_neg hx0]
        rw [show π / 2 * (2 * -x) = -(π * x) by ring, Real.cos_neg]
    have hden_eq : 1 - 4 * x ^ 2 = 1 - t ^ 2 := by
      dsimp [t]; rw [mul_pow, sq_abs]; ring
    have hM_pos : 0 ≤ 1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4 := by
      have hpi : (3.14 : ℝ) < π := by linarith [Real.pi_gt_d4]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      have h4 : 0 ≤ (π / 4 - 74 / 100) * t ^ 4 := mul_nonneg (by linarith) (by positivity)
      linarith
    have hcos_lb : 1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4 ≤
        Real.cos (π * x) / (1 - 4 * x ^ 2) := by
      rw [hcos_eq, hden_eq, le_div_iff₀ h1mt2_pos, mul_comm]
      exact cos_half_pi_ge_middle ht0 ht1
    have hf0_lb : (1 - (26 / 100 : ℝ) * t ^ 2 + (π / 4 - 74 / 100) * t ^ 4) ^ 2 ≤ f0 x := by
      unfold f0
      rw [if_neg habs_eq]
      exact pow_le_pow_left₀ hM_pos hcos_lb 2
    have hsin_eq : c0 + c1 * Real.cos (2 * π * x) =
        1 + (16 / π ^ 2 - 1) * Real.sin (π / 2 * t) ^ 2 := by
      have hcos2 : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π / 2 * t) ^ 2 := by
        have h1 : Real.cos (2 * π * x) = Real.cos (2 * (π / 2 * t)) := by
          dsimp [t]
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; ring_nf
          · rw [abs_of_neg hx0]
            rw [show 2 * (π / 2 * (2 * -x)) = -(2 * π * x) by ring, Real.cos_neg]
        rw [h1, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (π / 2 * t)]
      rw [hcos2]
      have hadd := c0_add_c1
      have hc1 : -2 * c1 = 16 / π ^ 2 - 1 := by unfold c1; ring
      calc c0 + c1 * (1 - 2 * Real.sin (π / 2 * t) ^ 2)
          = (c0 + c1) + (-2 * c1) * Real.sin (π / 2 * t) ^ 2 := by ring
        _ = 1 + (16 / π ^ 2 - 1) * Real.sin (π / 2 * t) ^ 2 := by rw [hadd, hc1]
    have hsin_lb : t ^ 2 ≤ Real.sin (π / 2 * t) ^ 2 :=
      pow_le_pow_left₀ ht0 (sin_ge_id_div_half_pi ht0 ht1) 2
    have hA_pos : 0 ≤ 16 / π ^ 2 - 1 := by
      have : -2 * c1 = 16 / π ^ 2 - 1 := by unfold c1; ring
      linarith [c1_neg]
    have htrig_lb : 1 + (16 / π ^ 2 - 1) * t ^ 2 ≤ c0 + c1 * Real.cos (2 * π * x) := by
      rw [hsin_eq]; nlinarith
    have htrig_pos : 0 ≤ 1 + (16 / π ^ 2 - 1) * t ^ 2 := by positivity
    have hprod := mul_le_mul hf0_lb htrig_lb htrig_pos (f0_nonneg x)
    have hpoly := middle_poly_sq_ge_one (sq_nonneg t) (by nlinarith : t ^ 2 ≤ 1)
    have hpow4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
    rw [hpow4] at hpoly
    unfold fExt
    linarith

private lemma g_hasCompactSupport : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  by_contra hnot
  apply hξ
  apply g_eq_zero_of_two_le
  by_contra hlt
  push Not at hlt
  exact hnot (abs_le.mp (le_of_lt hlt))

private lemma g_integrable : Integrable g :=
  g_continuous.integrable_of_hasCompactSupport g_hasCompactSupport

private lemma g_complex_integrable : Integrable (fun ξ : ℝ => (g ξ : ℂ)) :=
  g_integrable.ofReal

private lemma g_complex_memLp2 : MemLp (fun ξ : ℝ => (g ξ : ℂ)) 2 :=
  (Complex.continuous_ofReal.comp g_continuous).memLp_of_hasCompactSupport
    (g_hasCompactSupport.comp_left Complex.ofReal_zero)

private lemma fExt_integrable_and_bdd :
    Integrable fExt ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |fExt x| ≤ C := by
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn fExt_continuous.continuousOn
  set M := max M1 (16 / π ^ 2)
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  have hbd_tail : ∀ x : ℝ, 1 ≤ |x| → |fExt x| ≤ (16 / π ^ 2) / (1 + x ^ 2) := by
    intro x hx
    have habs_ne : |x| ≠ 1 / 2 := by linarith
    have hx2 : 1 ≤ x ^ 2 := by
      have : 1 ≤ |x| ^ 2 := by nlinarith only [hx]
      rwa [sq_abs] at this
    have hden : 1 + x ^ 2 ≤ 4 * x ^ 2 - 1 := by linarith
    have hden_pos : 0 < 4 * x ^ 2 - 1 := by linarith
    have hf0_le : f0 x ≤ 1 / (1 + x ^ 2) := by
      unfold f0
      rw [if_neg habs_ne]
      have hcos : |Real.cos (π * x)| ≤ 1 := Real.abs_cos_le_one _
      have hsq : Real.cos (π * x) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have h1 : (Real.cos (π * x) / (1 - 4 * x ^ 2)) ^ 2 =
          Real.cos (π * x) ^ 2 / (4 * x ^ 2 - 1) ^ 2 := by rw [div_pow]; congr 1; ring
      rw [h1]
      have hpos1 : 0 < 1 + x ^ 2 := by positivity
      have hsq_den : 1 + x ^ 2 ≤ (4 * x ^ 2 - 1) ^ 2 := by nlinarith
      calc Real.cos (π * x) ^ 2 / (4 * x ^ 2 - 1) ^ 2
          ≤ 1 / (4 * x ^ 2 - 1) ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ 1 / (1 + x ^ 2) := one_div_le_one_div_of_le hpos1 hsq_den
    have htrig_le : c0 + c1 * Real.cos (2 * π * x) ≤ 16 / π ^ 2 := by
      have h1 : -1 ≤ Real.cos (2 * π * x) := Real.neg_one_le_cos _
      have h2 : c1 * Real.cos (2 * π * x) ≤ c1 * (-1) :=
        mul_le_mul_of_nonpos_left h1 (le_of_lt c1_neg)
      linarith [c0_sub_c1]
    rw [abs_of_nonneg (fExt_nonneg x)]
    unfold fExt
    calc f0 x * (c0 + c1 * Real.cos (2 * π * x))
        ≤ (1 / (1 + x ^ 2)) * (16 / π ^ 2) :=
          mul_le_mul hf0_le htrig_le (le_of_lt (c0_add_c1_cos_pos x)) (by positivity)
      _ = (16 / π ^ 2) / (1 + x ^ 2) := by ring
  have hdom : ∀ x : ℝ, ‖fExt x‖ ≤ (2 * M) * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : |x| ≤ 1
    · have h1 : |fExt x| ≤ M1 := by
        simpa [Real.norm_eq_abs] using hM1 x (abs_le.mp hx)
      have h2 : 1 + x ^ 2 ≤ 2 := by
        have : |x| ^ 2 ≤ 1 := by nlinarith only [hx, abs_nonneg x]
        rw [sq_abs] at this; linarith
      have h3 : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) h2
      have hM1_le : M1 ≤ M := le_max_left _ _
      calc |fExt x| ≤ M := le_trans h1 hM1_le
        _ = (2 * M) * (1 / 2) := by ring
        _ ≤ (2 * M) * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
    · push Not at hx
      have h1 := hbd_tail x (le_of_lt hx)
      have h2 : 16 / π ^ 2 ≤ 2 * M := by linarith [le_max_right M1 (16 / π ^ 2), hM_nonneg]
      rw [div_eq_mul_inv] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  refine ⟨?_, 2 * M, by positivity, ?_⟩
  · exact (integrable_inv_one_add_sq.const_mul (2 * M)).mono'
      fExt_continuous.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  · intro x
    have h1 := hdom x
    rw [Real.norm_eq_abs] at h1
    have h2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    calc |fExt x| ≤ (2 * M) * (1 + x ^ 2)⁻¹ := h1
      _ ≤ (2 * M) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * M := mul_one _

private lemma fExt_integrable : Integrable fExt := fExt_integrable_and_bdd.1

private lemma fExt_memLp2 : MemLp fExt 2 := by
  obtain ⟨hint, C, hC, hbd⟩ := fExt_integrable_and_bdd
  rw [memLp_two_iff_integrable_sq fExt_continuous.aestronglyMeasurable]
  refine (hint.const_mul C).mono' (fExt_continuous.pow 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  have h1 := hbd x
  rw [abs_of_nonneg (fExt_nonneg x)] at h1
  exact mul_le_mul_of_nonneg_right h1 (fExt_nonneg x)

/-! ### Part 4: Exact Fourier transform `spectrum fExt = g` -/

private lemma integral_one_sub_mul_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ ξ in (0 : ℝ)..1, (1 - ξ) * Real.cos (a * ξ) = (1 - Real.cos a) / a ^ 2 := by
  let F : ℝ → ℝ := fun ξ => (1 - ξ) * Real.sin (a * ξ) / a - Real.cos (a * ξ) / a ^ 2
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - ξ) * Real.cos (a * ξ)) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (a * t)) (Real.cos (a * ξ) * a) ξ := by
      have hlin : HasDerivAt (fun t : ℝ => a * t) a ξ := by
        simpa using (hasDerivAt_id ξ).const_mul a
      exact hlin.sin
    have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.sin (a * t) / a)
        (((-1) * Real.sin (a * ξ) + (1 - ξ) * (Real.cos (a * ξ) * a)) / a) ξ :=
      (h1.mul h2).div_const a
    have hlin : HasDerivAt (fun t : ℝ => a * t) a ξ := by
      simpa using (hasDerivAt_id ξ).const_mul a
    have h4 : HasDerivAt (fun t : ℝ => Real.cos (a * t) / a ^ 2)
        ((-Real.sin (a * ξ) * a) / a ^ 2) ξ :=
      hlin.cos.div_const (a ^ 2)
    exact (h3.sub h4).congr_deriv (by field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ξ => (1 - ξ) * Real.cos (a * ξ)).intervalIntegrable _ _)]
  dsimp [F]
  simp only [sub_self, zero_mul, zero_div, zero_sub, sub_zero, mul_one, mul_zero,
    Real.sin_zero, Real.cos_zero]
  ring

private lemma integral_g0_cos_eq_f0 {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1 / 2) (hx2 : x ≠ -(1 / 2)) :
    2 * ∫ ξ in (0 : ℝ)..1, g0 ξ * Real.cos (2 * π * x * ξ) =
      (Real.cos (π * x) / (1 - 4 * x ^ 2)) ^ 2 := by
  let u : ℝ → ℝ := fun ξ => (π ^ 2 / 8) * ((1 - ξ) * Real.cos (π * ξ) + Real.sin (π * ξ) / π)
  let u' : ℝ → ℝ := fun ξ => -(π ^ 3 / 8) * (1 - ξ) * Real.sin (π * ξ)
  let v : ℝ → ℝ := fun ξ => Real.sin (2 * π * x * ξ) / (2 * π * x)
  let v' : ℝ → ℝ := fun ξ => Real.cos (2 * π * x * ξ)
  have heq : ∫ ξ in (0 : ℝ)..1, g0 ξ * Real.cos (2 * π * x * ξ) =
      ∫ ξ in (0 : ℝ)..1, u ξ * v' ξ := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    dsimp only [u, v', g0]
    rw [abs_of_nonneg hξ.1, if_pos hξ.2]
  rw [heq]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h2pix : 2 * π * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hx0
  have hu : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' ξ) ξ := by
    intro ξ _
    have d1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub 1
    have hlinπ : HasDerivAt (fun t : ℝ => π * t) π ξ := by
      simpa using (hasDerivAt_id ξ).const_mul π
    have d2 : HasDerivAt (fun t : ℝ => Real.cos (π * t)) (-Real.sin (π * ξ) * π) ξ := hlinπ.cos
    have d3 : HasDerivAt (fun t : ℝ => Real.sin (π * t) / π) (Real.cos (π * ξ) * π / π) ξ :=
      hlinπ.sin.div_const π
    have d4 := ((d1.mul d2).add d3).const_mul (π ^ 2 / 8)
    exact d4.congr_deriv (by dsimp [u']; field_simp; ring)
  have hv : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' ξ) ξ := by
    intro ξ _
    have hlinv : HasDerivAt (fun t : ℝ => 2 * π * x * t) (2 * π * x) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 * π * x)
    have d1 : HasDerivAt (fun t : ℝ => Real.sin (2 * π * x * t))
        (Real.cos (2 * π * x * ξ) * (2 * π * x)) ξ := hlinv.sin
    exact (d1.div_const (2 * π * x)).congr_deriv (by dsimp [v']; field_simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 1)
    ((by fun_prop : Continuous v').intervalIntegrable 0 1)
  rw [hibp]
  have hu1 : u 1 = 0 := by dsimp [u]; simp [Real.sin_pi]
  have hv0 : v 0 = 0 := by dsimp [v]; simp
  rw [hu1, hv0, zero_mul, mul_zero, sub_zero, zero_sub]
  have ha1 : π * (2 * x - 1) ≠ 0 := mul_ne_zero hpi (by intro h; apply hx1; linarith)
  have ha2 : π * (2 * x + 1) ≠ 0 := mul_ne_zero hpi (by intro h; apply hx2; linarith)
  have htrig : ∀ ξ : ℝ, u' ξ * v ξ =
      -(π ^ 2 / (32 * x)) * ((1 - ξ) * Real.cos (π * (2 * x - 1) * ξ) -
        (1 - ξ) * Real.cos (π * (2 * x + 1) * ξ)) := by
    intro ξ
    dsimp [u', v]
    have hprod : 2 * Real.sin (π * ξ) * Real.sin (2 * π * x * ξ) =
        Real.cos (π * (2 * x - 1) * ξ) - Real.cos (π * (2 * x + 1) * ξ) := by
      have hsub := Real.cos_sub (2 * π * x * ξ) (π * ξ)
      have hadd := Real.cos_add (2 * π * x * ξ) (π * ξ)
      have e1 : 2 * π * x * ξ - π * ξ = π * (2 * x - 1) * ξ := by ring
      have e2 : 2 * π * x * ξ + π * ξ = π * (2 * x + 1) * ξ := by ring
      rw [e1] at hsub; rw [e2] at hadd
      linarith
    have : -(π ^ 3 / 8) * (1 - ξ) * Real.sin (π * ξ) * (Real.sin (2 * π * x * ξ) / (2 * π * x)) =
        -(π ^ 2 / (32 * x)) * ((1 - ξ) * (2 * Real.sin (π * ξ) * Real.sin (2 * π * x * ξ))) := by
      field_simp; ring
    rw [this, hprod]
    ring
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun ξ => (1 - ξ) * Real.cos (π * (2 * x - 1) * ξ)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun ξ => (1 - ξ) * Real.cos (π * (2 * x + 1) * ξ)).intervalIntegrable 0 1),
    integral_one_sub_mul_cos ha1, integral_one_sub_mul_cos ha2]
  have hcos1 : Real.cos (π * (2 * x - 1)) = -Real.cos (2 * π * x) := by
    rw [show π * (2 * x - 1) = 2 * π * x - π by ring, Real.cos_sub_pi]
  have hcos2 : Real.cos (π * (2 * x + 1)) = -Real.cos (2 * π * x) := by
    rw [show π * (2 * x + 1) = 2 * π * x + π by ring, Real.cos_add_pi]
  rw [hcos1, hcos2]
  have hdouble : 1 - -Real.cos (2 * π * x) = 2 * Real.cos (π * x) ^ 2 := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul]
    ring
  rw [hdouble]
  have h2x1 : 2 * x - 1 ≠ 0 := by intro h; apply hx1; linarith
  have h2x2 : 2 * x + 1 ≠ 0 := by intro h; apply hx2; linarith
  have h1m4 : 1 - 4 * x ^ 2 ≠ 0 := by
    have : 1 - 4 * x ^ 2 = -(2 * x - 1) * (2 * x + 1) := by ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr h2x1) h2x2
  have hden : (1 - 4 * x ^ 2) ^ 2 = (2 * x - 1) ^ 2 * (2 * x + 1) ^ 2 := by ring
  rw [div_pow, hden]
  field_simp
  ring

private lemma fourierInv_g0_eq_f0 (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ => (g0 ξ : ℂ)) x = (f0 x : ℂ) := by
  have hg0_cont : Continuous (fun ξ : ℝ => (g0 ξ : ℂ)) := Complex.continuous_ofReal.comp g0_continuous
  have hg0_supp : HasCompactSupport (fun ξ : ℝ => (g0 ξ : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    apply hξ
    rw [Complex.ofReal_eq_zero]
    apply g0_of_ge_one
    by_contra hlt
    push Not at hlt
    exact hnot (abs_le.mp (le_of_lt hlt))
  have hg0_int : Integrable (fun ξ : ℝ => (g0 ξ : ℂ)) :=
    hg0_cont.integrable_of_hasCompactSupport hg0_supp
  have hcont_lhs : Continuous (𝓕⁻ (fun ξ : ℝ => (g0 ξ : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hg0_int
  have hcont_rhs : Continuous (fun y : ℝ => (f0 y : ℂ)) :=
    Complex.continuous_ofReal.comp f0_continuous
  have hEqOn : ∀ y : ℝ, y ≠ 0 → y ≠ 1 / 2 → y ≠ -(1 / 2) →
      𝓕⁻ (fun ξ : ℝ => (g0 ξ : ℂ)) y = (f0 y : ℂ) := by
    intro y hy0 hy1 hy2
    rw [Real.fourierInv_eq']
    have hinner : ∀ ξ : ℝ, Complex.exp (↑(2 * π * inner ℝ ξ y) * Complex.I) • (g0 ξ : ℂ) =
        Complex.exp (2 * π * Complex.I * (ξ * y)) • (g0 ξ : ℂ) := by
      intro ξ; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
    simp_rw [hinner]
    have hset : ∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * (ξ * y)) • (g0 ξ : ℂ) =
        ∫ ξ in Ioc (-1 : ℝ) 1, Complex.exp (2 * π * Complex.I * (ξ * y)) • (g0 ξ : ℂ) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro ξ hξ
      have hge : 1 ≤ |ξ| := by
        by_contra hlt
        push Not at hlt
        rcases abs_lt.mp hlt with ⟨h1, h2⟩
        exact hξ ⟨h1, le_of_lt h2⟩
      simp [g0_of_ge_one hge]
    rw [hset, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hexp : ∀ ξ : ℝ, Complex.exp (2 * π * Complex.I * (ξ * y)) • (g0 ξ : ℂ) =
        ((g0 ξ * Real.cos (2 * π * y * ξ) : ℝ) : ℂ) +
        ((g0 ξ * Real.sin (2 * π * y * ξ) : ℝ) : ℂ) * Complex.I := by
      intro ξ
      rw [smul_eq_mul, show (2 : ℂ) * π * Complex.I * (ξ * y) = ((2 * π * y * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    simp_rw [hexp]
    have hcont_c : Continuous (fun ξ : ℝ => ((g0 ξ * Real.cos (2 * π * y * ξ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (g0_continuous.mul (by fun_prop))
    have hcont_s : Continuous (fun ξ : ℝ => ((g0 ξ * Real.sin (2 * π * y * ξ) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (g0_continuous.mul (by fun_prop))).mul continuous_const
    rw [intervalIntegral.integral_add (hcont_c.intervalIntegrable (-1) 1) (hcont_s.intervalIntegrable (-1) 1),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hodd : ∫ ξ in (-1 : ℝ)..1, g0 ξ * Real.sin (2 * π * y * ξ) = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun ξ => g0 ξ * Real.sin (2 * π * y * ξ)) (a := -1) (b := 1)
      have hsimp : ∀ ξ : ℝ, g0 (-ξ) * Real.sin (2 * π * y * (-ξ)) =
          -(g0 ξ * Real.sin (2 * π * y * ξ)) := by
        intro ξ
        rw [g0_even, show 2 * π * y * -ξ = -(2 * π * y * ξ) by ring, Real.sin_neg]
        ring
      simp_rw [hsimp] at hcomp
      rw [intervalIntegral.integral_neg, neg_neg] at hcomp
      -- hcomp : -(∫ ξ in -1..1, ...) = ∫ ξ in 1..-1, ...? Wait:
      -- intervalIntegral.integral_comp_neg : ∫ x in a..b, f (-x) = ∫ x in -b..-a, f x
      -- With a = -1, b = 1: -b = -1, -a = 1, so -(∫ -1..1) = ∫ -1..1!
      linarith
    have heven : ∫ ξ in (-1 : ℝ)..1, g0 ξ * Real.cos (2 * π * y * ξ) =
        2 * ∫ ξ in (0 : ℝ)..1, g0 ξ * Real.cos (2 * π * y * ξ) := by
      have hcont_r : Continuous (fun ξ : ℝ => g0 ξ * Real.cos (2 * π * y * ξ)) :=
        g0_continuous.mul (by fun_prop)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 0) (hcont_r.intervalIntegrable (-1) 0) (hcont_r.intervalIntegrable 0 1)]
      have hleft : ∫ ξ in (-1 : ℝ)..0, g0 ξ * Real.cos (2 * π * y * ξ) =
          ∫ ξ in (0 : ℝ)..1, g0 ξ * Real.cos (2 * π * y * ξ) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun ξ => g0 ξ * Real.cos (2 * π * y * ξ)) (a := -1) (b := 0)
        have hsimp : ∀ ξ : ℝ, g0 (-ξ) * Real.cos (2 * π * y * (-ξ)) =
            g0 ξ * Real.cos (2 * π * y * ξ) := by
          intro ξ
          rw [g0_even, show 2 * π * y * -ξ = -(2 * π * y * ξ) by ring, Real.cos_neg]
        simp_rw [hsimp] at hcomp
        simpa using hcomp
      rw [hleft]; ring
    rw [hodd, heven, integral_g0_cos_eq_f0 hy0 hy1 hy2]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    unfold f0
    have habs : |y| ≠ 1 / 2 := by
      intro h; rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact hy1 rfl
      · exact hy2 rfl
    rw [if_neg habs]
  -- Extend from {0, 1/2, -1/2}ᶜ to all of ℝ by continuity
  have hdense : Dense ({0, (1 / 2 : ℝ), -(1 / 2)}ᶜ : Set ℝ) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨z, hz⟩ := hne
    rw [Metric.isOpen_iff] at hU
    obtain ⟨r, hr, hball⟩ := hU z hz
    -- Pick a point in ball z r not in the 3-element set
    have hinf : (Metric.ball z r).Infinite := by
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    have hfin : ({0, (1 / 2 : ℝ), -(1 / 2)} : Set ℝ).Finite := by simp
    obtain ⟨w, hw_ball, hw_not⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨w, hball hw_ball, hw_not⟩
  have hfun := hcont_lhs.ext_on hdense hcont_rhs (by
    intro y hy
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    exact hEqOn y hy.1 hy.2.1 hy.2.2)
  exact congrFun hfun x

private lemma fourierInv_g_eq_fExt (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ => (g ξ : ℂ)) x = (fExt x : ℂ) := by
  have hg0_cont : Continuous (fun ξ : ℝ => (g0 ξ : ℂ)) := Complex.continuous_ofReal.comp g0_continuous
  have hg0_supp : HasCompactSupport (fun ξ : ℝ => (g0 ξ : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    apply hξ
    rw [Complex.ofReal_eq_zero]
    apply g0_of_ge_one
    by_contra hlt; push Not at hlt
    exact hnot (abs_le.mp (le_of_lt hlt))
  have hg0_int : Integrable (fun ξ : ℝ => (g0 ξ : ℂ)) :=
    hg0_cont.integrable_of_hasCompactSupport hg0_supp
  have hfi_rw : ∀ h : ℝ → ℂ, 𝓕⁻ h x =
      ∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * (ξ * x)) * h ξ := by
    intro h
    rw [Real.fourierInv_eq']
    congr 1; ext ξ
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  have hshift : ∀ a : ℝ, 𝓕⁻ (fun ξ : ℝ => (g0 (ξ - a) : ℂ)) x =
      Complex.exp (2 * π * Complex.I * (a * x)) * 𝓕⁻ (fun ξ : ℝ => (g0 ξ : ℂ)) x := by
    intro a
    rw [hfi_rw, hfi_rw]
    have h1 : (∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ - a) : ℂ)) =
        ∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * ((ξ + a) * x)) * (g0 ξ : ℂ) := by
      have := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun ξ : ℝ => Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ - a) : ℂ)) a
      simpa [add_sub_cancel_right] using this.symm
    rw [h1, ← integral_const_mul]
    congr 1; ext ξ
    symm
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hshift_sub : 𝓕⁻ (fun ξ : ℝ => (g0 (ξ - 1) : ℂ)) x =
      Complex.exp (2 * π * Complex.I * x) * (f0 x : ℂ) := by
    simpa [fourierInv_g0_eq_f0] using hshift 1
  have hshift_add : 𝓕⁻ (fun ξ : ℝ => (g0 (ξ + 1) : ℂ)) x =
      Complex.exp (-(2 * π * Complex.I * x)) * (f0 x : ℂ) := by
    have h := hshift (-1)
    simp only [sub_neg_eq_add] at h
    rw [h, fourierInv_g0_eq_f0]
    congr 2; push_cast; ring
  have hdecomp : (fun ξ : ℝ => (g ξ : ℂ)) =
      fun ξ => (c0 : ℂ) * (g0 ξ : ℂ) +
        ((c1 / 2 : ℝ) : ℂ) * ((g0 (ξ - 1) : ℂ) + (g0 (ξ + 1) : ℂ)) := by
    ext ξ; unfold g; push_cast; ring
  rw [hdecomp]
  have hint_sub : Integrable (fun ξ : ℝ => (g0 (ξ - 1) : ℂ)) := hg0_int.comp_sub_right 1
  have hint_add : Integrable (fun ξ : ℝ => (g0 (ξ + 1) : ℂ)) := hg0_int.comp_add_right 1
  have hchar : ∀ h : ℝ → ℂ, Integrable h →
      Integrable (fun ξ : ℝ => Complex.exp (2 * π * Complex.I * (ξ * x)) * h ξ) := by
    intro h hh
    refine hh.norm.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun ξ : ℝ => Complex.exp (2 * π * Complex.I * (ξ * x))).aestronglyMeasurable).mul hh.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ξ => ?_)
      rw [norm_mul]
      have hnorm1 : ‖Complex.exp (2 * π * Complex.I * (ξ * x))‖ = 1 := by
        rw [show (2 : ℂ) * π * Complex.I * (ξ * x) = ((2 * π * (ξ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hnorm1, one_mul]
  rw [hfi_rw]
  have hlin : (∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * (ξ * x)) *
        ((c0 : ℂ) * (g0 ξ : ℂ) + ((c1 / 2 : ℝ) : ℂ) * ((g0 (ξ - 1) : ℂ) + (g0 (ξ + 1) : ℂ)))) =
      (c0 : ℂ) * 𝓕⁻ (fun ξ : ℝ => (g0 ξ : ℂ)) x +
      ((c1 / 2 : ℝ) : ℂ) * (𝓕⁻ (fun ξ : ℝ => (g0 (ξ - 1) : ℂ)) x +
        𝓕⁻ (fun ξ : ℝ => (g0 (ξ + 1) : ℂ)) x) := by
    simp_rw [hfi_rw]
    have hsplit : ∀ ξ : ℝ,
        Complex.exp (2 * π * Complex.I * (ξ * x)) *
          ((c0 : ℂ) * (g0 ξ : ℂ) + ((c1 / 2 : ℝ) : ℂ) * ((g0 (ξ - 1) : ℂ) + (g0 (ξ + 1) : ℂ))) =
        (c0 : ℂ) * (Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 ξ : ℂ)) +
        ((c1 / 2 : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ - 1) : ℂ) +
          Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ + 1) : ℂ)) := by
      intro ξ; ring
    simp_rw [hsplit]
    have h1i : Integrable (fun ξ : ℝ => (c0 : ℂ) * (Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 ξ : ℂ))) :=
      (hchar _ hg0_int).const_mul _
    have h2i : Integrable (fun ξ : ℝ => Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ - 1) : ℂ) +
        Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ + 1) : ℂ)) :=
      (hchar _ hint_sub).add (hchar _ hint_add)
    have h3i : Integrable (fun ξ : ℝ => ((c1 / 2 : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ - 1) : ℂ) +
        Complex.exp (2 * π * Complex.I * (ξ * x)) * (g0 (ξ + 1) : ℂ))) :=
      h2i.const_mul _
    rw [integral_add h1i h3i, integral_const_mul, integral_const_mul,
      integral_add (hchar _ hint_sub) (hchar _ hint_add)]
  rw [hlin, fourierInv_g0_eq_f0, hshift_sub, hshift_add]
  have hcos : Complex.exp (2 * π * Complex.I * x) + Complex.exp (-(2 * π * Complex.I * x)) =
      2 * (Real.cos (2 * π * x) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 : (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, neg_mul]; ring
  unfold fExt
  have h2 : (Complex.exp (2 * π * Complex.I * x) * (f0 x : ℂ) +
      Complex.exp (-(2 * π * Complex.I * x)) * (f0 x : ℂ)) =
      (2 * (Real.cos (2 * π * x) : ℂ)) * (f0 x : ℂ) := by
    rw [← add_mul, hcos]
  rw [h2]
  push_cast
  ring

lemma spectrum_fExt_eq_g : OMA.S_mo_432272.spectrum fExt = fun ξ => (g ξ : ℂ) := by
  have hF_g : 𝓕 (fun ξ : ℝ => (g ξ : ℂ)) = fun x => (fExt x : ℂ) := by
    ext x
    have h1 : 𝓕 (fun ξ : ℝ => (g ξ : ℂ)) x = 𝓕⁻ (fun ξ : ℝ => (g ξ : ℂ)) (-x) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h1, fourierInv_g_eq_fExt, fExt_even]
  have hg_cont : Continuous (fun ξ : ℝ => (g ξ : ℂ)) := Complex.continuous_ofReal.comp g_continuous
  have hinv := Continuous.fourier_fourierInv_eq
    hg_cont
    g_complex_integrable
    (by rw [hF_g]; exact fExt_integrable.ofReal)
  have hfg : 𝓕⁻ (fun ξ : ℝ => (g ξ : ℂ)) = fun x => (fExt x : ℂ) := funext fourierInv_g_eq_fExt
  rw [hfg] at hinv
  exact hinv

lemma fExt_admissible : OMA.S_mo_432272.Admissible fExt := by
  refine ⟨fExt_even, fExt_nonneg, fExt_ge_one_on_Icc, fExt_integrable, fExt_memLp2, ?_, ?_⟩
  · rw [spectrum_fExt_eq_g]; exact g_complex_integrable
  · rw [spectrum_fExt_eq_g]; exact g_complex_memLp2


/-! ### Part 5: Sharp lower bound `4 ≤ B` via Fejér kernel and Gaussian mollification -/

private def fejerK (N : ℕ) (x : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖ ^ 2

private lemma fejerK_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fejerK N x := by
  unfold fejerK; positivity

private lemma fejerK_continuous (N : ℕ) : Continuous (fejerK N) := by
  unfold fejerK
  refine continuous_const.mul ((continuous_norm.comp ?_).pow 2)
  refine continuous_finsetSum _ (fun j _ => ?_)
  fun_prop

private lemma fejerK_periodic (N : ℕ) (x : ℝ) : fejerK N (x + 1) = fejerK N x := by
  unfold fejerK
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (2 : ℂ) * π * Complex.I * (j : ℂ) * (((x + 1 - 1 / 2 : ℝ) : ℂ)) =
      2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ) + (j : ℤ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fejerK_le_N (N : ℕ) (hN : 0 < N) (x : ℝ) : fejerK N x ≤ (N : ℝ) := by
  unfold fejerK
  have hsum : ‖∑ j ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
    calc ‖∑ j ∈ Finset.range N,
            Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖
        ≤ ∑ j ∈ Finset.range N,
            ‖Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show (2 : ℂ) * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ) =
              ((2 * π * (j : ℝ) * (x - 1 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
      _ = (N : ℝ) := by simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : ‖∑ j ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  calc (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N,
          Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ))‖ ^ 2
      ≤ (1 / (N : ℝ)) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (N : ℝ) := by field_simp

private lemma fejerK_eq_trig (N : ℕ) (hN : 0 < N) (x : ℝ) :
    (fejerK N x : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
          Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by
  let z : ℂ := Complex.exp (2 * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 : ℂ) * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ) =
        ((2 * π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hz_pow : ∀ j : ℕ,
      Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ)) = z ^ j := by
    intro j
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hz_zpow : ∀ k : ℤ,
      z ^ (-k) = ((-1 : ℂ) ^ k) * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by
    intro k
    have hz_eq : z = (-1 : ℂ) * Complex.exp (2 * π * Complex.I * (x : ℂ)) := by
      dsimp [z]
      have h1 : (2 : ℂ) * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ) =
          -(π * Complex.I) + 2 * π * Complex.I * (x : ℂ) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hz_eq, mul_zpow, ← Complex.exp_int_mul]
    have hneg1 : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hneg1]
    congr 2; push_cast; ring
  have hnorm_sq : ((‖∑ j ∈ Finset.range N, z ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N), z ^ ((p.1 : ℤ) - (p.2 : ℤ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    rw [map_pow, hz_conj, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hz_ne, sub_eq_add_neg]
  have hfiber : ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N), z ^ ((p.1 : ℤ) - (p.2 : ℤ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((N - k.natAbs : ℕ) : ℂ) * z ^ (-k) := by
    have hmaps : ∀ p ∈ (Finset.range N) ×ˢ (Finset.range N),
        ((p.2 : ℤ) - (p.1 : ℤ)) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hconst : ∀ p ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun p => (p.2 : ℤ) - (p.1 : ℤ) = k),
        z ^ ((p.1 : ℤ) - (p.2 : ℤ)) = z ^ (-k) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      congr 1; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count pairs (j, l) ∈ range N × range N with l - j = k
    have hcard : (((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun p => (p.2 : ℤ) - (p.1 : ℤ) = k)).card = N - k.natAbs := by
      by_cases hk0 : 0 ≤ k
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        have hm : m ≤ N := by omega
        simp only [Int.natAbs_natCast]
        rw [← Finset.card_range (N - m)]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          rw [Finset.mem_range]; omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
          ext <;> omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨(j, j + m), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      · push Not at hk0
        obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hk_eq : k = -(m : ℤ) := by omega
        have hnat : k.natAbs = m := by rw [hk_eq]; simp
        rw [hnat, ← Finset.card_range (N - m)]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          rw [Finset.mem_range]; omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
          ext <;> omega
        · intro l hl
          rw [Finset.mem_range] at hl
          refine ⟨(l + m, l), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
    rw [hcard]
  unfold fejerK
  simp_rw [hz_pow]
  rw [Complex.ofReal_mul, hnorm_sq, hfiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [hz_zpow k]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hle : k.natAbs ≤ N := by omega
  have habs_cast : (|((k : ℤ) : ℝ)| : ℝ) = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcoeff : ((1 / (N : ℝ) : ℝ) : ℂ) * ((N - k.natAbs : ℕ) : ℂ) =
      ((1 - (|((k : ℤ) : ℝ)| : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [habs_cast, Nat.cast_sub hle]
    push_cast
    field_simp
  calc ((1 / (N : ℝ) : ℝ) : ℂ) * (((N - k.natAbs : ℕ) : ℂ) *
        ((-1 : ℂ) ^ k * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))))
      = (((1 / (N : ℝ) : ℝ) : ℂ) * ((N - k.natAbs : ℕ) : ℂ)) * (-1 : ℂ) ^ k *
        Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by ring
    _ = ((1 - (|((k : ℤ) : ℝ)| : ℝ) / (N : ℝ) : ℝ) : ℂ) * (-1 : ℂ) ^ k *
        Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by rw [hcoeff]

private lemma fejerK_integral_01 (N : ℕ) (hN : 0 < N) :
    ∫ x in (0 : ℝ)..1, fejerK N x = 1 := by
  have hC : ((∫ x in (0 : ℝ)..1, fejerK N x : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [fejerK_eq_trig N hN]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ x in (0 : ℝ)..1,
            ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
              Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) =
          if k = 0 then (1 : ℂ) else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul]
        split_ifs with hk0
        · subst hk0; simp
        · have hzero : ∫ x in (0 : ℝ)..1,
              Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) = 0 := by
            let c : ℂ := -2 * π * Complex.I * (k : ℂ)
            have hc : c ≠ 0 := by
              dsimp [c]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk0)
            have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
                HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
                  (Complex.exp (c * (x : ℂ))) x := by
              intro x _
              have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
              have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
                simpa using h1.const_mul c
              exact (h2.cexp.div_const c).congr_deriv (by field_simp)
            have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume 0 1 :=
              (by fun_prop : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
            dsimp [c] at hftc
            rw [hftc]
            have hexp1 : Complex.exp (-2 * π * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
              have : (-2 : ℂ) * π * Complex.I * (k : ℂ) * (1 : ℂ) = ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by
                push_cast; ring
              rw [this, Complex.exp_int_mul_two_pi_mul_I]
            simp only [mul_zero, Complex.exp_zero, hexp1, sub_self]
          rw [hzero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]; omega
      simp
    · intro k _
      exact (by fun_prop : Continuous fun x : ℝ =>
        ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
          Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))).intervalIntegrable 0 1
  exact Complex.ofReal_injective hC

private lemma fejerK_le_inv_sin_sq (N : ℕ) (hN : 0 < N) {x : ℝ}
    (hsin : Real.sin (π * (x - 1 / 2)) ≠ 0) :
    fejerK N x ≤ 1 / ((N : ℝ) * Real.sin (π * (x - 1 / 2)) ^ 2) := by
  let z : ℂ := Complex.exp (2 * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ))
  have hz_pow : ∀ j : ℕ,
      Complex.exp (2 * π * Complex.I * (j : ℂ) * ((x - 1 / 2 : ℝ) : ℂ)) = z ^ j := by
    intro j; dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 : ℂ) * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ) =
        ((2 * π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz_sub_norm : ‖z - 1‖ = 2 * |Real.sin (π * (x - 1 / 2))| := by
    set θ : ℝ := π * (x - 1 / 2)
    have hz_eq : z - 1 = Complex.exp ((θ : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
      dsimp [z, θ]
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.exp ((π * (x - 1 / 2) : ℝ) * Complex.I) *
          (Complex.exp ((π * (x - 1 / 2) : ℝ) * Complex.I) -
            Complex.exp (-((π * (x - 1 / 2) : ℝ) * Complex.I))) =
          Complex.exp (2 * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ)) - 1 := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have e1 : ((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I + ((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I =
            2 * π * Complex.I * ((x - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        have e2 : ((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I + -(((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
          ring
        rw [e1, e2, Complex.exp_zero]
      have h2 : (2 : ℂ) * Complex.I *
          ((Complex.exp (-((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp (((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [neg_mul]
        have : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Complex.exp (-(((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((π * (x - 1 / 2) : ℝ) : ℂ) * Complex.I)) * this
      rw [h2, h1]
    rw [hz_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    simp
  have hz_sub_pos : 0 < ‖z - 1‖ := by
    rw [hz_sub_norm]; exact mul_pos two_pos (abs_pos.mpr hsin)
  have hgeom : (∑ j ∈ Finset.range N, z ^ j) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hsum_norm : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 1 / |Real.sin (π * (x - 1 / 2))| := by
    have hmul : ‖∑ j ∈ Finset.range N, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    rw [hz_sub_norm] at hmul
    have habs_pos : 0 < |Real.sin (π * (x - 1 / 2))| := abs_pos.mpr hsin
    rw [le_div_iff₀ habs_pos]
    linarith
  unfold fejerK
  simp_rw [hz_pow]
  have hsq : ‖∑ j ∈ Finset.range N, z ^ j‖ ^ 2 ≤ (1 / |Real.sin (π * (x - 1 / 2))|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, z ^ j‖ ^ 2
      ≤ (1 / (N : ℝ)) * (1 / |Real.sin (π * (x - 1 / 2))|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / ((N : ℝ) * Real.sin (π * (x - 1 / 2)) ^ 2) := by
        rw [div_pow, one_pow, sq_abs]; ring

private lemma fejerK_integral_Icc_pos (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) ≤
      ∫ x in Icc (1 / 2 - δ) (1 / 2 + δ), fejerK N x := by
  have hsinδ_pos : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have htail : ∀ x : ℝ, (x ∈ Icc (0 : ℝ) (1 / 2 - δ) ∨ x ∈ Icc (1 / 2 + δ) 1) →
      fejerK N x ≤ 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) := by
    intro x hx
    have hsin_ge : Real.sin (π * δ) ≤ |Real.sin (π * (x - 1 / 2))| := by
      rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
      · have h1 : Real.sin (π * (1 / 2 - x)) = -Real.sin (π * (x - 1 / 2)) := by
          rw [show π * (1 / 2 - x) = -(π * (x - 1 / 2)) by ring, Real.sin_neg]
        have hge : Real.sin (π * δ) ≤ Real.sin (π * (1 / 2 - x)) := by
          apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
        have : |Real.sin (π * (x - 1 / 2))| = |Real.sin (π * (1 / 2 - x))| := by
          rw [h1, abs_neg]
        rw [this, abs_of_pos (lt_of_lt_of_le hsinδ_pos hge)]
        exact hge
      · have hge : Real.sin (π * δ) ≤ Real.sin (π * (x - 1 / 2)) := by
          apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
        rw [abs_of_pos (lt_of_lt_of_le hsinδ_pos hge)]
        exact hge
    have hsin_ne : Real.sin (π * (x - 1 / 2)) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_ge; linarith
    have hsq_le : Real.sin (π * δ) ^ 2 ≤ Real.sin (π * (x - 1 / 2)) ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hsinδ_pos) hsin_ge 2
      rwa [sq_abs] at this
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc fejerK N x ≤ 1 / ((N : ℝ) * Real.sin (π * (x - 1 / 2)) ^ 2) :=
          fejerK_le_inv_sin_sq N hN hsin_ne
      _ ≤ 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hNpos))
  have hcont := fejerK_continuous N
  have hsplit : ∫ x in (0 : ℝ)..1, fejerK N x =
      (∫ x in (0 : ℝ)..(1 / 2 - δ), fejerK N x) +
      (∫ x in (1 / 2 - δ)..(1 / 2 + δ), fejerK N x) +
      (∫ x in (1 / 2 + δ)..1, fejerK N x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 1 / 2 + δ) (hcont.intervalIntegrable 0 (1 / 2 + δ)) (hcont.intervalIntegrable (1 / 2 + δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (b := 1 / 2 - δ) (hcont.intervalIntegrable 0 (1 / 2 - δ)) (hcont.intervalIntegrable (1 / 2 - δ) (1 / 2 + δ))]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 - δ), fejerK N x ≤
      (1 / 2 - δ) * (1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) := by
    have := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)
      (hcont.intervalIntegrable (μ := volume) 0 (1 / 2 - δ)) (intervalIntegrable_const)
      (fun x hx => htail x (Or.inl hx))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hright : ∫ x in (1 / 2 + δ)..1, fejerK N x ≤
      (1 / 2 - δ) * (1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) := by
    have := intervalIntegral.integral_mono_on (by linarith : (1 / 2 + δ : ℝ) ≤ 1)
      (hcont.intervalIntegrable (μ := volume) (1 / 2 + δ) 1) (intervalIntegrable_const)
      (fun x hx => htail x (Or.inr hx))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hmid : ∫ x in (1 / 2 - δ)..(1 / 2 + δ), fejerK N x =
      ∫ x in Icc (1 / 2 - δ) (1 / 2 + δ), fejerK N x := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h1 := fejerK_integral_01 N hN
  rw [hsplit, hmid] at h1
  have hNsin_nonneg : 0 ≤ 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) := by positivity
  have hsum_tail : (1 / 2 - δ) * (1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) +
      (1 / 2 - δ) * (1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) ≤
      1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) := by
    nlinarith
  linarith

private lemma fejerK_integral_Icc_neg (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) ≤
      ∫ x in Icc (-(1 / 2) - δ) (-(1 / 2) + δ), fejerK N x := by
  have hshift : ∫ x in Icc (-(1 / 2) - δ) (-(1 / 2) + δ), fejerK N x =
      ∫ x in Icc (1 / 2 - δ) (1 / 2 + δ), fejerK N x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_right (fejerK N) (1 : ℝ)
      (a := -(1 / 2) - δ) (b := -(1 / 2) + δ)
    simp_rw [fejerK_periodic] at hcomp
    have e1 : -(1 / 2) - δ + 1 = 1 / 2 - δ := by ring
    have e2 : -(1 / 2) + δ + 1 = 1 / 2 + δ := by ring
    rw [e1, e2] at hcomp
    exact hcomp
  rw [hshift]
  exact fejerK_integral_Icc_pos N hN hδ0 hδ1

private lemma fejer_sum_bound {g : ℝ → ℂ} {B : ℝ}
    (hvar : OMA.S_mo_432272.VariationAtMost g B) (N : ℕ) (hN : 0 < N) :
    2 * ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) * g k‖ ≤
      B + (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ)‖ := by
  let w : ℤ → ℝ := fun k => 1 - (|k| : ℝ) / (N : ℝ)
  let a : ℤ → ℂ := fun k => (w k : ℂ) * g (k : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hwN : w (N : ℤ) = 0 := by
    dsimp [w]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]; field_simp; ring
  have hwNegN : w (-(N : ℤ)) = 0 := by
    dsimp [w]; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]; field_simp; ring
  have haN : a (N : ℤ) = 0 := by dsimp [a]; rw [hwN]; simp
  have haNegN : a (-(N : ℤ)) = 0 := by dsimp [a]; rw [hwNegN]; simp
  have hsbp : (2 : ℂ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k =
      ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * (a k - a (k + 1)) := by
    have h1 : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * (a k - a (k + 1)) =
        (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k) +
        (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ (k + 1)) * a (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring
    have h2 : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k := by
      have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsub, Finset.sum_insert (by simp), haN, mul_zero, zero_add]
    have h3 : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ (k + 1)) * a (k + 1) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k := by
      have hshift : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ (k + 1)) * a (k + 1) =
          ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ j) * a j := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
        · intro k1 _ k2 _ h; omega
        · intro j hj; rw [Finset.mem_Ioc] at hj
          exact ⟨j - 1, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro k _; rfl
      rw [hshift]
      have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert (-(N : ℤ)) (Finset.Ioc (-(N : ℤ)) (N : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsub, Finset.sum_insert (by simp), haNegN, mul_zero, zero_add]
    rw [h1, h2, h3, two_mul]
  have hterm_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) * g k =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k := by
    apply Finset.sum_congr rfl; intro k _; dsimp [a, w]; ring
  rw [hterm_eq]
  have hnorm_lhs : 2 * ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k‖ =
      ‖(2 : ℂ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * a k‖ := by
    rw [norm_mul]; simp
  rw [hnorm_lhs, hsbp]
  have htri : ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * (a k - a (k + 1))‖ ≤
      (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖) +
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ)‖ := by
    calc ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-1 : ℂ) ^ k) * (a k - a (k + 1))‖
        ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖((-1 : ℂ) ^ k) * (a k - a (k + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ + (1 / (N : ℝ)) * ‖g ((k + 1 : ℤ) : ℝ)‖) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
          rw [norm_mul, hsign, one_mul]
          have hdecomp : a k - a (k + 1) =
              (w k : ℂ) * (g (k : ℝ) - g ((k + 1 : ℤ) : ℝ)) +
              ((w k - w (k + 1) : ℝ) : ℂ) * g ((k + 1 : ℤ) : ℝ) := by
            dsimp [a]; push_cast; ring
          rw [hdecomp]
          have hw_le : |w k| ≤ 1 := by
            dsimp [w]
            have h1 : (|k| : ℝ) ≤ (N : ℝ) := by
              have : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
              exact_mod_cast this
            have h2 : 0 ≤ (|k| : ℝ) / (N : ℝ) := by positivity
            have h3 : (|k| : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr h1
            rw [abs_of_nonneg (by linarith)]; linarith
          have hdw_le : |w k - w (k + 1)| ≤ 1 / (N : ℝ) := by
            dsimp [w]
            have hsub : 1 - |(k : ℝ)| / (N : ℝ) - (1 - |((k + 1 : ℤ) : ℝ)| / (N : ℝ)) =
                (|((k + 1 : ℤ) : ℝ)| - |(k : ℝ)|) / (N : ℝ) := by ring
            rw [hsub, abs_div, abs_of_pos hNpos]
            have htri_abs : |(|((k + 1 : ℤ) : ℝ)| - |(k : ℝ)|)| ≤ 1 := by
              have h1 := abs_abs_sub_abs_le_abs_sub ((k + 1 : ℤ) : ℝ) (k : ℝ)
              have h2 : |((k + 1 : ℤ) : ℝ) - (k : ℝ)| = 1 := by push_cast; ring_nf; norm_num
              linarith
            exact div_le_div_of_nonneg_right htri_abs (le_of_lt hNpos)
          calc ‖(w k : ℂ) * (g (k : ℝ) - g ((k + 1 : ℤ) : ℝ)) +
                  ((w k - w (k + 1) : ℝ) : ℂ) * g ((k + 1 : ℤ) : ℝ)‖
              ≤ ‖(w k : ℂ) * (g (k : ℝ) - g ((k + 1 : ℤ) : ℝ))‖ +
                ‖((w k - w (k + 1) : ℝ) : ℂ) * g ((k + 1 : ℤ) : ℝ)‖ := norm_add_le _ _
            _ = |w k| * ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ +
                |w k - w (k + 1)| * ‖g ((k + 1 : ℤ) : ℝ)‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev]
            _ ≤ 1 * ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ +
                (1 / (N : ℝ)) * ‖g ((k + 1 : ℤ) : ℝ)‖ :=
                add_le_add (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hdw_le (norm_nonneg _))
            _ = ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ + (1 / (N : ℝ)) * ‖g ((k + 1 : ℤ) : ℝ)‖ := by
                rw [one_mul]
      _ = (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖) +
          (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvar_sum : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ ≤ B := by
    let u : ℕ → ℝ := fun j => -(N : ℝ) + (j : ℝ)
    have hu : Monotone u := by
      intro a b hab; dsimp [u]; gcongr
    have hB := hvar u hu (2 * N)
    have hbij : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖g ((k + 1 : ℤ) : ℝ) - g (k : ℝ)‖ =
        ∑ j ∈ Finset.range (2 * N), ‖g (u (j + 1)) - g (u j)‖ := by
      refine Finset.sum_bij (fun k _ => (k + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - (N : ℤ), ?_, ?_⟩
        · rw [Finset.mem_Ico]; omega
        · omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkn : ((k + (N : ℤ)).toNat : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg (by omega)
        have h1 : u ((k + (N : ℤ)).toNat) = (k : ℝ) := by
          dsimp [u]
          have : ((k + (N : ℤ)).toNat : ℝ) = (k : ℝ) + (N : ℝ) := by exact_mod_cast hkn
          linarith
        have h2 : u ((k + (N : ℤ)).toNat + 1) = ((k + 1 : ℤ) : ℝ) := by
          dsimp [u]
          have : ((k + (N : ℤ)).toNat : ℝ) = (k : ℝ) + (N : ℝ) := by exact_mod_cast hkn
          push_cast; linarith
        rw [h1, h2]
    rw [hbij]
    exact hB
  linarith

lemma four_le_of_admissible_variation {f : ℝ → ℝ} {B : ℝ}
    (hadm : OMA.S_mo_432272.Admissible f)
    (hvar : OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum f) B) :
    4 ≤ B := by
  rcases hadm with ⟨_heven, hnonneg, hge1, hf_int, _hf_l2, hspec_int, _hspec_l2⟩
  let fC : ℝ → ℂ := fun x => (f x : ℂ)
  have hfC_int : Integrable fC := hf_int.ofReal
  have hspec_eq : OMA.S_mo_432272.spectrum f = 𝓕 fC := rfl
  have hFfC_int : Integrable (𝓕 fC) := hspec_int
  -- Define real Gaussian mollification f_c and continuous limit f_tilde
  let G : ℝ → ℝ → ℝ := fun c u => Real.sqrt (π * c) * Real.exp (-π ^ 2 * c * u ^ 2)
  let fc : ℝ → ℝ → ℝ := fun c v => ∫ w : ℝ, G c (v - w) * f w
  let ftilde : ℝ → ℝ := fun v => (𝓕⁻ (𝓕 fC) v).re
  have hG_nonneg : ∀ c u : ℝ, 0 ≤ G c u := fun c u => by dsimp [G]; positivity
  have hG_int_eq : ∀ c : ℝ, 0 < c → ∫ u : ℝ, G c u = 1 := by
    intro c hc
    dsimp [G]
    rw [integral_const_mul]
    have h1 : (∫ u : ℝ, Real.exp (-π ^ 2 * c * u ^ 2)) = Real.sqrt (π / (π ^ 2 * c)) := by
      have := integral_gaussian (π ^ 2 * c)
      simpa [neg_mul] using this
    rw [h1, ← Real.sqrt_mul (by positivity)]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hc0 : c ≠ 0 := ne_of_gt hc
    have : π * c * (π / (π ^ 2 * c)) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  -- Key identity: (fc c v : ℂ) = 𝓕⁻ (ξ ↦ cexp (-c⁻¹ ξ²) * 𝓕 fC ξ) v
  have hfc_eq_fi : ∀ c : ℝ, 0 < c → ∀ v : ℝ,
      (fc c v : ℂ) = 𝓕⁻ (fun ξ : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2) * 𝓕 fC ξ) v := by
    intro c hc v
    have hc_pos_re : 0 < (c⁻¹ : ℂ).re := by simp [hc]
    have J : Integrable (fun w : ℝ => Complex.exp (-((c⁻¹ : ℂ) * (‖w‖ : ℂ) ^ 2) +
        2 * π * Complex.I * (inner ℝ v w : ℂ))) := by
      simpa [neg_mul] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℝ) hc_pos_re (2 * π * Complex.I) v
    have hflip := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner J hfC_int).symm
    have hLHS : (∫ w : ℝ, Complex.exp (-((c⁻¹ : ℂ) * (‖w‖ : ℂ) ^ 2) +
        2 * π * Complex.I * (inner ℝ v w : ℂ)) • 𝓕 fC w) =
        𝓕⁻ (fun ξ : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2) * 𝓕 fC ξ) v := by
      rw [Real.fourierInv_eq']
      congr 1; ext w
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [Real.norm_eq_abs]
      have hsq : ((|w| : ℝ) : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
      rw [hsq]
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast; ring
    have hRHS : (∫ w : ℝ, 𝓕 (fun ξ : ℝ => Complex.exp (-((c⁻¹ : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        2 * π * Complex.I * (inner ℝ v ξ : ℂ))) w • fC w) = (fc c v : ℂ) := by
      have hpoint : ∀ w : ℝ,
          𝓕 (fun ξ : ℝ => Complex.exp (-((c⁻¹ : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
            2 * π * Complex.I * (inner ℝ v ξ : ℂ))) w • fC w =
          ((G c (v - w) * f w : ℝ) : ℂ) := by
        intro w
        have hgauss := fourier_gaussian_innerProductSpace' (V := ℝ) (b := (c⁻¹ : ℂ)) (by simpa) v w
        have heq_fn : (fun ξ : ℝ => Complex.exp (-((c⁻¹ : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
            2 * π * Complex.I * (inner ℝ v ξ : ℂ))) =
            (fun ξ : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
              2 * π * Complex.I * (inner ℝ v ξ : ℂ))) := by
          ext ξ; simp [neg_mul]
        rw [heq_fn, hgauss]
        simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
        dsimp [G, fC]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 1
        congr 1
        · rw [div_inv_eq_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
          push_cast; rfl
        · congr 1
          have habs : ((|v - w| : ℝ) : ℂ) ^ 2 = ((v - w : ℝ) : ℂ) ^ 2 := by
            rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
          rw [div_inv_eq_mul, habs]
          push_cast; ring
      simp_rw [hpoint]
      exact integral_ofReal (𝕜 := ℂ)
    rw [← hLHS, ← hRHS]
    simpa using! hflip.symm
  have hfc_nonneg : ∀ c : ℝ, 0 < c → ∀ v : ℝ, 0 ≤ fc c v := by
    intro c _ v
    exact integral_nonneg (fun w => mul_nonneg (hG_nonneg c (v - w)) (hnonneg w))
  have hfc_abs_le : ∀ c : ℝ, 0 < c → ∀ v : ℝ, |fc c v| ≤ ∫ ξ : ℝ, ‖𝓕 fC ξ‖ := by
    intro c hc v
    have hnorm : |fc c v| = ‖(fc c v : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hfc_eq_fi c hc v, Real.fourierInv_eq']
    calc ‖∫ ξ : ℝ, Complex.exp (↑(2 * π * inner ℝ ξ v) * Complex.I) •
            (Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2) * 𝓕 fC ξ)‖
        ≤ ∫ ξ : ℝ, ‖Complex.exp (↑(2 * π * inner ℝ ξ v) * Complex.I) •
            (Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2) * 𝓕 fC ξ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, ‖𝓕 fC ξ‖ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            hFfC_int.norm
          refine Filter.Eventually.of_forall (fun ξ => ?_)
          dsimp only
          rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hexp_le : ‖Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2)‖ ≤ 1 := by
            rw [Complex.norm_exp]
            have hre : (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2).re = -(c⁻¹ * ξ ^ 2) := by
              simp [sq]
            rw [hre, Real.exp_le_one_iff]
            have : 0 ≤ c⁻¹ * ξ ^ 2 := by positivity
            linarith
          exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  -- Integrability of fc c via Tonelli/Fubini
  have hfc_int : ∀ c : ℝ, 0 < c → Integrable (fc c) := by
    intro c hc
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => G c (p.1 - p.2) * f p.2)
        (volume.prod volume) := by
      have h1 : Continuous (fun p : ℝ × ℝ => G c (p.1 - p.2)) := by dsimp [G]; fun_prop
      exact h1.aestronglyMeasurable.mul (hf_int.aestronglyMeasurable.comp_snd)
    have hprod : Integrable (fun p : ℝ × ℝ => G c (p.1 - p.2) * f p.2) (volume.prod volume) := by
      rw [integrable_prod_iff' hmeas]
      refine ⟨Filter.Eventually.of_forall (fun w => ?_), ?_⟩
      · have hGint : Integrable (fun v : ℝ => G c (v - w)) := by
          have h0 : Integrable (fun u : ℝ => G c u) := by
            dsimp [G]
            have := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < π ^ 2 * c)
            simpa [neg_mul] using this.const_mul (Real.sqrt (π * c))
          exact h0.comp_sub_right w
        exact hGint.mul_const (f w)
      · have heq : (fun w : ℝ => ∫ v : ℝ, ‖G c (v - w) * f w‖) = f := by
          ext w
          have hpos : ∀ v : ℝ, ‖G c (v - w) * f w‖ = G c (v - w) * f w := fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nonneg c _) (hnonneg w))]
          simp_rw [hpos]
          rw [integral_mul_const, integral_sub_right_eq_self (G c) w, hG_int_eq c hc, one_mul]
        rw [heq]
        exact hf_int
    exact hprod.integral_prod_left
  -- Fourier transform of fc c is ξ ↦ exp(-c⁻¹ ξ²) * 𝓕 fC ξ
  have hfourier_fc : ∀ c : ℝ, 0 < c → ∀ ξ : ℝ,
      𝓕 (fun v : ℝ => (fc c v : ℂ)) ξ =
        Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2) * 𝓕 fC ξ := by
    intro c hc ξ
    let gc : ℝ → ℂ := fun t => Complex.exp (-(c⁻¹ : ℂ) * (t : ℂ) ^ 2) * 𝓕 fC t
    have hFfC_cont : Continuous (𝓕 fC) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by fun_prop) hfC_int
    have hgc_cont : Continuous gc :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (t : ℂ) ^ 2)).mul hFfC_cont
    have hgc_int : Integrable gc := by
      refine hFfC_int.norm.mono' hgc_cont.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp [gc]
      rw [norm_mul]
      have hexp_le : ‖Complex.exp (-(c⁻¹ : ℂ) * (t : ℂ) ^ 2)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-(c⁻¹ : ℂ) * (t : ℂ) ^ 2).re = -(c⁻¹ * t ^ 2) := by simp [sq]
        rw [hre, Real.exp_le_one_iff]
        have : 0 ≤ c⁻¹ * t ^ 2 := by positivity
        linarith
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
    have hfi_gc : 𝓕⁻ gc = fun v => (fc c v : ℂ) := funext (fun v => (hfc_eq_fi c hc v).symm)
    have hF_gc_int : Integrable (𝓕 gc) := by
      have heq : 𝓕 gc = fun v => (fc c (-v) : ℂ) := by
        ext v
        have h1 : 𝓕 gc v = 𝓕⁻ gc (-v) := by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
        rw [h1, hfi_gc]
      rw [heq]
      exact ((hfc_int c hc).comp_neg).ofReal
    have hinv := Continuous.fourier_fourierInv_eq hgc_cont hgc_int hF_gc_int
    rw [hfi_gc] at hinv
    exact congrFun hinv ξ
  -- Pointwise convergence fc c v → ftilde v as c → ∞
  have hfc_tendsto : ∀ v : ℝ, Tendsto (fun c : ℝ => fc c v) atTop (𝓝 (ftilde v)) := by
    intro v
    have hC := Real.tendsto_integral_gaussian_smul hfC_int hFfC_int v
    have hre := (Complex.continuous_re.tendsto _).comp hC
    refine hre.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    rw [Set.mem_Ioi] at hc
    have hpoint : ∀ w : ℝ,
        (((π * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
          Complex.exp (-π ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • fC w) =
        ((G c (v - w) * f w : ℝ) : ℂ) := by
      intro w
      simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
      dsimp [G, fC]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 1; congr 1
      · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
      · congr 1
        have habs : ((|v - w| : ℝ) : ℂ) ^ 2 = ((v - w : ℝ) : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
        rw [habs]; push_cast; ring
    change (∫ w : ℝ, (((π * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
      Complex.exp (-π ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • fC w)).re = fc c v
    simp_rw [hpoint]
    have hi : ∫ w : ℝ, ((G c (v - w) * f w : ℝ) : ℂ) = (fc c v : ℂ) := integral_ofReal (𝕜 := ℂ)
    rw [hi, Complex.ofReal_re]
  -- Continuity of ftilde and ftilde ≥ 1 on [-1/2, 1/2]
  have hftilde_cont : Continuous ftilde :=
    Complex.continuous_re.comp
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hFfC_int)
  have hftilde_ge1 : ∀ v ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 1 ≤ ftilde v := by
    have hopen : ∀ v ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), 1 ≤ ftilde v := by
      intro v hv
      set δ := min (1 / 2 - v) (v + 1 / 2)
      have hδ : 0 < δ := lt_min (by linarith [hv.2]) (by linarith [hv.1])
      let tri : ℝ → ℝ := fun w => max 0 (1 - |w - v| / δ)
      have htri_cont : Continuous tri := by dsimp [tri]; fun_prop
      have htri_supp : HasCompactSupport tri := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := v - δ) (b := v + δ)) ?_
        intro w hw
        rw [Function.mem_support] at hw
        by_contra hnot
        apply hw
        dsimp [tri]
        rw [max_eq_left_iff]
        have hgt : δ ≤ |w - v| := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
        have : 1 ≤ |w - v| / δ := (one_le_div hδ).mpr hgt
        linarith
      have htri_int : Integrable tri := htri_cont.integrable_of_hasCompactSupport htri_supp
      have htri_le : ∀ w : ℝ, tri w ≤ f w := by
        intro w
        dsimp [tri]
        by_cases h1 : |w - v| ≤ δ
        · have hw_in : w ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
            have hle1 : δ ≤ 1 / 2 - v := min_le_left _ _
            have hle2 : δ ≤ v + 1 / 2 := min_le_right _ _
            rcases abs_le.mp h1 with ⟨ha, hb⟩
            exact ⟨by linarith, by linarith⟩
          have htri_le1 : max 0 (1 - |w - v| / δ) ≤ 1 := by
            refine max_le (by norm_num) ?_
            have : 0 ≤ |w - v| / δ := by positivity
            linarith
          exact le_trans htri_le1 (hge1 w hw_in)
        · push Not at h1
          have : 1 ≤ |w - v| / δ := (one_le_div hδ).mpr (le_of_lt h1)
          rw [max_eq_left (by linarith)]
          exact hnonneg w
      have htri_tendsto : Tendsto (fun c : ℝ => ∫ w : ℝ, G c (v - w) * tri w) atTop (𝓝 1) := by
        have hC := Real.tendsto_integral_gaussian_smul' htri_int.ofReal
          (Complex.continuous_ofReal.comp htri_cont).continuousAt (v := v)
        have hre := (Complex.continuous_re.tendsto _).comp hC
        have htv : ((Complex.ofReal ∘ tri) v).re = 1 := by dsimp [tri]; simp
        rw [htv] at hre
        refine hre.congr' ?_
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        rw [Set.mem_Ioi] at hc
        have hpoint : ∀ w : ℝ,
            (((π * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
              Complex.exp (-π ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • (tri w : ℂ)) =
            ((G c (v - w) * tri w : ℝ) : ℂ) := by
          intro w
          simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
          dsimp [G]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
          congr 1; congr 1
          · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
          · congr 1
            have habs : ((|v - w| : ℝ) : ℂ) ^ 2 = ((v - w : ℝ) : ℂ) ^ 2 := by
              rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
            rw [habs]; push_cast; ring
        change (∫ w : ℝ, (((π * c : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) *
          Complex.exp (-π ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • (tri w : ℂ))).re =
          ∫ w : ℝ, G c (v - w) * tri w
        simp_rw [hpoint]
        have hi : ∫ w : ℝ, ((G c (v - w) * tri w : ℝ) : ℂ) = ((∫ w : ℝ, G c (v - w) * tri w : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ)
        rw [hi, Complex.ofReal_re]
      have hle_ev : ∀ᶠ c : ℝ in atTop, ∫ w : ℝ, G c (v - w) * tri w ≤ fc c v := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        rw [Set.mem_Ioi] at hc
        have hG_bdd : ∀ w : ℝ, G c (v - w) ≤ Real.sqrt (π * c) := fun w => by
          dsimp [G]
          have h1 : Real.exp (-π ^ 2 * c * (v - w) ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ π ^ 2 * c * (v - w) ^ 2 := by positivity
            linarith
          exact mul_le_of_le_one_right (by positivity) h1
        have hint1 : Integrable (fun w : ℝ => G c (v - w) * tri w) := by
          refine (htri_int.norm.const_mul (Real.sqrt (π * c))).mono'
            ((by dsimp [G]; fun_prop : Continuous fun w => G c (v - w)).mul htri_cont).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall (fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nonneg c _)]
          exact mul_le_mul_of_nonneg_right (hG_bdd w) (abs_nonneg _)
        have hint2 : Integrable (fun w : ℝ => G c (v - w) * f w) := by
          refine (hf_int.norm.const_mul (Real.sqrt (π * c))).mono'
            (((by dsimp [G]; fun_prop : Continuous fun w => G c (v - w)).aestronglyMeasurable).mul
              hf_int.aestronglyMeasurable) ?_
          refine Filter.Eventually.of_forall (fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nonneg c _)]
          exact mul_le_mul_of_nonneg_right (hG_bdd w) (abs_nonneg _)
        exact integral_mono hint1 hint2 (fun w => mul_le_mul_of_nonneg_left (htri_le w) (hG_nonneg c _))
      exact le_of_tendsto_of_tendsto htri_tendsto (hfc_tendsto v) hle_ev
    -- Close from Ioo to Icc by continuity
    intro v hv
    have hcl : Icc (-(1 / 2 : ℝ)) (1 / 2) = closure (Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
      (closure_Ioo (by norm_num : -(1 / 2 : ℝ) ≠ 1 / 2)).symm
    rw [hcl] at hv
    have hclosed : IsClosed {x : ℝ | 1 ≤ ftilde x} := isClosed_le continuous_const hftilde_cont
    exact hclosed.closure_subset_iff.mpr hopen hv
  -- Now prove 4 ≤ B by showing ∀ ε ∈ (0, 1), 4 * (1 - ε) ^ 2 ≤ B
  suffices hmain : ∀ ε : ℝ, 0 < ε → ε < 1 → 4 * (1 - ε) ^ 2 ≤ B by
    by_contra hlt
    push Not at hlt
    -- Pick small ε > 0 with 4 * (1 - ε)^2 > B
    set ε := min ((4 - B) / 16) (1 / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hle := hmain ε hε0 hε1
    have hε_le : ε ≤ (4 - B) / 16 := min_le_left _ _
    nlinarith [sq_nonneg ε]
  intro ε hε0 hε1
  -- Pick δ ∈ (0, 1/4) such that ftilde ≥ 1 - ε on [±1/2 - δ, ±1/2 + δ]
  have hnhd_pos : ∀ᶠ x in 𝓝 (1 / 2 : ℝ), 1 - ε < ftilde x :=
    (hftilde_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith [hftilde_ge1 (1 / 2) (by norm_num)])))
  have hnhd_neg : ∀ᶠ x in 𝓝 (-(1 / 2) : ℝ), 1 - ε < ftilde x :=
    (hftilde_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith [hftilde_ge1 (-(1 / 2)) (by norm_num)])))
  rw [Metric.eventually_nhds_iff] at hnhd_pos hnhd_neg
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hnhd_pos
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hnhd_neg
  set δ := min (min (δ1 / 2) (δ2 / 2)) (1 / 8)
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let I1 : Set ℝ := Icc (-(1 / 2) - δ) (-(1 / 2) + δ)
  let I2 : Set ℝ := Icc (1 / 2 - δ) (1 / 2 + δ)
  have hI1_ge : ∀ x ∈ I1, 1 - ε ≤ ftilde x := by
    intro x hx
    have hdist : dist x (-(1 / 2)) < δ2 := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ2 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact le_of_lt (hδ2 hdist)
  have hI2_ge : ∀ x ∈ I2, 1 - ε ≤ ftilde x := by
    intro x hx
    have hdist : dist x (1 / 2) < δ1 := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact le_of_lt (hδ1 hdist)
  have hdisj : Disjoint I1 I2 := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    have : δ ≤ 1 / 8 := min_le_right _ _
    linarith [hx1.2, hx2.1]
  -- For EVERY N ≥ 1, prove the Fejér-Fourier inequality by sending c → ∞
  have hfejer_step : ∀ N : ℕ, 0 < N →
      2 * (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) ≤
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) * 𝓕 fC k‖ := by
    intro N hN
    -- For every c > 0, compare ∫_{I1 ∪ I2} fc c * K_N ≤ ∫_ℝ fc c * K_N = Re(∑ ...) ≤ ‖∑ ...‖
    have hfor_c : ∀ c : ℝ, 0 < c →
        (∫ x in I1, fc c x * fejerK N x) + (∫ x in I2, fc c x * fejerK N x) ≤
          ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
              (Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2) * 𝓕 fC k)‖ := by
      intro c hc
      have hprod_int : Integrable (fun x : ℝ => fc c x * fejerK N x) := by
        refine ((hfc_int c hc).norm.const_mul (N : ℝ)).mono'
          ((hfc_int c hc).aestronglyMeasurable.mul (fejerK_continuous N).aestronglyMeasurable) ?_
        refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerK_nonneg N x), mul_comm]
        exact mul_le_mul_of_nonneg_right (fejerK_le_N N hN x) (abs_nonneg _)
      have hle_total : (∫ x in I1, fc c x * fejerK N x) + (∫ x in I2, fc c x * fejerK N x) ≤
          ∫ x : ℝ, fc c x * fejerK N x := by
        rw [← setIntegral_union hdisj measurableSet_Icc hprod_int.integrableOn hprod_int.integrableOn]
        exact setIntegral_le_integral hprod_int
          (Filter.Eventually.of_forall (fun x => mul_nonneg (hfc_nonneg c hc x) (fejerK_nonneg N x)))
      have heval : ((∫ x : ℝ, fc c x * fejerK N x : ℝ) : ℂ) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
              (Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2) * 𝓕 fC k) := by
        have hi_c : ((∫ x : ℝ, fc c x * fejerK N x : ℝ) : ℂ) =
            ∫ x : ℝ, ((fc c x * fejerK N x : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
        rw [hi_c]
        have hpoint : ∀ x : ℝ, ((fc c x * fejerK N x : ℝ) : ℂ) =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
                (Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) * (fc c x : ℂ)) := by
          intro x
          rw [Complex.ofReal_mul, fejerK_eq_trig N hN x, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
        simp_rw [hpoint]
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [integral_const_mul]
          have hfk := hfourier_fc c hc (k : ℝ)
          rw [Complex.ofReal_intCast] at hfk
          rw [← hfk]
          congr 1
          rw [Real.fourier_eq']
          congr 1; ext x
          rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
          congr 2; push_cast; ring
        · intro k _
          have hfcC : Integrable (fun x : ℝ => (fc c x : ℂ)) := (hfc_int c hc).ofReal
          have h1 : Integrable (fun x : ℝ =>
              Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) * (fc c x : ℂ)) := by
            refine hfcC.norm.mono'
              ((by fun_prop : Continuous fun x : ℝ =>
                Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
                hfcC.aestronglyMeasurable) ?_
            refine Filter.Eventually.of_forall (fun x => ?_)
            rw [norm_mul]
            have hnorm1 : ‖Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
              rw [show (-2 : ℂ) * π * Complex.I * (k : ℂ) * (x : ℂ) =
                  ((-2 * π * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hnorm1, one_mul]
          exact h1.const_mul _
      have hre_le : ∫ x : ℝ, fc c x * fejerK N x ≤
          ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
              (Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2) * 𝓕 fC k)‖ := by
        have := congrArg Complex.re heval
        rw [Complex.ofReal_re] at this
        rw [this]
        exact Complex.re_le_norm _
      exact le_trans hle_total hre_le
    -- Pass to limit c → ∞ via dominated convergence on I1 and I2
    let Mbd : ℝ := (∫ ξ : ℝ, ‖𝓕 fC ξ‖) * (N : ℝ)
    have hlim_I : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ →
        Tendsto (fun c : ℝ => ∫ x in s, fc c x * fejerK N x) atTop
          (𝓝 (∫ x in s, ftilde x * fejerK N x)) := by
      intro s hs hfin
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mbd) ?_ ?_ ?_ ?_
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        exact ((hfc_int c hc).aestronglyMeasurable.mul (fejerK_continuous N).aestronglyMeasurable).restrict
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerK_nonneg N x)]
        exact mul_le_mul (hfc_abs_le c hc x) (fejerK_le_N N hN x) (fejerK_nonneg N x)
          (integral_nonneg (fun _ => norm_nonneg _))
      · exact integrableOn_const hfin.ne
      · refine Filter.Eventually.of_forall (fun x => ?_)
        exact (hfc_tendsto x).mul_const (fejerK N x)
    have hlim_lhs : Tendsto (fun c : ℝ =>
        (∫ x in I1, fc c x * fejerK N x) + (∫ x in I2, fc c x * fejerK N x)) atTop
        (𝓝 ((∫ x in I1, ftilde x * fejerK N x) + (∫ x in I2, ftilde x * fejerK N x))) :=
      (hlim_I I1 measurableSet_Icc (by dsimp [I1]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).add
        (hlim_I I2 measurableSet_Icc (by dsimp [I2]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    have hlim_rhs : Tendsto (fun c : ℝ =>
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) *
            (Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2) * 𝓕 fC k)‖) atTop
        (𝓝 ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) * 𝓕 fC k‖) := by
      refine (continuous_norm.tendsto _).comp ?_
      refine tendsto_finsetSum _ (fun k _ => ?_)
      have hexp : Tendsto (fun c : ℝ => Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun c : ℝ => -(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2) atTop (𝓝 0) := by
          have hinv : Tendsto (fun c : ℝ => (c⁻¹ : ℝ)) atTop (𝓝 0) := tendsto_inv_atTop_zero
          have hinvC : Tendsto (fun c : ℝ => (c⁻¹ : ℂ)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun c : ℝ => ((c⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).comp hinv
            simpa only [Complex.ofReal_inv] using h1
          have hneg := hinvC.neg.mul_const (((k : ℤ) : ℂ) ^ 2)
          simpa using hneg
        have hexp0 : Tendsto (fun c : ℝ => Complex.exp (-(c⁻¹ : ℂ) * ((k : ℤ) : ℂ) ^ 2)) atTop (𝓝 (Complex.exp 0)) :=
          (Complex.continuous_exp.tendsto 0).comp h0
        simpa [Complex.exp_zero] using hexp0
      simpa using (hexp.mul_const (𝓕 fC k)).const_mul
        (((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k))
    have hlim_le : (∫ x in I1, ftilde x * fejerK N x) + (∫ x in I2, ftilde x * fejerK N x) ≤
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k) * 𝓕 fC k‖ :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc; exact hfor_c c hc)
    have hI1_lb : (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) ≤
        ∫ x in I1, ftilde x * fejerK N x := by
      have h1 : ∫ x in I1, (1 - ε) * fejerK N x ≤ ∫ x in I1, ftilde x * fejerK N x := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
        · exact ((fejerK_continuous N).const_mul (1 - ε)).continuousOn.integrableOn_Icc
        · exact (hftilde_cont.mul (fejerK_continuous N)).continuousOn.integrableOn_Icc
        · intro x hx
          exact mul_le_mul_of_nonneg_right (hI1_ge x hx) (fejerK_nonneg N x)
      rw [integral_const_mul] at h1
      have h2 := fejerK_integral_Icc_neg N hN hδ0 hδ_lt
      calc (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2))
          ≤ (1 - ε) * ∫ x in I1, fejerK N x := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ ∫ x in I1, ftilde x * fejerK N x := h1
    have hI2_lb : (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) ≤
        ∫ x in I2, ftilde x * fejerK N x := by
      have h1 : ∫ x in I2, (1 - ε) * fejerK N x ≤ ∫ x in I2, ftilde x * fejerK N x := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
        · exact ((fejerK_continuous N).const_mul (1 - ε)).continuousOn.integrableOn_Icc
        · exact (hftilde_cont.mul (fejerK_continuous N)).continuousOn.integrableOn_Icc
        · intro x hx
          exact mul_le_mul_of_nonneg_right (hI2_ge x hx) (fejerK_nonneg N x)
      rw [integral_const_mul] at h1
      have h2 := fejerK_integral_Icc_pos N hN hδ0 hδ_lt
      calc (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2))
          ≤ (1 - ε) * ∫ x in I2, fejerK N x := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ ∫ x in I2, ftilde x * fejerK N x := h1
    linarith
  -- Combine with summation by parts and Riemann-Lebesgue (`Real.zero_at_infty_fourier`)!
  suffices hη : ∀ η : ℝ, 0 < η → 4 * (1 - ε) ^ 2 ≤ B + 3 * η by
    by_contra hlt; push Not at hlt
    have := hη ((4 * (1 - ε) ^ 2 - B) / 6) (by linarith)
    linarith
  intro η hη
  have hrl : Tendsto (𝓕 fC) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier fC
  have hev : ∀ᶠ x : ℝ in cocompact ℝ, ‖𝓕 fC x‖ < η := by
    have hball : Metric.ball (0 : ℂ) η ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hη
    filter_upwards [hrl hball] with x hx
    simpa [Metric.mem_ball, dist_zero_right] using hx
  rw [Filter.Eventually, mem_cocompact] at hev
  obtain ⟨Kset, hKcomp, hKsub⟩ := hev
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (max R 0)
  have hlarge : ∀ x : ℝ, (K : ℝ) ≤ |x| → ‖𝓕 fC x‖ ≤ η := by
    intro x hx
    have hnot : x ∉ Kset := by
      intro hxK
      have hmem := hR hxK
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have : R < (K : ℝ) := lt_of_le_of_lt (le_max_left R 0) hK
      linarith
    exact le_of_lt (hKsub hnot)
  let C : ℝ := ∫ t : ℝ, ‖fC t‖
  have hC_nonneg : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hbdd : ∀ x : ℝ, ‖𝓕 fC x‖ ≤ C := by
    intro x
    rw [Real.fourier_eq']
    calc ‖∫ t : ℝ, Complex.exp (↑(-2 * π * inner ℝ t x) * Complex.I) • fC t‖
        ≤ ∫ t : ℝ, ‖Complex.exp (↑(-2 * π * inner ℝ t x) * Complex.I) • fC t‖ :=
          norm_integral_le_integral_norm _
      _ = C := by
          dsimp [C]; congr 1; ext t
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsinδ_pos : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max (max (1 / (ε * Real.sin (π * δ) ^ 2)) (((2 * K + 1 : ℕ) : ℝ) * C / η)) 1)
  have hNpos : 0 < N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hfejer := hfejer_step N hNpos
  have hsbp := fejer_sum_bound hvar N hNpos
  have htail_eps : 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) ≤ ε := by
    have h1 : 1 / (ε * Real.sin (π * δ) ^ 2) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
    have h2 : 1 < (N : ℝ) * (ε * Real.sin (π * δ) ^ 2) := (div_lt_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Bound the Cesàro average (1 / N) * ∑_{k ∈ Ico (-N) N} ‖𝓕 fC (k + 1)‖ ≤ 3 * η
  have hcesaro : (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖ ≤ 3 * η := by
    let S := Finset.Ico (-(N : ℤ)) (N : ℤ)
    let Ssmall := S.filter (fun k => |k + 1| < (K : ℤ))
    let Slarge := S.filter (fun k => ¬ |k + 1| < (K : ℤ))
    have hpart : ∑ k ∈ S, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖ =
        (∑ k ∈ Ssmall, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖) + (∑ k ∈ Slarge, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖) :=
      (Finset.sum_filter_add_sum_filter_not S (fun k => |k + 1| < (K : ℤ)) _).symm
    have hsmall_card : Ssmall.card ≤ 2 * K + 1 := by
      have hsub : Ssmall ⊆ Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) - 1) := by
        intro k hk
        simp only [Ssmall, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have := abs_lt.mp hk.2
        omega
      calc Ssmall.card ≤ (Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) - 1)).card := Finset.card_le_card hsub
        _ = 2 * K + 1 := by
            rw [Int.card_Icc]; omega
    have hsmall_sum : ∑ k ∈ Ssmall, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖ ≤ ((2 * K + 1 : ℕ) : ℝ) * C := by
      calc ∑ k ∈ Ssmall, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖
          ≤ ∑ _k ∈ Ssmall, C := Finset.sum_le_sum (fun k _ => hbdd _)
        _ = (Ssmall.card : ℝ) * C := by simp
        _ ≤ ((2 * K + 1 : ℕ) : ℝ) * C :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsmall_card) hC_nonneg
    have hlarge_card : Slarge.card ≤ 2 * N := by
      calc Slarge.card ≤ S.card := Finset.card_filter_le _ _
        _ = 2 * N := by dsimp [S]; rw [Int.card_Ico]; omega
    have hlarge_sum : ∑ k ∈ Slarge, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖ ≤ (2 * N : ℝ) * η := by
      calc ∑ k ∈ Slarge, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖
          ≤ ∑ _k ∈ Slarge, η := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Slarge, Finset.mem_filter, not_lt] at hk
            apply hlarge
            have : (K : ℝ) ≤ (|k + 1| : ℝ) := by exact_mod_cast hk.2
            simpa using this
        _ = (Slarge.card : ℝ) * η := by simp
        _ ≤ ((2 * N : ℕ) : ℝ) * η :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlarge_card) (le_of_lt hη)
        _ = (2 * N : ℝ) * η := by push_cast; ring
    have hdiv_small : ((2 * K + 1 : ℕ) : ℝ) * C / (N : ℝ) ≤ η := by
      have h1 : ((2 * K + 1 : ℕ) : ℝ) * C / η < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
      have h2 : ((2 * K + 1 : ℕ) : ℝ) * C < (N : ℝ) * η := (div_lt_iff₀ hη).mp h1
      exact (div_le_iff₀ hNreal).mpr (by linarith)
    rw [hpart]
    calc (1 / (N : ℝ)) * ((∑ k ∈ Ssmall, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖) +
            (∑ k ∈ Slarge, ‖𝓕 fC ((k + 1 : ℤ) : ℝ)‖))
        ≤ (1 / (N : ℝ)) * (((2 * K + 1 : ℕ) : ℝ) * C + (2 * N : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (add_le_add hsmall_sum hlarge_sum) (by positivity)
      _ = ((2 * K + 1 : ℕ) : ℝ) * C / (N : ℝ) + 2 * η := by field_simp
      _ ≤ 3 * η := by linarith
  have h1m : 1 - ε ≤ 1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2) := by linarith
  have h4 : 4 * (1 - ε) ^ 2 ≤ 4 * (1 - ε) * (1 - 1 / ((N : ℝ) * Real.sin (π * δ) ^ 2)) := by
    have : 0 ≤ 4 * (1 - ε) := by linarith
    nlinarith
  rw [hspec_eq] at hsbp
  linarith

end
end OMA_mo432272

theorem OMA.solution : type_of% @OMA.S_mo_432272.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨OMA_mo432272.fExt, OMA_mo432272.fExt_admissible, by
      rw [OMA_mo432272.spectrum_fExt_eq_g]; exact OMA_mo432272.g_variation_le_4⟩
  · rintro B ⟨f, hadm, hvar⟩
    exact OMA_mo432272.four_le_of_admissible_variation hadm hvar
  · exact ⟨OMA_mo432272.fExt, OMA_mo432272.fExt_continuous, OMA_mo432272.fExt_admissible,
      OMA_mo432272.fExt_zero, by
        rw [OMA_mo432272.spectrum_fExt_eq_g]; exact OMA_mo432272.g_variation_le_4⟩
