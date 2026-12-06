import OMAStatements.S_mo_142697
import Mathlib

namespace P142697

open Filter Topology Set Real MeasureTheory

noncomputable def Si (M : ℝ) : ℝ := ∫ t in (0 : ℝ)..M, sinc t
noncomputable def hh (M : ℝ) : ℝ := sin (M / 2) * sinc (M / 2)
noncomputable def E (M : ℝ) : ℝ := Si M - hh M
noncomputable def G (M : ℝ) : ℝ := Si M - sin M

lemma hasDerivAt_Si (M : ℝ) : HasDerivAt Si (sinc M) M :=
  intervalIntegral.integral_hasDerivAt_right (continuous_sinc.intervalIntegrable _ _)
    (continuous_sinc.stronglyMeasurableAtFilter _ _) continuous_sinc.continuousAt

lemma cont_Si : Continuous Si := continuous_iff_continuousAt.2 fun M =>
  (hasDerivAt_Si M).continuousAt

lemma cont_hh : Continuous hh := by
  unfold hh; fun_prop

lemma cont_E : Continuous E := cont_Si.sub cont_hh

lemma hh_eq (M : ℝ) (hM : M ≠ 0) : hh M = (1 - cos M) / M := by
  unfold hh
  rw [sinc_of_ne_zero (by positivity : M / 2 ≠ 0)]
  have : cos M = 1 - 2 * sin (M / 2) ^ 2 := by
    have h := cos_sq_add_sin_sq (M / 2)
    rw [show M = 2 * (M / 2) by ring, cos_two_mul]
    rw [show 2 * (M / 2) / 2 = M / 2 by ring]
    linarith
  rw [this]; field_simp; ring

lemma hasDerivAt_hh (M : ℝ) (hM : 0 < M) :
    HasDerivAt hh ((sin M * M - (1 - cos M)) / M ^ 2) M := by
  have h0 : HasDerivAt (fun x => (1 - cos x) / x) (((0 - -sin M) * M - (1 - cos M) * 1) / M ^ 2) M :=
    ((hasDerivAt_const M (1 : ℝ)).sub (hasDerivAt_cos M)).div (hasDerivAt_id M) hM.ne'
  have h1 : HasDerivAt (fun x => (1 - cos x) / x) ((sin M * M - (1 - cos M)) / M ^ 2) M := by
    convert h0 using 1; ring
  apply h1.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hM] with x hx
  exact hh_eq x hx.ne'

lemma hasDerivAt_E (M : ℝ) (hM : 0 < M) : HasDerivAt E ((1 - cos M) / M ^ 2) M := by
  have : HasDerivAt E (sinc M - (sin M * M - (1 - cos M)) / M ^ 2) M :=
    (hasDerivAt_Si M).sub (hasDerivAt_hh M hM)
  convert this using 1
  rw [sinc_of_ne_zero hM.ne']
  field_simp
  ring

lemma one_sub_cos_ge (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t := by
  -- f t = 1 - cos t - t^2/2 + t^4/24 is monotone on [0, ∞)
  let f : ℝ → ℝ := fun t => 1 - cos t - t ^ 2 / 2 + t ^ 4 / 24
  have hf : ∀ x, HasDerivAt f (sin x - x + x ^ 3 / 6) x := by
    intro x
    have : HasDerivAt f (0 - -sin x - (2 : ℕ) * x ^ (2 - 1) / 2 + (4 : ℕ) * x ^ (4 - 1) / 24) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)
    convert this using 1; norm_num; ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).continuousOn
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      have := sin_ge_sub_cube (le_of_lt hx)
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [f, cos_zero] at this
  linarith

lemma E_zero : E 0 = 0 := by simp [E, Si, hh]

lemma E_pi_gt : 1 < E π := by
  let F : ℝ → ℝ := fun M => E M - (M / 2 - M ^ 3 / 72)
  have hF : ∀ M, 0 < M → HasDerivAt F ((1 - cos M) / M ^ 2 - (1 / 2 - M ^ 2 / 24)) M := by
    intro M hM
    have : HasDerivAt F ((1 - cos M) / M ^ 2 - (1 / 2 - (3 : ℕ) * M ^ (3 - 1) / 72)) M :=
      (hasDerivAt_E M hM).sub (((hasDerivAt_id M).div_const 2).sub
      ((hasDerivAt_pow 3 M).div_const 72))
    convert this using 1; norm_num; ring
  have hmono : MonotoneOn F (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (cont_E.sub (by fun_prop)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hF x hx.1).deriv]
      have h1 := one_sub_cos_ge x hx.1.le
      have hx2 : 0 < x ^ 2 := by have := hx.1; positivity
      rw [sub_nonneg, le_div_iff₀ hx2]
      nlinarith
  have := hmono (left_mem_Icc.2 pi_pos.le) (right_mem_Icc.2 pi_pos.le) pi_pos.le
  simp only [F, E_zero] at this
  have h3 := pi_gt_d2
  have h4 := pi_lt_d2
  have h5 : π ^ 3 < (3.15 : ℝ) ^ 3 := by gcongr
  norm_num at h5 this
  linarith

lemma E_mono : MonotoneOn E (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) cont_E.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_E x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_E x hx).deriv]
    have : cos x ≤ 1 := cos_le_one x
    have : 0 < x ^ 2 := pow_pos hx 2
    apply div_nonneg <;> linarith

lemma G_pos (M : ℝ) (hM : 0 < M) : 0 < G M := by
  rcases le_or_gt M π with h | h
  · -- strictly increasing on [0, π]
    have hG : ∀ x, HasDerivAt G (sinc x - cos x) x := fun x =>
      (hasDerivAt_Si x).sub (hasDerivAt_sin x)
    have hsm : StrictMonoOn G (Icc 0 π) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
      · exact (continuous_iff_continuousAt.2 fun x => (hG x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hG x).deriv, sinc_of_ne_zero hx.1.ne', sub_pos, lt_div_iff₀ hx.1]
        rcases lt_or_ge x (π / 2) with h2 | h2
        · have := lt_tan hx.1 h2
          have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], h2⟩
          rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
          linarith
        · have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
          have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [hx.2])
          nlinarith [hx.1]
    have := hsm (left_mem_Icc.2 pi_pos.le) ⟨hM.le, h⟩ hM
    simpa [G, Si] using this
  · have h1 := E_mono (mem_Ici.2 pi_pos.le) (mem_Ici.2 (by linarith)) h.le
    have h2 := E_pi_gt
    have h3 : 0 ≤ hh M := by
      rw [hh_eq M (by linarith)]
      apply div_nonneg _ (by linarith)
      linarith [cos_le_one M]
    have h4 := sin_le_one M
    simp only [G, E] at *
    linarith


lemma hasDerivAt_G (x : ℝ) : HasDerivAt G (sinc x - cos x) x :=
  (hasDerivAt_Si x).sub (hasDerivAt_sin x)

lemma cont_G : Continuous G :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_G x).continuousAt

lemma G_zero : G 0 = 0 := by simp [G, Si]

lemma hh_le (M : ℝ) : hh M ≤ 1 := by
  unfold hh
  have h1 := abs_sin_le_one (M / 2)
  have h2 := abs_sinc_le_one (M / 2)
  have : |sin (M / 2) * sinc (M / 2)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (sin (M / 2)), abs_nonneg (sinc (M / 2))]
  exact (abs_le.1 this).2

lemma E_le (M : ℝ) (hM : 0 ≤ M) : E M ≤ 5 / 2 := by
  have hE1 : E 1 ≤ 1 / 2 := by
    let F : ℝ → ℝ := fun M => M / 2 - E M
    have hF : ∀ M, 0 < M → HasDerivAt F (1 / 2 - (1 - cos M) / M ^ 2) M := by
      intro M hM
      exact ((hasDerivAt_id M).div_const 2).sub (hasDerivAt_E M hM)
    have hmono : MonotoneOn F (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((continuous_id.div_const 2).sub cont_E).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF x hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF x hx.1).deriv]
        have h1 := one_sub_sq_div_two_le_cos (x := x)
        have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
        rw [sub_nonneg, div_le_iff₀ hx2]
        linarith
    have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [F, E_zero] at this
    linarith
  rcases le_or_gt M 1 with h | h
  · have := E_mono (mem_Ici.2 hM) (mem_Ici.2 zero_le_one) h
    linarith
  · let F : ℝ → ℝ := fun M => E M + 2 / M
    have hF : ∀ M, 0 < M → HasDerivAt F ((1 - cos M) / M ^ 2 + (-(2 * 1) / M ^ 2)) M := by
      intro M hM
      have : HasDerivAt F ((1 - cos M) / M ^ 2 + ((0 * id M - 2 * 1) / (id M) ^ 2)) M :=
        (hasDerivAt_E M hM).add ((hasDerivAt_const M (2 : ℝ)).div (hasDerivAt_id M) hM.ne')
      convert this using 1; simp
    have hanti : AntitoneOn F (Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · intro x hx
        exact (hF x (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hF x (by linarith [mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := by linarith [mem_Ioi.1 hx]
        rw [(hF x hx0).deriv]
        have hx2 : 0 < x ^ 2 := pow_pos hx0 2
        have : (1 - cos x) / x ^ 2 ≤ 2 / x ^ 2 := by
          apply div_le_div_of_nonneg_right _ hx2.le
          linarith [neg_one_le_cos x]
        have e : -(2 * 1) / x ^ 2 = -(2 / x ^ 2) := by ring
        linarith
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h.le
    simp only [F] at this
    have : 0 < 2 / M := by positivity
    linarith

lemma G_le (M : ℝ) (hM : 0 ≤ M) : G M ≤ 5 := by
  have h1 := E_le M hM
  have h2 := hh_le M
  have h3 := neg_one_le_sin M
  simp only [G, E] at *
  linarith

-- the weight
noncomputable def D (β α k : ℝ) : ℝ := (1 + β * k ^ α) ^ (2 / (1 - α))

lemma base_ge (β α k : ℝ) (hβ : 0 < β) (hk : 0 ≤ k) : 1 ≤ 1 + β * k ^ α := by
  have := Real.rpow_nonneg hk α
  nlinarith

lemma D_pos (β α k : ℝ) (hβ : 0 < β) (hk : 0 ≤ k) : 0 < D β α k :=
  Real.rpow_pos_of_pos (by linarith [base_ge β α k hβ hk]) _

lemma D_cont (β α : ℝ) (hβ : 0 < β) (hα : 0 < α) : ContinuousOn (D β α) (Ici 0) := by
  intro k hk
  apply ContinuousAt.continuousWithinAt
  unfold D
  apply ContinuousAt.rpow_const
  · exact continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inr hα.le)))
  · left; linarith [base_ge β α k hβ hk]

noncomputable def D' (β α k : ℝ) : ℝ :=
  β * (α * k ^ (α - 1)) * (2 / (1 - α)) * (1 + β * k ^ α) ^ (2 / (1 - α) - 1)

lemma D_deriv (β α k : ℝ) (hβ : 0 < β) (hk : 0 < k) :
    HasDerivAt (D β α) (D' β α k) k := by
  have h1 : HasDerivAt (fun k => 1 + β * k ^ α) (β * (α * k ^ (α - 1))) k := by
    have := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).const_mul β).const_add 1
    simpa using this
  exact h1.rpow_const (Or.inl (by linarith [base_ge β α k hβ hk.le]))

lemma D'_pos (β α k : ℝ) (hβ : 0 < β) (hα : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    0 < D' β α k := by
  unfold D'
  have : 0 < 1 - α := by linarith
  have h1 : 0 < k ^ (α - 1) := Real.rpow_pos_of_pos hk _
  have h2 : 0 < (1 + β * k ^ α) ^ (2 / (1 - α) - 1) :=
    Real.rpow_pos_of_pos (by linarith [base_ge β α k hβ hk.le]) _
  positivity

lemma D_tendsto (β α : ℝ) (hβ : 0 < β) (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (D β α) atTop atTop := by
  have h1 : Tendsto (fun k : ℝ => 1 + β * k ^ α) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_rpow_atTop hα).const_mul_atTop hβ)
  exact (tendsto_rpow_atTop (div_pos two_pos (by linarith))).comp h1


noncomputable def Φ (r m : ℝ) : ℝ := 2 / r ^ 2 * G (m * r)
noncomputable def ψ (r m : ℝ) : ℝ := 2 / r * (sinc (m * r) - cos (m * r))

lemma hasDerivAt_Φ (r m : ℝ) (hr : 0 < r) : HasDerivAt (Φ r) (ψ r m) m := by
  have h : HasDerivAt (fun m => 2 / r ^ 2 * G (m * r))
      (2 / r ^ 2 * ((sinc (m * r) - cos (m * r)) * (1 * r))) m :=
    ((hasDerivAt_G (m * r)).comp m ((hasDerivAt_id m).mul_const r)).const_mul (2 / r ^ 2)
  unfold Φ ψ
  convert h using 1
  field_simp

lemma cont_Φ (r : ℝ) (hr : 0 < r) : Continuous (Φ r) :=
  continuous_iff_continuousAt.2 fun m => (hasDerivAt_Φ r m hr).continuousAt

lemma cont_ψ (r : ℝ) : Continuous (ψ r) := by
  unfold ψ
  exact continuous_const.mul ((continuous_sinc.comp (continuous_id.mul continuous_const)).sub
    (continuous_cos.comp (continuous_id.mul continuous_const)))

lemma inner_eq (r β α k : ℝ) (hr : 0 < r) (hβ : 0 < β) (hk : 0 ≤ k) :
    ∫ τ in (-1 : ℝ)..1, τ * (k * sin (k * r * τ) / D β α k) = (D β α k)⁻¹ * ψ r k := by
  rcases hk.eq_or_lt with h | h
  · subst h; simp [ψ]
  · set a := k * r with ha
    have ha0 : 0 < a := by positivity
    have hD := D_pos β α k hβ hk
    have hA : ∀ τ ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun τ => (sin (a * τ) - a * τ * cos (a * τ)) / a ^ 2)
        (τ * sin (a * τ)) τ := by
      intro τ _
      have h1 := (hasDerivAt_sin (a * τ)).comp τ ((hasDerivAt_id τ).const_mul a)
      have h2 := (((hasDerivAt_id τ).const_mul a).mul
        ((hasDerivAt_cos (a * τ)).comp τ ((hasDerivAt_id τ).const_mul a)))
      have h3 : HasDerivAt (fun τ => (sin (a * τ) - a * τ * cos (a * τ)) / a ^ 2)
          ((cos (a * τ) * (a * 1) - (a * 1 * cos (a * τ) + a * τ * (-sin (a * τ) * (a * 1))))
            / a ^ 2) τ := (h1.sub h2).div_const (a ^ 2)
      convert h3 using 1
      field_simp; ring
    have e : (fun τ => τ * (k * sin (k * r * τ) / D β α k)) =
        fun τ => (k / D β α k) * (τ * sin (a * τ)) := by
      funext τ; rw [ha]; ring
    rw [e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hA
        ((continuous_id.mul (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    unfold ψ
    rw [← ha, sinc_of_ne_zero ha0.ne']
    simp only [mul_one, mul_neg, sin_neg, cos_neg]
    rw [ha]
    field_simp
    ring


lemma fubini (r β α R : ℝ) (hr : 0 < r) (hβ : 0 < β) (hα : 0 < α) (hR : 0 ≤ R) :
    ∫ τ in (-1 : ℝ)..1, τ * ∫ k in (0 : ℝ)..R, k * sin (k * r * τ) / D β α k =
      ∫ k in (0 : ℝ)..R, (D β α k)⁻¹ * ψ r k := by
  simp_rw [← intervalIntegral.integral_const_mul]
  have e1 : ∀ k ∈ Ioc (0 : ℝ) R, (D β α k)⁻¹ * ψ r k =
      ∫ τ in Ioc (-1 : ℝ) 1, τ * (k * sin (k * r * τ) / D β α k) := by
    intro k hk
    rw [← inner_eq r β α k hr hβ hk.1.le, intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le hR,
    setIntegral_congr_fun measurableSet_Ioc e1]
  simp_rw [intervalIntegral.integral_of_le hR]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : ContinuousOn (Function.uncurry fun τ k => τ * (k * sin (k * r * τ) / D β α k))
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 R) := by
    have hD : ContinuousOn (fun p : ℝ × ℝ => D β α p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 R) :=
      (D_cont β α hβ hα).comp continuousOn_snd (fun p hp => mem_Ici.2 (mem_prod.1 hp).2.1)
    apply ContinuousOn.mul continuousOn_fst
    apply ContinuousOn.div _ hD
    · intro p hp; exact (D_pos β α p.2 hβ (mem_prod.1 hp).2.1).ne'
    · fun_prop
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

noncomputable def U (β α k : ℝ) : ℝ := -(D' β α k) / (D β α k) ^ 2

lemma U_deriv (β α k : ℝ) (hβ : 0 < β) (hk : 0 < k) :
    HasDerivAt (fun k => (D β α k)⁻¹) (U β α k) k :=
  (D_deriv β α k hβ hk).inv (D_pos β α k hβ hk.le).ne'

lemma U_int (β α : ℝ) (hβ : 0 < β) (hα : 0 < α) (hα1 : α < 1) :
    IntegrableOn (U β α) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonpos (g := fun k => (D β α k)⁻¹) (l := 0)
  · exact ((D_cont β α hβ hα) 0 (mem_Ici.2 le_rfl)).inv₀ (D_pos β α 0 hβ le_rfl).ne'
  · intro x hx; exact U_deriv β α x hβ hx
  · intro x hx
    unfold U
    have := D'_pos β α x hβ hα hα1 hx
    have : 0 < (D β α x) ^ 2 := pow_pos (D_pos β α x hβ (le_of_lt hx)) 2
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  · exact (D_tendsto β α hβ hα hα1).inv_tendsto_atTop

lemma ibp (r β α R : ℝ) (hr : 0 < r) (hβ : 0 < β) (hα : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) :
    ∫ k in (0 : ℝ)..R, (D β α k)⁻¹ * ψ r k =
      (D β α R)⁻¹ * Φ r R - ∫ k in (0 : ℝ)..R, U β α k * Φ r k := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun k => (D β α k)⁻¹) (v := Φ r) (u' := U β α) (v' := ψ r) (a := 0) (b := R) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h]
    simp [Φ, G_zero]
  · have hcu : ContinuousOn (fun k => (D β α k)⁻¹) (Ici 0) :=
      (D_cont β α hβ hα).inv₀ (fun k hk => (D_pos β α k hβ hk).ne')
    exact hcu.mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)
  · exact (cont_Φ r hr).continuousOn
  · intro x hx
    rw [min_eq_left hR] at hx
    exact (U_deriv β α x hβ hx.1).hasDerivWithinAt
  · intro x hx
    exact (hasDerivAt_Φ r x hr).hasDerivWithinAt
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact (U_int β α hβ hα hα1).mono_set Ioc_subset_Ioi_self
  · exact (cont_ψ r).intervalIntegrable _ _

lemma Φ_bound (r m : ℝ) (hr : 0 < r) (hm : 0 ≤ m) : |Φ r m| ≤ 2 / r ^ 2 * 5 := by
  unfold Φ
  have h0 : 0 ≤ G (m * r) := by
    rcases hm.eq_or_lt with h | h
    · subst h; simp [G_zero]
    · exact (G_pos _ (by positivity)).le
  have h1 := G_le (m * r) (by positivity)
  rw [abs_of_nonneg (by positivity)]
  gcongr

end P142697

open P142697 MeasureTheory Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_142697.main := by
  intro r β α hr hβ hα hα1
  have hint : IntegrableOn (fun k => U β α k * Φ r k) (Ioi 0) := by
    exact (U_int β α hβ hα hα1).mul_bdd (c := 2 / r ^ 2 * 5)
      (cont_Φ r hr).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun k hk => by
        rw [Real.norm_eq_abs]; exact Φ_bound r k hr (le_of_lt hk))
  refine ⟨-∫ k in Ioi 0, U β α k * Φ r k, ?_, ?_⟩
  · have hpos : ∀ k : ℝ, 0 < k → 0 < -(U β α k * Φ r k) := by
      intro k hk
      have h1 : U β α k < 0 := by
        unfold U
        have := D'_pos β α k hβ hα hα1 hk
        have : 0 < (D β α k) ^ 2 := pow_pos (D_pos β α k hβ hk.le) 2
        apply div_neg_of_neg_of_pos <;> linarith
      have h2 : 0 < Φ r k := by
        unfold Φ
        have := G_pos (k * r) (by positivity)
        positivity
      nlinarith
    rw [← integral_neg]
    calc (0 : ℝ) < ∫ k in (1 : ℝ)..2, -(U β α k * Φ r k) := by
          apply intervalIntegral.intervalIntegral_pos_of_pos_on _ (fun x hx => hpos x (by linarith [hx.1])) one_lt_two
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two]
          exact hint.neg.mono_set (fun x hx => mem_Ioi.2 (by linarith [hx.1]))
      _ = ∫ k in Ioc (1 : ℝ) 2, -(U β α k * Φ r k) := intervalIntegral.integral_of_le one_le_two
      _ ≤ ∫ k in Ioi (0 : ℝ), -(U β α k * Φ r k) := by
          apply setIntegral_mono_set hint.neg
          · exact (ae_restrict_mem measurableSet_Ioi).mono fun k hk => (hpos k hk).le
          · exact (Eventually.of_forall fun x hx => mem_Ioi.2 (by linarith [hx.1]) :
              ∀ᶠ x in ae volume, x ∈ Ioc (1 : ℝ) 2 → x ∈ Ioi (0 : ℝ))
  · have h1 : Tendsto (fun R => (D β α R)⁻¹ * Φ r R) atTop (𝓝 0) := by
      have hD := (D_tendsto β α hβ hα hα1).inv_tendsto_atTop
      have h2 : Tendsto (fun R => (D β α R)⁻¹ * (2 / r ^ 2 * 5)) atTop (𝓝 0) := by
        simpa using hD.mul_const (2 / r ^ 2 * 5)
      apply squeeze_zero_norm' _ h2
      filter_upwards [eventually_ge_atTop 0] with R hR
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (D_pos β α R hβ hR))]
      exact mul_le_mul_of_nonneg_left (Φ_bound r R hr hR) (inv_pos.2 (D_pos β α R hβ hR)).le
    have h2 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have h3 := h1.sub h2
    rw [zero_sub] at h3
    apply h3.congr'
    filter_upwards [eventually_ge_atTop 0] with R hR
    have := fubini r β α R hr hβ hα hR
    unfold D at this
    rw [this]
    exact (ibp r β α R hr hβ hα hα1 hR).symm

