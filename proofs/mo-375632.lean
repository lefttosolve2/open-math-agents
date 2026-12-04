import OMAStatements.S_mo_375632
import Mathlib

namespace OMA.X_mo_375632
open Filter Set MeasureTheory
open scoped Topology
open OMA.S_mo_375632

theorem imb (n : ℕ) : imbalance n = -4 := by
  simp only [imbalance]; push_cast; ring

noncomputable def P (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, Real.exp (-(t^2))

theorem integ : Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
  have := integrable_exp_neg_mul_sq (b := 1) one_pos
  simpa using this

theorem G_eq (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioi x, Real.exp (-(t^2)) = Real.sqrt Real.pi / 2 - P x := by
  have h0 : ∫ t in Ioi (0:ℝ), Real.exp (-(t^2)) = Real.sqrt Real.pi / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  have hsplit : ∫ t in Ioi (0:ℝ), Real.exp (-(t^2)) =
      (∫ t in Ioc (0:ℝ) x, Real.exp (-(t^2))) + ∫ t in Ioi x, Real.exp (-(t^2)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      integ.integrableOn integ.integrableOn
  unfold P
  rw [intervalIntegral.integral_of_le hx]
  linarith

theorem P_le (x : ℝ) (hx : 0 ≤ x) : P x ≤ x := by
  unfold P
  have : ∫ t in (0:ℝ)..x, Real.exp (-(t^2)) ≤ ∫ t in (0:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on hx integ.intervalIntegrable (by simp)
    intro t _
    rw [Real.exp_le_one_iff]; nlinarith
  simpa using this

theorem P_ge (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (-(x^2)) ≤ P x := by
  unfold P
  have : ∫ t in (0:ℝ)..x, Real.exp (-(x^2)) ≤ ∫ t in (0:ℝ)..x, Real.exp (-(t^2)) := by
    apply intervalIntegral.integral_mono_on hx (by simp) integ.intervalIntegrable
    intro t ht
    rw [Real.exp_le_exp]; nlinarith [ht.1, ht.2]
  simpa using this

theorem P_cont : Continuous P := by
  unfold P
  exact intervalIntegral.continuous_primitive (fun a b => integ.intervalIntegrable) 0

theorem G_nonneg (x : ℝ) : 0 ≤ ∫ t in Ioi x, Real.exp (-(t^2)) :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)

theorem G_le (x : ℝ) : ∫ t in Ioi x, Real.exp (-(t^2)) ≤ Real.exp (1/4) * Real.exp (-x) := by
  rw [← integral_exp_neg_Ioi x, ← integral_const_mul]
  apply setIntegral_mono integ.integrableOn ((integrableOn_exp_neg_Ioi x).const_mul _)
  intro t
  simp only
  rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg (t - 1/2)]

theorem erfc_eq (x : ℝ) (hx : 0 ≤ x) : erfc x = 1 - 2 / Real.sqrt Real.pi * P x := by
  unfold erfc
  rw [G_eq x hx]
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  unfold erfc
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact mul_nonneg (by positivity) (G_nonneg x)

theorem erfc_le (x : ℝ) : erfc x ≤ 2 / Real.sqrt Real.pi * Real.exp (1/4) * Real.exp (-x) := by
  unfold erfc
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (G_le x) (by positivity)

theorem one_lt_sqrt_pi : 1 < Real.sqrt Real.pi := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])

/-- lower bound on [0, 1/2] -/
theorem erfc_ge (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) : 1 - 1 / Real.sqrt Real.pi ≤ erfc x := by
  rw [erfc_eq x hx]
  have h1 := P_le x hx
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 2 / Real.sqrt Real.pi * P x ≤ 2 / Real.sqrt Real.pi * (1/2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : 2 / Real.sqrt Real.pi * (1/2) = 1 / Real.sqrt Real.pi := by ring
  linarith


theorem summ (β : ℝ) (hβ : 0 < β) : Summable (fun n : ℕ =>
      (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β)) := by
  set r := Real.exp (-Real.sqrt β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.sqrt_pos.mpr hβ; linarith
  set K := 4 * (2 / Real.sqrt Real.pi * Real.exp (1/4))
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left K) ?_
  intro n
  rw [imb, Real.norm_eq_abs, abs_mul, erfc_nonneg _ |> abs_of_nonneg]
  have h1 := erfc_le ((n+1 : ℝ) * Real.sqrt β)
  have h2 : Real.exp (-((n+1 : ℝ) * Real.sqrt β)) ≤ r ^ n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := Real.sqrt_nonneg β
    nlinarith
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h3 : 0 ≤ 2 / Real.sqrt Real.pi * Real.exp (1/4) := by positivity
  simp only [Int.cast_neg, Int.cast_ofNat, abs_neg, K]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc 4 * erfc ((n+1 : ℝ) * Real.sqrt β)
      ≤ 4 * (2 / Real.sqrt Real.pi * Real.exp (1/4) * Real.exp (-((n+1 : ℝ) * Real.sqrt β))) := by linarith
    _ ≤ 4 * (2 / Real.sqrt Real.pi * Real.exp (1/4)) * r ^ n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem cutoff_atBot : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
  rw [tendsto_atBot]
  intro b
  set c0 := 1 - 1 / Real.sqrt Real.pi
  have hc0 : 0 < c0 := by
    have := one_lt_sqrt_pi
    simp only [c0]; rw [sub_pos, div_lt_one (by linarith)]; exact this
  obtain ⟨N, hN⟩ := exists_nat_gt (-b / (4 * c0))
  have hev1 : ∀ᶠ β in 𝓝[>] (0:ℝ), Real.sqrt β < 1 / (2 * (N + 1)) := by
    apply nhdsWithin_le_nhds
    have := (Real.continuous_sqrt.tendsto 0)
    rw [Real.sqrt_zero] at this
    exact this.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hev1, self_mem_nhdsWithin] with β hβ hβpos
  have hβpos' : (0:ℝ) < β := hβpos
  have hs := summ β hβpos'
  unfold cutoff
  have hterm : ∀ n : ℕ, (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β) =
      -4 * erfc ((n+1 : ℝ) * Real.sqrt β) := by intro n; rw [imb]; norm_num
  simp_rw [hterm] at hs ⊢
  rw [tsum_mul_left]
  have hs' : Summable (fun n : ℕ => erfc ((n+1 : ℝ) * Real.sqrt β)) := by
    have := hs.mul_left (-1/4); refine this.congr (fun n => ?_); ring
  have hsum : ∑ n ∈ Finset.range N, erfc ((n+1 : ℝ) * Real.sqrt β) ≤
      ∑' n : ℕ, erfc ((n+1 : ℝ) * Real.sqrt β) :=
    hs'.sum_le_tsum _ (fun n _ => erfc_nonneg _)
  have hlow : ∑ n ∈ Finset.range N, erfc ((n+1 : ℝ) * Real.sqrt β) ≥ N * c0 := by
    have : ∀ n ∈ Finset.range N, c0 ≤ erfc ((n+1 : ℝ) * Real.sqrt β) := by
      intro n hn
      have hn' : (n:ℝ) + 1 ≤ N := by
        have := Finset.mem_range.mp hn; exact_mod_cast this
      have hsq := Real.sqrt_nonneg β
      apply erfc_ge _ (by positivity)
      have : ((n:ℝ)+1) * Real.sqrt β ≤ (N + 1) * (1 / (2 * (N+1))) := by
        apply mul_le_mul (by linarith) hβ.le hsq (by positivity)
      have h2 : ((N:ℝ) + 1) * (1 / (2 * (N+1))) = 1/2 := by field_simp
      linarith
    have := Finset.card_nsmul_le_sum _ _ c0 this
    simpa using this
  have hN' : -b < N * (4 * c0) := by
    rwa [div_lt_iff₀ (by positivity)] at hN
  nlinarith

theorem not_analytic_cutoff : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] cutoff := by
  rintro ⟨f, hf, hfe⟩
  have h1 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[>] (0:ℝ)) atBot := cutoff_atBot.congr' hfe.symm
  exact not_tendsto_nhds_of_tendsto_atBot h2 _ h1

theorem erfc_sqrt_eq : (fun β => erfc (Real.sqrt β)) =ᶠ[𝓝[>] (0:ℝ)]
    fun β => 1 - 2 / Real.sqrt Real.pi * P (Real.sqrt β) := by
  filter_upwards with β
  exact erfc_eq _ (Real.sqrt_nonneg β)

theorem erfc_sqrt_lim : Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine Tendsto.congr' erfc_sqrt_eq.symm ?_
  have hc : Continuous (fun β => 1 - 2 / Real.sqrt Real.pi * P (Real.sqrt β)) := by
    have := P_cont; fun_prop
  have := hc.tendsto 0
  simp only [Real.sqrt_zero] at this
  have hP0 : P 0 = 0 := by simp [P]
  rw [hP0, mul_zero, sub_zero] at this
  exact this.mono_left nhdsWithin_le_nhds


theorem not_analytic_erfc : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧
    f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β) := by
  rintro ⟨f, hf, hfe⟩
  have hD := hf.differentiableAt.hasDerivAt
  have h1 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := erfc_sqrt_lim.congr' hfe.symm
  have hf0 : f 0 = 1 := tendsto_nhds_unique h1 h2
  have hs' : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hD).mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set K := 2 / Real.sqrt Real.pi * Real.exp (-1)
  have hKpos : 0 < K := by positivity
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0); rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact Real.sqrt_pos.mpr hβ
  have hinv : Tendsto (fun β => (Real.sqrt β)⁻¹) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt
  have hK : Tendsto (fun β => -K * (Real.sqrt β)⁻¹) (𝓝[>] (0:ℝ)) atBot :=
    hinv.const_mul_atTop_of_neg (by linarith)
  have hlt1 : ∀ᶠ β in 𝓝[>] (0:ℝ), β < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  have hle : ∀ᶠ β in 𝓝[>] (0:ℝ), slope f 0 β ≤ -K * (Real.sqrt β)⁻¹ := by
    filter_upwards [hfe, self_mem_nhdsWithin, hlt1] with β hβe hβ hβ1
    have hβ' : (0:ℝ) < β := hβ
    rw [slope_def_field, hβe, hf0, sub_zero, erfc_eq _ (Real.sqrt_nonneg _)]
    set s := Real.sqrt β with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hβ'
    have hβs : β = s^2 := (Real.sq_sqrt hβ'.le).symm
    have hP := P_ge s hs0.le
    have he : Real.exp (-1) ≤ Real.exp (-(s^2)) := by
      rw [Real.exp_le_exp]; nlinarith
    have hP2 : s * Real.exp (-1) ≤ P s := le_trans (mul_le_mul_of_nonneg_left he hs0.le) hP
    rw [hβs]
    simp only [K]
    rw [div_le_iff₀ (by positivity)]
    have e1 : -(2 / Real.sqrt Real.pi * Real.exp (-1)) * s⁻¹ * s ^ 2 = -(2 / Real.sqrt Real.pi) * (s * Real.exp (-1)) := by
      field_simp
    rw [e1]
    have : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
    nlinarith
  have hbot : Tendsto (slope f 0) (𝓝[>] (0:ℝ)) atBot := tendsto_atBot_mono' _ hle hK
  exact not_tendsto_nhds_of_tendsto_atBot hbot _ hs'

end OMA.X_mo_375632

open OMA.X_mo_375632 OMA.S_mo_375632 in
theorem OMA.solution : type_of% @OMA.S_mo_375632.main := by
  refine ⟨⟨?_, ?_, ?_, fun β hβ => summ β hβ, cutoff_atBot, not_analytic_cutoff⟩,
    erfc_sqrt_lim, not_analytic_erfc⟩
  · intro s hs
    unfold continuedEta
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith), ← tsum_mul_left]
    congr 1; funext n
    rw [imb]; push_cast; ring
  · unfold continuedEta
    have : AnalyticAt ℂ riemannZeta 0 :=
      DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
        (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
        (isOpen_ne.mem_nhds (by norm_num))
    exact analyticAt_const.mul this
  · simp [continuedEta, riemannZeta_zero]; norm_num
