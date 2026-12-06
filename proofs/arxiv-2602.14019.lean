import OMAStatements.S_arxiv_2602_14019

/-!
# Proof of arxiv-2602.14019

Proves Lemma `lem-Gronwall-1` of arXiv:2602.14019:
- Extend `f` continuously to `ℝ` via `s ↦ max s 0` so `F(s) = ∫₀ˢ g₀(r) dr` agrees with
  `∫₀ˢ f(r) / (1 + r)^(1/2 - μ) dr` for `s ≥ 0` and has derivative `g₀(s)` everywhere.
- Fixing `t > 0`, let `M = A + C * (1 + t)^D` and `W(s) = B / (μ + 1/2) * (1 + s)^(μ + 1/2)`.
  On `[0, t]`, `ψ(s) = (F(s) + M / B) * exp (-W(s))` has derivative
  `((f s - B * F s - M) / (1 + s)^(1/2 - μ)) * exp (-W(s)) ≤ 0`, so the Mean Value Theorem
  gives `ψ t ≤ ψ 0 ≤ M / B`, whence `f t ≤ M + B * F t ≤ exp (W t) * M`.
-/

namespace OMA.P_arxiv_2602_14019

private lemma hasDerivAt_weight {μ B s : ℝ} (hμ : μ + 1 / 2 ≠ 0) (hs : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => B / (μ + 1 / 2) * (1 + x) ^ (μ + 1 / 2))
      (B / (1 + s) ^ (1 / 2 - μ)) s := by
  have hbase : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
    simpa using (hasDerivAt_id s).const_add 1
  have hrpow : HasDerivAt (fun x : ℝ => (1 + x) ^ (μ + 1 / 2))
      (1 * (μ + 1 / 2) * (1 + s) ^ (μ + 1 / 2 - 1)) s :=
    hbase.rpow_const (Or.inl hs.ne')
  have hmul := hrpow.const_mul (B / (μ + 1 / 2))
  refine hmul.congr_deriv ?_
  have hpow : (1 + s) ^ (μ + 1 / 2 - 1) = ((1 + s) ^ (1 / 2 - μ))⁻¹ := by
    rw [← Real.rpow_neg hs.le]
    congr 1
    ring
  rw [hpow]
  have h2 : μ * 2 + 1 ≠ 0 := fun h => hμ (by linarith)
  field_simp [h2]

end OMA.P_arxiv_2602_14019

open OMA.P_arxiv_2602_14019 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ_half hA hB hC hD hf_cont hf_nonneg hbound t ht
  by_cases ht0 : t = 0
  · subst ht0
    have h0 := hbound 0 le_rfl
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, Real.one_rpow, mul_one] at h0 ⊢
    have hexp : 1 ≤ Real.exp (B / (μ + 1 / 2)) := by
      rw [Real.one_le_exp_iff]
      have hden : 0 < μ + 1 / 2 := by linarith
      positivity
    have hAC : 0 ≤ A + C := by positivity
    nlinarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let g₀ : ℝ → ℝ := fun s => f (max s 0) / (1 + max s 0) ^ (1 / 2 - μ)
  have hg₀_cont : Continuous g₀ := by
    have hf₀ : Continuous (fun s : ℝ => f (max s 0)) :=
      hf_cont.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    have hden_cont : Continuous (fun s : ℝ => (1 + max s 0) ^ (1 / 2 - μ)) := by
      refine Continuous.rpow_const ?_ (fun s => Or.inl ?_)
      · exact continuous_const.add (continuous_id.max continuous_const)
      · have : 0 ≤ max s 0 := le_max_right s 0; linarith
    refine hf₀.div hden_cont (fun s => ?_)
    have hpos : 0 < 1 + max s 0 := by have := le_max_right s 0; linarith
    exact (Real.rpow_pos_of_pos hpos _).ne'
  let F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, g₀ r
  have hF_eq : ∀ s : ℝ, 0 ≤ s →
      F s = ∫ r in (0 : ℝ)..s, f r / (1 + r) ^ (1 / 2 - μ) := by
    intro s hs
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr0 : 0 ≤ r := by
      rw [Set.uIcc_of_le hs] at hr
      exact hr.1
    simp [g₀, max_eq_left hr0]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (g₀ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hg₀_cont.intervalIntegrable 0 s)
      hg₀_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg₀_cont.continuousAt
  let M : ℝ := A + C * (1 + t) ^ D
  have hM_nonneg : 0 ≤ M := by positivity
  let W : ℝ → ℝ := fun s => B / (μ + 1 / 2) * (1 + s) ^ (μ + 1 / 2)
  let ψ : ℝ → ℝ := fun s => (F s + M / B) * Real.exp (-W s)
  have hW_deriv : ∀ s : ℝ, 0 < 1 + s →
      HasDerivAt W (B / (1 + s) ^ (1 / 2 - μ)) s := fun s hs =>
    hasDerivAt_weight (by linarith) hs
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · refine Continuous.continuousOn ?_
      exact (intervalIntegral.continuous_primitive (fun a b => hg₀_cont.intervalIntegrable a b) 0).add
        continuous_const
    · refine ContinuousOn.rexp (ContinuousOn.neg ?_)
      refine ContinuousOn.mul continuousOn_const ?_
      exact (continuousOn_const.add continuousOn_id).rpow_const
        (fun s hs => Or.inl (show (1 : ℝ) + s ≠ 0 by linarith [hs.1]))
  have hψ_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt ψ
        (((f s - B * F s - M) / (1 + s) ^ (1 / 2 - μ)) * Real.exp (-W s)) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have h1s : 0 < 1 + s := by linarith
    have hF' := hF_deriv s
    have hE' := ((hW_deriv s h1s).neg).exp
    have hprod := (hF'.add_const (M / B)).mul hE'
    refine hprod.congr_deriv ?_
    dsimp [g₀]
    rw [max_eq_left hs0]
    have hpow_ne : (1 + s) ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
    have hBne : B ≠ 0 := hB.ne'
    field_simp
    ring
  have hψ_le : ψ t ≤ ψ 0 := by
    by_contra! hlt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope ψ
        (fun s => ((f s - B * F s - M) / (1 + s) ^ (1 / 2 - μ)) * Real.exp (-W s))
        ht_pos hψ_cont hψ_deriv
    have hslope_pos : 0 < (ψ t - ψ 0) / (t - 0) := by
      have : 0 < ψ t - ψ 0 := sub_pos.mpr hlt
      positivity
    rw [← hc_eq] at hslope_pos
    have hc0 : 0 ≤ c := hc_mem.1.le
    have h1c : 0 < 1 + c := by linarith
    have hfc := hbound c hc0
    rw [← hF_eq c hc0] at hfc
    have hrpow_le : (1 + c) ^ D ≤ (1 + t) ^ D :=
      Real.rpow_le_rpow h1c.le (by linarith [hc_mem.2]) hD
    have hnum_le : f c - B * F c - M ≤ 0 := by
      dsimp [M]
      nlinarith
    have hden_pos : 0 < (1 + c) ^ (1 / 2 - μ) := Real.rpow_pos_of_pos h1c _
    have hexp_pos : 0 < Real.exp (-W c) := Real.exp_pos _
    have hderiv_nonpos :
        ((f c - B * F c - M) / (1 + c) ^ (1 / 2 - μ)) * Real.exp (-W c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le) hexp_pos.le
    linarith
  have hW0_nonneg : 0 ≤ W 0 := by
    dsimp [W]
    have hden : 0 < μ + 1 / 2 := by linarith
    simp only [add_zero, Real.one_rpow, mul_one]
    positivity
  have hψ0_le : ψ 0 ≤ M / B := by
    have hF0 : F 0 = 0 := by simp [F]
    have hexp0 : Real.exp (-W 0) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    dsimp [ψ]
    rw [hF0, zero_add]
    exact mul_le_of_le_one_right (div_nonneg hM_nonneg hB.le) hexp0
  have hFt_bound : (F t + M / B) * Real.exp (-W t) ≤ M / B := hψ_le.trans hψ0_le
  have hFt_mul : B * F t + M ≤ Real.exp (W t) * M := by
    have hexp_pos : 0 < Real.exp (W t) := Real.exp_pos _
    have h1 : F t + M / B ≤ Real.exp (W t) * (M / B) := by
      have := mul_le_mul_of_nonneg_left hFt_bound hexp_pos.le
      have hmul_exp : Real.exp (W t) * ((F t + M / B) * Real.exp (-W t)) = F t + M / B := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith [hmul_exp]
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    have hBne : B ≠ 0 := hB.ne'
    calc B * F t + M = B * (F t + M / B) := by field_simp
      _ ≤ B * (Real.exp (W t) * (M / B)) := h2
      _ = Real.exp (W t) * M := by field_simp
  have hft := hbound t ht
  rw [← hF_eq t ht] at hft
  dsimp [W, M] at hFt_mul
  linarith
