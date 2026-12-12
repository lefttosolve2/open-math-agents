import OMAStatements.S_mo_100119

-- Counterexample idea (m = n = 1): f(x, y) = x (1 - exp(-(1 + y^2) / x^2)) / (1 + y^2), f(0, y) = 0,
-- retaining the construction of @amtamaddon.

open Complex OMA.S_mo_100119

namespace OMA.P100119

noncomputable def B (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  (1 - expNegInvGlue ((p.1 0) ^ 2 / (1 + (p.2 0) ^ 2))) / (1 + (p.2 0) ^ 2)

noncomputable def fC (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ := p.1 0 * B p

lemma smoothB : ContDiff ℝ (⊤ : ℕ∞) B := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => 1 + (p.2 0) ^ 2) := by fun_prop
  have h3 := (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0) ^ 2) by fun_prop).div h2 fun p => by positivity
  exact (contDiff_const.sub (expNegInvGlue.contDiff.comp h3)).div h2 fun p => by positivity

lemma analytic (x : Fin 1 → ℝ) : IsGloballyAnalyticAtZero (fun y => fC (x, y)) := by
  by_cases ha : x 0 = 0
  · exact ⟨_, by simpa [fC, ha] using hasFPowerSeriesOnBall_const⟩
  let E : ℂ → ℂ := dslope (fun u : ℂ => -Complex.exp (-u)) 0
  have hE : Differentiable ℂ E := differentiableOn_univ.1 <|
    (differentiableOn_dslope (c := 0) Filter.univ_mem).2 (by fun_prop : Differentiable ℂ _).differentiableOn
  let Φ : ℂ → ℂ := fun z => E ((1 + z ^ 2) / (x 0 : ℂ) ^ 2) / (x 0 : ℂ)
  have hΦ : Differentiable ℂ Φ := (hE.comp (by fun_prop)).div_const _
  let u : (Fin 1 → ℝ) →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj 0)
  have hΦs := (hΦ.hasFPowerSeriesOnBall 0 (R := 1) one_pos).restrictScalars (𝕜 := ℝ)
  have hu0 : u 0 = 0 := map_zero u
  rw [← hu0] at hΦs
  have h2 := hΦs.compContinuousLinearMap (u := u)
  rw [ENNReal.top_div_of_ne_top enorm_ne_top] at h2
  have h3 := reCLM.comp_hasFPowerSeriesOnBall h2
  have O : (fun y : Fin 1 → ℝ => fC (x, y)) = reCLM ∘ (Φ ∘ u) := by
    funext y
    have hd : 1 + (y 0) ^ 2 ≠ 0 := by positivity
    have hw : ((1 + (y 0) ^ 2) / (x 0) ^ 2 : ℝ) ≠ 0 := by positivity
    have hw' : (((1 + (y 0) ^ 2) / (x 0) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
    have hM : ¬ (x 0) ^ 2 / (1 + (y 0) ^ 2) ≤ 0 := not_le.2 (by positivity)
    have hu : (1 + (u y) ^ 2) / (x 0 : ℂ) ^ 2 = (((1 + (y 0) ^ 2) / (x 0) ^ 2 : ℝ) : ℂ) := by simp [u]
    simp only [Function.comp_apply, Φ, hu, E, dslope_of_ne _ hw', slope, vsub_eq_sub, sub_zero,
      neg_zero, exp_zero, smul_eq_mul, reCLM_apply]
    norm_cast
    simp only [fC, B, expNegInvGlue, if_neg hM]
    rw [inv_div]
    field_simp; simp [Int.negSucc_eq]; ring
  rw [O]
  exact ⟨_, h3⟩

noncomputable def cf (n : ℕ) : ℝ := if Even n then (-1) ^ (n / 2) else 0

lemma partialX_zero (y : Fin 1 → ℝ) : partialX fC 0 0 y = 1 / (1 + (y 0) ^ 2) := by
  let A : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  have hA := A.hasFDerivAt (x := (0, y))
  have hB : DifferentiableAt ℝ B (0, y) := (smoothB.differentiable (by simp)).differentiableAt
  have hf : fC = (⇑A) * B := rfl
  rw [partialX, hf, (hA.mul hB.hasFDerivAt).fderiv]
  simp [A, B, expNegInvGlue.zero]

theorem main_disproof : ¬ (type_of% @OMA.S_mo_100119.main) := by
  intro h
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) := by fun_prop
  obtain ⟨p, hp⟩ := h 1 1 fC (hf1.mul smoothB) analytic 0 0
  let v : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hv0 : v 0 = 0 := map_zero v
  rw [← hv0] at hp
  have h2 := hp.compContinuousLinearMap (u := v)
  rw [ENNReal.top_div_of_ne_top enorm_ne_top] at h2
  have hG : (fun t : ℝ => partialX fC 0 0 (v t)) = fun t : ℝ => 1 / (1 + t ^ 2) := by
    funext t; simp [partialX_zero, v]
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ cf
  have hq : HasFPowerSeriesOnBall (fun t : ℝ => 1 / (1 + t ^ 2)) q 0 1 := by
    refine ⟨FormalMultilinearSeries.le_radius_of_bound q 1 (r := 1) fun n => ?_, one_pos, ?_⟩
    · rw [FormalMultilinearSeries.ofScalars_norm]
      simp [cf]; split_ifs <;> simp
    · intro y hy
      have hy0 : ‖y‖₊ < 1 := by simpa [Metric.eball, edist_zero_right, enorm_eq_nnnorm] using hy
      have hy1 : |y| < 1 := by rw [← Real.norm_eq_abs]; exact_mod_cast hy0
      have h1 : |-y ^ 2| < 1 := by rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg y) hy1 two_ne_zero
      have he : HasSum (fun k => cf (2 * k) * y ^ (2 * k)) (1 / (1 + y ^ 2)) := by
        have e1 : (fun k => cf (2 * k) * y ^ (2 * k)) = fun k => (-y ^ 2) ^ k := by
          funext k; simp [cf, pow_mul, ← mul_pow]
        have e2 : (1 / (1 + y ^ 2) : ℝ) = (1 - (-y ^ 2))⁻¹ := by rw [one_div, sub_neg_eq_add]
        rw [e1, e2]; exact hasSum_geometric_of_abs_lt_one h1
      have ho : HasSum (fun k => cf (2 * k + 1) * y ^ (2 * k + 1)) 0 := by
        have e : (fun k => cf (2 * k + 1) * y ^ (2 * k + 1)) = fun _ => (0 : ℝ) := by
          funext k; simp [cf]
        rw [e]; exact hasSum_zero
      have J : (fun n => q n fun _ => y) = fun n => cf n * y ^ n := by
        funext n; simp [q, mul_comm]
      rw [zero_add, J]
      simpa only [add_zero] using HasSum.even_add_odd (f := fun n => cf n * y ^ n) he ho
  have h2' : HasFPowerSeriesOnBall (fun t : ℝ => 1 / (1 + t ^ 2)) (p.compContinuousLinearMap v) 0 ⊤ := by
    simpa [Function.comp_def, hG] using h2
  have U := h2'.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
  have hs := (h2'.hasSum (y := 2) (by simp)).summable
  rw [U] at hs
  have ht := (show Summable (fun n => cf n * (2 : ℝ) ^ n) by
    have J : (fun n => q n fun _ => (2 : ℝ)) = fun n => cf n * (2 : ℝ) ^ n := by
      funext n; simp [q, mul_comm]
    rwa [← J]).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 one_pos
  have := hN (2 * N) (by omega)
  have hcf : cf (2 * N) = (-1) ^ N := by simp [cf]
  rw [Real.dist_eq, sub_zero, hcf, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity)] at this
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * N)]

end OMA.P100119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100119.main) := OMA.P100119.main_disproof
