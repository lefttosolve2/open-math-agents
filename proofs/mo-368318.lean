import OMAStatements.S_mo_368318

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.P_mo_368318

private lemma part1 :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
      AEStronglyMeasurable w μ →
      (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
      ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
        Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
        Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
          (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  intro X _ μ w hw ⟨C, hC⟩ u v u₀ v₀ hu hv
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set M : ℝ := max C 0
  have hM : ∀ᵐ x ∂μ, ‖w x‖ ≤ M := hC.mono fun x hx => le_trans hx (le_max_left _ _)
  have hw_top : MemLp w ⊤ μ := memLp_top_of_bound hw M hM
  -- For any f, g ∈ L²(μ), (w * f) ∈ L²(μ) with ‖w * f‖₂ ≤ M * ‖f‖₂!
  have hwf_lp : ∀ f : Lp ℝ 2 μ, MemLp (fun x => w x * f x) 2 μ := fun f =>
    MemLp.mono ((Lp.memLp f).const_mul M) (hw.mul (Lp.aestronglyMeasurable f))
      (hM.mono fun x hx => by
        rw [Real.norm_eq_abs] at hx
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hint_prod : ∀ (a b : Lp ℝ 2 μ), Integrable (fun x => a x * w x * b x) μ := fun a b => by
    have h1 : Integrable (fun x => a x * (w x * b x)) μ :=
      (Lp.memLp a).integrable_mul (hwf_lp b)
    simpa [mul_assoc] using h1
  -- Show ‖∫ v_n w u_n - ∫ v_0 w u_0‖ ≤ M * ‖v_n - v_0‖ * ‖u_n‖ + M * ‖v_0‖ * ‖u_n - u_0‖ → 0
  rw [Metric.tendsto_atTop]
  have hu_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
    have hev : ∀ᶠ n in atTop, ‖u n‖ ≤ ‖u₀‖ + 1 := by
      have h1 := hu.norm
      rw [Metric.tendsto_atTop] at h1
      obtain ⟨N, hN⟩ := h1 1 zero_lt_one
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max (‖u₀‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k => ‖u k‖), le_trans (by positivity) (le_max_left _ _), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (fun k => ‖u k‖) (Finset.mem_range.mpr (by omega)))
        (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ := hu_bdd
  -- Use inner product in L²(μ) to avoid rewriting eLpNorm!
  -- Wait: for f, g : Lp ℝ 2 μ, ∫ f x * g x = inner ℝ f g, and ‖inner ℝ f g‖ ≤ ‖f‖ * ‖g‖!
  -- Better yet: bound directly using eLpNorm_mul_le or L2.inner_def!
  have hmul_bound : ∀ (a b : Lp ℝ 2 μ),
      ‖∫ x, a x * w x * b x ∂μ‖ ≤ M * ‖a‖ * ‖b‖ := by
    intro a b
    have hwa_lp : MemLp (fun x => a x * w x) 2 μ := by
      simpa [mul_comm] using hwf_lp a
    let aw : Lp ℝ 2 μ := hwa_lp.toLp (fun x => a x * w x)
    have hinner : ∫ x, a x * w x * b x ∂μ = inner ℝ aw b := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hwa_lp.coeFn_toLp] with x hx
      change a x * w x * b x = b x * aw x
      rw [hx]
      ring
    rw [hinner]
    have hcs : ‖inner ℝ aw b‖ ≤ ‖aw‖ * ‖b‖ := norm_inner_le_norm aw b
    have haw_norm : ‖aw‖ ≤ M * ‖a‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm aw 2 μ = eLpNorm (fun x => a x * w x) 2 μ :=
        eLpNorm_congr_ae hwa_lp.coeFn_toLp
      rw [h1]
      have h2 : eLpNorm (fun x => a x * w x) 2 μ ≤ eLpNorm (fun x => M * ‖a x‖) 2 μ := by
        apply eLpNorm_mono_ae
        filter_upwards [hM] with x hx
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0, abs_abs]
        calc |a x| * |w x| = |w x| * |a x| := mul_comm _ _
          _ ≤ M * |a x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have h3 : eLpNorm (fun x => M * ‖a x‖) 2 μ = ENNReal.ofReal M * eLpNorm a 2 μ := by
        change eLpNorm (M • fun x => ‖a x‖) 2 μ = ENNReal.ofReal M * eLpNorm a 2 μ
        rw [eLpNorm_const_smul, eLpNorm_norm]
        congr 1
        simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC0]
      have hle_enn : eLpNorm (fun x => a x * w x) 2 μ ≤ ENNReal.ofReal M * eLpNorm a 2 μ :=
        h2.trans_eq h3
      have hfin : ENNReal.ofReal M * eLpNorm a 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a)
      calc (eLpNorm (fun x => a x * w x) 2 μ).toReal
          ≤ (ENNReal.ofReal M * eLpNorm a 2 μ).toReal := ENNReal.toReal_mono hfin hle_enn
        _ = M * (eLpNorm a 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
    exact hcs.trans (mul_le_mul_of_nonneg_right haw_norm (norm_nonneg b))
  intro ε hε
  let K : ℝ := M * (B + ‖v₀‖) + 1
  have hKpos : 0 < K := by positivity
  rw [Metric.tendsto_atTop] at hu hv
  obtain ⟨N1, hN1⟩ := hu (ε / K) (div_pos hε hKpos)
  obtain ⟨N2, hN2⟩ := hv (ε / K) (div_pos hε hKpos)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hdu : ‖u n - u₀‖ < ε / K := by simpa [dist_eq_norm] using hN1 n hn1
  have hdv : ‖v n - v₀‖ < ε / K := by simpa [dist_eq_norm] using hN2 n hn2
  rw [Real.dist_eq]
  have hsplit : (∫ x, v n x * w x * u n x ∂μ) - (∫ x, v₀ x * w x * u₀ x ∂μ) =
      (∫ x, (v n - v₀) x * w x * u n x ∂μ) + (∫ x, v₀ x * w x * (u n - u₀) x ∂μ) := by
    rw [← integral_sub (hint_prod (v n) (u n)) (hint_prod v₀ u₀),
      ← integral_add (hint_prod (v n - v₀) (u n)) (hint_prod v₀ (u n - u₀))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v n) v₀, Lp.coeFn_sub (u n) u₀] with x hxv hxu
    simp only [hxv, hxu, Pi.sub_apply]
    ring
  rw [hsplit]
  calc |(∫ x, (v n - v₀) x * w x * u n x ∂μ) + (∫ x, v₀ x * w x * (u n - u₀) x ∂μ)|
      ≤ ‖∫ x, (v n - v₀) x * w x * u n x ∂μ‖ + ‖∫ x, v₀ x * w x * (u n - u₀) x ∂μ‖ := by
          rw [← Real.norm_eq_abs]; exact norm_add_le _ _
    _ ≤ M * ‖v n - v₀‖ * ‖u n‖ + M * ‖v₀‖ * ‖u n - u₀‖ :=
          add_le_add (hmul_bound (v n - v₀) (u n)) (hmul_bound v₀ (u n - u₀))
    _ ≤ M * (ε / K) * B + M * ‖v₀‖ * (ε / K) := by
          have h1 : M * ‖v n - v₀‖ * ‖u n‖ ≤ M * (ε / K) * B := by
            have h1a : M * ‖v n - v₀‖ ≤ M * (ε / K) :=
              mul_le_mul_of_nonneg_left (le_of_lt hdv) hC0
            calc M * ‖v n - v₀‖ * ‖u n‖
                ≤ M * (ε / K) * ‖u n‖ := mul_le_mul_of_nonneg_right h1a (norm_nonneg _)
              _ ≤ M * (ε / K) * B := mul_le_mul_of_nonneg_left (hB n) (by positivity)
          have h2 : M * ‖v₀‖ * ‖u n - u₀‖ ≤ M * ‖v₀‖ * (ε / K) :=
            mul_le_mul_of_nonneg_left (le_of_lt hdu) (by positivity)
          linarith
    _ = (M * (B + ‖v₀‖)) * (ε / K) := by ring
    _ < K * (ε / K) := by
          have hlt : M * (B + ‖v₀‖) < K := by dsimp only [K]; linarith
          exact mul_lt_mul_of_pos_right hlt (div_pos hε hKpos)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hKpos)

private lemma part2 :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  let u : ℕ → ℝ → ℝ := fun n x => Real.exp (-(n : ℝ) / 2) * Real.exp (-(x - (n : ℝ)) ^ 2)
  have hderiv : ∀ n x, deriv (u n) x =
      -2 * (x - (n : ℝ)) * Real.exp (-(n : ℝ) / 2) * Real.exp (-(x - (n : ℝ)) ^ 2) := by
    intro n x
    have h1 : HasDerivAt (fun t : ℝ => -(t - (n : ℝ)) ^ 2) (-2 * (x - (n : ℝ))) x := by
      have ha : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
      have hb : HasDerivAt (fun t : ℝ => (t - (n : ℝ)) ^ 2) ((2 : ℕ) * (x - (n : ℝ)) ^ (2 - 1) * 1) x :=
        ha.pow 2
      have hneg : HasDerivAt (fun t : ℝ => -((t - (n : ℝ)) ^ 2)) (-((2 : ℕ) * (x - (n : ℝ)) ^ (2 - 1) * 1)) x :=
        hb.neg
      have heq : -((2 : ℕ) * (x - (n : ℝ)) ^ (2 - 1) * 1) = -2 * (x - (n : ℝ)) := by norm_num
      rwa [heq] at hneg
    have h2 : HasDerivAt (u n)
        (Real.exp (-(n : ℝ) / 2) * (Real.exp (-(x - (n : ℝ)) ^ 2) * (-2 * (x - (n : ℝ))))) x :=
      (h1.exp).const_mul _
    rw [h2.deriv]
    ring
  have hgauss_base : Integrable (fun y : ℝ => Real.exp (-2 * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hgauss_sq : Integrable (fun y : ℝ => 4 * y ^ 2 * Real.exp (-2 * y ^ 2)) := by
    have h1 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-2 * y ^ 2)) := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 2)
    have hrew : (fun y : ℝ => 4 * y ^ 2 * Real.exp (-2 * y ^ 2)) =
        fun y => 4 * (y ^ 2 * Real.exp (-2 * y ^ 2)) := by ext y; ring
    rw [hrew]
    exact h1.const_mul 4
  have hgauss_exp : Integrable (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) := by
    have hrew : (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) =
        fun y => Real.exp (1 / 8) * Real.exp (-2 * (y - 1 / 4) ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (hgauss_base.comp_sub_right (1 / 4 : ℝ)).const_mul _
  have hu2_eq : ∀ n, (fun x => (u n x) ^ 2) =
      fun x => Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - (n : ℝ)) ^ 2) := by
    intro n; ext x; dsimp only [u]
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1 <;> congr 1 <;> ring
  have hdu2_eq : ∀ n, (fun x => (deriv (u n) x) ^ 2) =
      fun x => Real.exp (-(n : ℝ)) * (4 * (x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) := by
    intro n; ext x; rw [hderiv]
    have h1 : (Real.exp (-(n : ℝ) / 2)) ^ 2 = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (Real.exp (-(x - (n : ℝ)) ^ 2)) ^ 2 = Real.exp (-2 * (x - (n : ℝ)) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (-2 * (x - (n : ℝ)) * Real.exp (-(n : ℝ) / 2) * Real.exp (-(x - (n : ℝ)) ^ 2)) ^ 2
        = 4 * (x - (n : ℝ)) ^ 2 * (Real.exp (-(n : ℝ) / 2)) ^ 2 *
            (Real.exp (-(x - (n : ℝ)) ^ 2)) ^ 2 := by ring
      _ = Real.exp (-(n : ℝ)) * (4 * (x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) := by
          rw [h1, h2]; ring
  have hexp_eq : ∀ n, (fun x => Real.exp x * (u n x) ^ 2) =
      fun x => Real.exp ((x - (n : ℝ)) - 2 * (x - (n : ℝ)) ^ 2) := by
    intro n; ext x
    rw [show (u n x) ^ 2 = Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - (n : ℝ)) ^ 2) from
      congrFun (hu2_eq n) x]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hdecay : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [u]
    fun_prop
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · rw [hu2_eq n]; exact (hgauss_base.comp_sub_right (n : ℝ)).const_mul _
    · rw [hdu2_eq n]; exact (hgauss_sq.comp_sub_right (n : ℝ)).const_mul _
    · rw [hexp_eq n]; exact hgauss_exp.comp_sub_right (n : ℝ)
  · have hval : (fun n : ℕ => ∫ x, (u n x) ^ 2) =
        fun (n : ℕ) => Real.exp (-(n : ℝ)) * ∫ y : ℝ, Real.exp (-2 * y ^ 2) := by
      ext n
      rw [hu2_eq n, integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun y => Real.exp (-2 * y ^ 2)) (n : ℝ)]
    rw [hval]
    have h0 := hdecay.mul_const (∫ y : ℝ, Real.exp (-2 * y ^ 2))
    rwa [zero_mul] at h0
  · have hval : (fun n : ℕ => ∫ x, (deriv (u n) x) ^ 2) =
        fun (n : ℕ) => Real.exp (-(n : ℝ)) * ∫ y : ℝ, 4 * y ^ 2 * Real.exp (-2 * y ^ 2) := by
      ext n
      rw [hdu2_eq n, integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun y => 4 * y ^ 2 * Real.exp (-2 * y ^ 2)) (n : ℝ)]
    rw [hval]
    have h0 := hdecay.mul_const (∫ y : ℝ, 4 * y ^ 2 * Real.exp (-2 * y ^ 2))
    rwa [zero_mul] at h0
  · let c : ℝ := ∫ y : ℝ, Real.exp (y - 2 * y ^ 2)
    have hcpos : 0 < c := by
      dsimp only [c]
      exact integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
        (by fun_prop) hgauss_exp (fun y => le_of_lt (Real.exp_pos _)) (by simp)
    refine ⟨c, hcpos, fun n => ?_⟩
    have hintn : ∫ x, Real.exp x * (u n x) ^ 2 = c := by
      rw [hexp_eq n]
      exact MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun y => Real.exp (y - 2 * y ^ 2)) (n : ℝ)
    simp only [hintn, setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

theorem solution : (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
    AEStronglyMeasurable w μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
    ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ))) ∧
    (∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c) :=
  ⟨part1, part2⟩

end OMA.P_mo_368318

theorem OMA.solution : type_of% @OMA.S_mo_368318.main :=
  OMA.P_mo_368318.solution
