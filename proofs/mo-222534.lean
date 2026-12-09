import OMAStatements.S_mo_222534

-- Problem: Trace space of $\{ t^su \in L^2(0,\infty;X) \mid t^su_t \in L^2(0,\infty;Y)\}$ for $s \in (-\frac 12, \frac 12)$
-- Upstream: formal-conjectures statements/mo-222534.lean:0 (declaration OMA.S_mo_222534.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.Mo222534Proof

open OMA.S_mo_222534

private lemma lintegral_rpow_Ioc {p R : ℝ} (hp : -1 < p) (hR : 0 < R) :
    ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ p) =
      ENNReal.ofReal (R ^ (p + 1) / (p + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 R) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun t : ℝ => t ^ p :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg (le_of_lt ht.1) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← intervalIntegral.integral_of_le (le_of_lt hR),
      integral_rpow (Or.inl hp)]
  rw [Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) = ENNReal.ofReal α⁻¹ := by
  have hneg : -α < 0 := by linarith
  have hint := integrableOn_exp_mul_Ioi hneg 0
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t : ℝ => Real.exp (-α * t) :=
    Eventually.of_forall fun t => le_of_lt (Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_mul_Ioi hneg 0]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

private lemma one_add_rpow_le_two_mul {lam p : ℝ} (hlam : 0 ≤ lam) (hp : 0 < p) :
    1 + lam ^ p ≤ 2 * (1 + lam) ^ p := by
  have h1 : (1 : ℝ) ≤ (1 + lam) ^ p := by
    calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
      _ ≤ (1 + lam) ^ p := Real.rpow_le_rpow (by norm_num) (by linarith) (le_of_lt hp)
  have h2 : lam ^ p ≤ (1 + lam) ^ p :=
    Real.rpow_le_rpow hlam (by linarith) (le_of_lt hp)
  linarith

private lemma one_add_rpow_upper {lam p : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p < 2) :
    (1 + lam) ^ p ≤ 4 * (1 + lam ^ p) := by
  have hm : 0 ≤ max (1 : ℝ) lam := le_max_of_le_left (by norm_num)
  have hsum : 1 + lam ≤ 2 * max 1 lam := by
    rcases le_total 1 lam with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2p : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hp2)
      _ = 4 := by norm_num
  have hmax : (max (1 : ℝ) lam) ^ p ≤ 1 + lam ^ p := by
    rcases le_total 1 lam with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg hlam p]
  calc (1 + lam) ^ p ≤ (2 * max 1 lam) ^ p :=
        Real.rpow_le_rpow (by linarith) hsum (le_of_lt hp0)
    _ = (2 : ℝ) ^ p * (max 1 lam) ^ p := Real.mul_rpow (by norm_num) hm
    _ ≤ 4 * (1 + lam ^ p) := by
        have hmp : 0 ≤ (max (1 : ℝ) lam) ^ p := Real.rpow_nonneg hm p
        nlinarith

private lemma cauchy_schwarz_rpow {s t ev : ℝ} (hs : s < 1 / 2) (ht : 0 < t) (hev : 0 ≤ ev)
    (g' : ℝ → ℂ) (hg' : Measurable g') (hint : IntervalIntegrable g' volume 0 t)
    (hIv : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2) = ENNReal.ofReal ev) :
    (∫ r in (0 : ℝ)..t, ‖g' r‖) ^ 2 ≤ (t ^ (1 - 2 * s) / (1 - 2 * s)) * ev := by
  set I : ℝ := ∫ r in (0 : ℝ)..t, ‖g' r‖
  set A : ℝ := t ^ (1 - 2 * s) / (1 - 2 * s)
  have h12s : 0 < 1 - 2 * s := by linarith
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos ht _) h12s
  have hI_nonneg : 0 ≤ I := by
    change 0 ≤ ∫ r in (0 : ℝ)..t, ‖g' r‖
    rw [intervalIntegral.integral_of_le (le_of_lt ht)]
    exact setIntegral_nonneg measurableSet_Ioc fun r _ => norm_nonneg _
  have hI_ofReal : ENNReal.ofReal I = ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ‖g' r‖ := by
    change ENNReal.ofReal (∫ r in (0 : ℝ)..t, ‖g' r‖) = _
    rw [intervalIntegral.integral_of_le (le_of_lt ht)]
    exact ofReal_integral_eq_lintegral_ofReal hint.norm.1
      (Eventually.of_forall fun r => norm_nonneg _)
  have hAMGM : ∀ γ : ℝ, 0 < γ → I ≤ (γ / 2) * A + (2 * γ)⁻¹ * ev := by
    intro γ hγ
    have hpt : ∀ r ∈ Ioc (0 : ℝ) t,
        ENNReal.ofReal ‖g' r‖ ≤
          ENNReal.ofReal (γ / 2) * ENNReal.ofReal (r ^ (-2 * s)) +
          ENNReal.ofReal (2 * γ)⁻¹ * ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hsq : 0 ≤ (γ * r ^ (-s) - r ^ s * ‖g' r‖) ^ 2 := sq_nonneg _
      have hmul : r ^ (-s) * r ^ s = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      have hsq1 : (r ^ (-s)) ^ 2 = r ^ (-2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr0)]; congr 1; ring
      have hsq2 : (r ^ s) ^ 2 = r ^ (2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr0)]; congr 1; ring
      have hreal : ‖g' r‖ ≤ (γ / 2) * r ^ (-2 * s) + (2 * γ)⁻¹ * (r ^ (2 * s) * ‖g' r‖ ^ 2) := by
        have h1 : 2 * γ * ‖g' r‖ ≤ γ ^ 2 * r ^ (-2 * s) + r ^ (2 * s) * ‖g' r‖ ^ 2 := by
          have hexp : (γ * r ^ (-s) - r ^ s * ‖g' r‖) ^ 2 =
              γ ^ 2 * (r ^ (-s)) ^ 2 - 2 * γ * (r ^ (-s) * r ^ s) * ‖g' r‖ +
              (r ^ s) ^ 2 * ‖g' r‖ ^ 2 := by ring
          rw [hexp, hmul, hsq1, hsq2] at hsq
          linarith
        have h2γ : (0 : ℝ) < 2 * γ := by linarith
        calc ‖g' r‖ = (2 * γ * ‖g' r‖) / (2 * γ) := by field_simp
          _ ≤ (γ ^ 2 * r ^ (-2 * s) + r ^ (2 * s) * ‖g' r‖ ^ 2) / (2 * γ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt h2γ)
          _ = (γ / 2) * r ^ (-2 * s) + (2 * γ)⁻¹ * (r ^ (2 * s) * ‖g' r‖ ^ 2) := by
              field_simp
      calc ENNReal.ofReal ‖g' r‖
          ≤ ENNReal.ofReal ((γ / 2) * r ^ (-2 * s) + (2 * γ)⁻¹ * (r ^ (2 * s) * ‖g' r‖ ^ 2)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((γ / 2) * r ^ (-2 * s)) +
            ENNReal.ofReal ((2 * γ)⁻¹ * (r ^ (2 * s) * ‖g' r‖ ^ 2)) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = ENNReal.ofReal (γ / 2) * ENNReal.ofReal (r ^ (-2 * s)) +
            ENNReal.ofReal (2 * γ)⁻¹ * ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (show 0 ≤ γ / 2 by positivity),
                ENNReal.ofReal_mul (show 0 ≤ (2 * γ)⁻¹ by positivity)]
    have hmeas1 : Measurable fun r : ℝ =>
        ENNReal.ofReal (γ / 2) * ENNReal.ofReal (r ^ (-2 * s)) :=
      (measurable_const.mul ((measurable_id.pow_const _).ennreal_ofReal))
    have hle : ENNReal.ofReal I ≤
        ENNReal.ofReal ((γ / 2) * A + (2 * γ)⁻¹ * ev) := by
      rw [hI_ofReal]
      calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ‖g' r‖
          ≤ ∫⁻ r in Ioc (0 : ℝ) t,
              (ENNReal.ofReal (γ / 2) * ENNReal.ofReal (r ^ (-2 * s)) +
               ENNReal.ofReal (2 * γ)⁻¹ * ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2)) :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
        _ = ENNReal.ofReal (γ / 2) * (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (r ^ (-2 * s))) +
            ENNReal.ofReal (2 * γ)⁻¹ *
              (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2)) := by
            rw [lintegral_add_left hmeas1, lintegral_const_mul _ (by fun_prop),
                lintegral_const_mul _ (by fun_prop)]
        _ ≤ ENNReal.ofReal (γ / 2) * ENNReal.ofReal A +
            ENNReal.ofReal (2 * γ)⁻¹ * ENNReal.ofReal ev := by
            have h1 : ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (r ^ (-2 * s)) = ENNReal.ofReal A := by
              rw [lintegral_rpow_Ioc (by linarith) ht]
              congr 1; simp only [A]; ring_nf
            have h2 : ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (r ^ (2 * s) * ‖g' r‖ ^ 2) ≤
                ENNReal.ofReal ev := by
              rw [← hIv]
              exact lintegral_mono_set Ioc_subset_Ioi_self
            rw [h1]
            gcongr
        _ = ENNReal.ofReal ((γ / 2) * A + (2 * γ)⁻¹ * ev) := by
            rw [← ENNReal.ofReal_mul (show 0 ≤ γ / 2 by positivity),
                ← ENNReal.ofReal_mul (show 0 ≤ (2 * γ)⁻¹ by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  rcases eq_or_lt_of_le hev with rfl | hev_pos
  · have hI0 : I = 0 := by
      by_contra hne
      have hIpos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hne)
      have h := hAMGM (I / A) (div_pos hIpos hA)
      have hsimp : (I / A / 2) * A + (2 * (I / A))⁻¹ * 0 = I / 2 := by
        field_simp; ring
      rw [hsimp] at h
      linarith
    rw [hI0]; simp
  · set γ := Real.sqrt (ev / A)
    have hγ : 0 < γ := Real.sqrt_pos.mpr (div_pos hev_pos hA)
    have hγsq : γ ^ 2 = ev / A := Real.sq_sqrt (le_of_lt (div_pos hev_pos hA))
    have h := hAMGM γ hγ
    have hval : (γ / 2) * A + (2 * γ)⁻¹ * ev = γ * A := by
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have hγ_ne : γ ≠ 0 := ne_of_gt hγ
      have hev_eq : ev = γ ^ 2 * A := by rw [hγsq]; field_simp
      rw [hev_eq]; field_simp; ring
    rw [hval] at h
    calc I ^ 2 ≤ (γ * A) ^ 2 := by nlinarith
      _ = γ ^ 2 * A ^ 2 := by ring
      _ = (ev / A) * A ^ 2 := by rw [hγsq]
      _ = A * ev := by field_simp

private lemma pointwise_trace_bound {s lam : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (hlam : 0 ≤ lam) (g g' : ℝ → ℂ) (hg : Measurable g) (hg' : Measurable g')
    (hAC : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable g' volume 0 b ∧ g b = g 0 + ∫ r in (0 : ℝ)..b, g' r) :
    ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖g 0‖ ^ 2) ≤
      ENNReal.ofReal (16 + 4 / (1 - 2 * s)) *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2)) := by
  set C₁ : ℝ := 16 + 4 / (1 - 2 * s)
  have h12s : 0 < 1 - 2 * s := by linarith
  have h2s1 : 0 < 2 * s + 1 := by linarith
  have hC₁ : 0 < C₁ := by positivity
  set E : ℝ≥0∞ :=
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2))
  by_cases hEtop : E = ⊤
  · rw [hEtop, ENNReal.mul_top (by simp [hC₁])]
    exact le_top
  set Iu : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2)
  set Iv : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * ‖g' t‖ ^ 2)
  have hE_split : E = ENNReal.ofReal (1 + lam ^ 2) * Iu + Iv := by
    have hcongr :
        (fun t : ℝ => ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2)))
        =ᵐ[volume.restrict (Ioi 0)]
        (fun t : ℝ => ENNReal.ofReal (1 + lam ^ 2) * ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2) +
          ENNReal.ofReal (t ^ (2 * s) * ‖g' t‖ ^ 2)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      dsimp only
      have ht0 : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg (le_of_lt ht) _
      rw [show t ^ (2 * s) * ((1 + lam ^ 2) * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2) =
            (1 + lam ^ 2) * (t ^ (2 * s) * ‖g t‖ ^ 2) + t ^ (2 * s) * ‖g' t‖ ^ 2 by ring]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 1 + lam ^ 2 by positivity)]
    dsimp only [E, Iu, Iv]
    rw [lintegral_congr_ae hcongr,
        lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have hIu_ne_top : Iu ≠ ⊤ := by
    intro htop
    apply hEtop
    rw [hE_split, htop, ENNReal.mul_top (by positivity), top_add]
  have hIv_ne_top : Iv ≠ ⊤ := by
    intro htop
    apply hEtop
    rw [hE_split, htop, add_top]
  set eu : ℝ := Iu.toReal
  set ev : ℝ := Iv.toReal
  have heu_nn : 0 ≤ eu := ENNReal.toReal_nonneg
  have hev_nn : 0 ≤ ev := ENNReal.toReal_nonneg
  have hIu_eq : Iu = ENNReal.ofReal eu := (ENNReal.ofReal_toReal hIu_ne_top).symm
  have hIv_eq : Iv = ENNReal.ofReal ev := (ENNReal.ofReal_toReal hIv_ne_top).symm
  set α : ℝ := 1 + lam
  set R : ℝ := α⁻¹
  have hα : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hR0 : 0 < R := inv_pos.mpr hα0
  have hpt : ∀ t ∈ Ioc (0 : ℝ) R,
      ENNReal.ofReal (t ^ (2 * s) * ‖g 0‖ ^ 2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2) +
        ENNReal.ofReal ((2 / (1 - 2 * s)) * ev) * ENNReal.ofReal t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    obtain ⟨hint, heq⟩ := hAC t (le_of_lt ht0)
    have hnorm : ‖g 0‖ ≤ ‖g t‖ + ∫ r in (0 : ℝ)..t, ‖g' r‖ := by
      have h0 : g 0 = g t - ∫ r in (0 : ℝ)..t, g' r := by rw [heq]; abel
      calc ‖g 0‖ = ‖g t - ∫ r in (0 : ℝ)..t, g' r‖ := by rw [h0]
        _ ≤ ‖g t‖ + ‖∫ r in (0 : ℝ)..t, g' r‖ := norm_sub_le _ _
        _ ≤ ‖g t‖ + ∫ r in (0 : ℝ)..t, ‖g' r‖ := by
            gcongr
            exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt ht0)
    have hcs := cauchy_schwarz_rpow hs2 ht0 hev_nn g' hg' hint hIv_eq
    have hsq : ‖g 0‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * ((t ^ (1 - 2 * s) / (1 - 2 * s)) * ev) := by
      have hnn1 : 0 ≤ ‖g 0‖ := norm_nonneg _
      have hsq' : ‖g 0‖ ^ 2 ≤ (‖g t‖ + ∫ r in (0 : ℝ)..t, ‖g' r‖) ^ 2 := by nlinarith
      have h2ab : (‖g t‖ + ∫ r in (0 : ℝ)..t, ‖g' r‖) ^ 2 ≤
          2 * ‖g t‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..t, ‖g' r‖) ^ 2 := by
        nlinarith [sq_nonneg (‖g t‖ - ∫ r in (0 : ℝ)..t, ‖g' r‖)]
      linarith
    have hpow : t ^ (2 * s) * t ^ (1 - 2 * s) = t := by
      rw [← Real.rpow_add ht0, show 2 * s + (1 - 2 * s) = 1 by ring, Real.rpow_one]
    have hreal : t ^ (2 * s) * ‖g 0‖ ^ 2 ≤
        2 * (t ^ (2 * s) * ‖g t‖ ^ 2) + ((2 / (1 - 2 * s)) * ev) * t := by
      have h1 := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (le_of_lt ht0) (2 * s))
      calc t ^ (2 * s) * ‖g 0‖ ^ 2
          ≤ t ^ (2 * s) * (2 * ‖g t‖ ^ 2 + 2 * ((t ^ (1 - 2 * s) / (1 - 2 * s)) * ev)) := h1
        _ = 2 * (t ^ (2 * s) * ‖g t‖ ^ 2) +
            ((2 / (1 - 2 * s)) * ev) * (t ^ (2 * s) * t ^ (1 - 2 * s)) := by ring
        _ = 2 * (t ^ (2 * s) * ‖g t‖ ^ 2) + ((2 / (1 - 2 * s)) * ev) * t := by rw [hpow]
    calc ENNReal.ofReal (t ^ (2 * s) * ‖g 0‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (t ^ (2 * s) * ‖g t‖ ^ 2) + ((2 / (1 - 2 * s)) * ev) * t) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 * (t ^ (2 * s) * ‖g t‖ ^ 2)) +
          ENNReal.ofReal (((2 / (1 - 2 * s)) * ev) * t) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2) +
          ENNReal.ofReal ((2 / (1 - 2 * s)) * ev) * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul (show 0 ≤ (2 / (1 - 2 * s)) * ev by positivity)]
  have hint_le :
      ENNReal.ofReal (‖g 0‖ ^ 2 * (R ^ (2 * s + 1) / (2 * s + 1))) ≤
        ENNReal.ofReal (2 * eu + (1 / (1 - 2 * s)) * R ^ 2 * ev) := by
    have hL : ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * ‖g 0‖ ^ 2) =
        ENNReal.ofReal (‖g 0‖ ^ 2 * (R ^ (2 * s + 1) / (2 * s + 1))) := by
      have hrew : (fun t : ℝ => ENNReal.ofReal (t ^ (2 * s) * ‖g 0‖ ^ 2)) =
          fun t : ℝ => ENNReal.ofReal (‖g 0‖ ^ 2) * ENNReal.ofReal (t ^ (2 * s)) := by
        funext t
        rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hrew, lintegral_const_mul _ (by fun_prop),
          lintegral_rpow_Ioc (by linarith) hR0, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hR1 : ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2) ≤
        ENNReal.ofReal eu := by
      rw [← hIu_eq]
      exact lintegral_mono_set Ioc_subset_Ioi_self
    have hR2 : ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal t = ENNReal.ofReal (R ^ 2 / 2) := by
      have h1 := lintegral_rpow_Ioc (p := (1 : ℝ)) (by norm_num) hR0
      simpa [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using h1
    rw [← hL]
    calc ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * ‖g 0‖ ^ 2)
        ≤ ∫⁻ t in Ioc (0 : ℝ) R,
            (ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2) +
             ENNReal.ofReal ((2 / (1 - 2 * s)) * ev) * ENNReal.ofReal t) :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ = ENNReal.ofReal 2 * (∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * ‖g t‖ ^ 2)) +
          ENNReal.ofReal ((2 / (1 - 2 * s)) * ev) * (∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal t) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
              lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal eu +
          ENNReal.ofReal ((2 / (1 - 2 * s)) * ev) * ENNReal.ofReal (R ^ 2 / 2) := by
          rw [hR2]
          gcongr
      _ = ENNReal.ofReal (2 * eu + (1 / (1 - 2 * s)) * R ^ 2 * ev) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (show 0 ≤ (2 / (1 - 2 * s)) * ev by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hreal_le : ‖g 0‖ ^ 2 * (R ^ (2 * s + 1) / (2 * s + 1)) ≤
      2 * eu + (1 / (1 - 2 * s)) * R ^ 2 * ev :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_le
  have hα_pow : α ^ 2 * R ^ (2 * s + 1) = α ^ (1 - 2 * s) := by
    rw [show R = α⁻¹ from rfl, Real.inv_rpow (le_of_lt hα0), ← Real.rpow_neg (le_of_lt hα0),
        ← Real.rpow_natCast α 2, ← Real.rpow_add hα0]
    congr 1; push_cast; ring
  have hα_R2 : α ^ 2 * R ^ 2 = 1 := by
    rw [show R = α⁻¹ from rfl]; field_simp
  have hα_sq : α ^ 2 ≤ 2 * (1 + lam ^ 2) := by
    change (1 + lam) ^ 2 ≤ 2 * (1 + lam ^ 2)
    nlinarith [sq_nonneg (1 - lam)]
  have hstep : α ^ (1 - 2 * s) * ‖g 0‖ ^ 2 ≤
      4 * (2 * s + 1) * ((1 + lam ^ 2) * eu) + ((2 * s + 1) / (1 - 2 * s)) * ev := by
    have hmul := mul_le_mul_of_nonneg_left hreal_le (show 0 ≤ (2 * s + 1) * α ^ 2 by positivity)
    have hL_eq : (2 * s + 1) * α ^ 2 * (‖g 0‖ ^ 2 * (R ^ (2 * s + 1) / (2 * s + 1))) =
        α ^ (1 - 2 * s) * ‖g 0‖ ^ 2 := by
      have hne : 2 * s + 1 ≠ 0 := ne_of_gt h2s1
      calc (2 * s + 1) * α ^ 2 * (‖g 0‖ ^ 2 * (R ^ (2 * s + 1) / (2 * s + 1)))
          = (α ^ 2 * R ^ (2 * s + 1)) * ‖g 0‖ ^ 2 := by field_simp
        _ = α ^ (1 - 2 * s) * ‖g 0‖ ^ 2 := by rw [hα_pow]
    have hR_eq : (2 * s + 1) * α ^ 2 * (2 * eu + (1 / (1 - 2 * s)) * R ^ 2 * ev) =
        2 * (2 * s + 1) * α ^ 2 * eu + ((2 * s + 1) / (1 - 2 * s)) * (α ^ 2 * R ^ 2) * ev := by
      ring
    rw [hL_eq, hR_eq, hα_R2, mul_one] at hmul
    have h1 : 2 * (2 * s + 1) * α ^ 2 * eu ≤ 4 * (2 * s + 1) * ((1 + lam ^ 2) * eu) := by
      have hfac : 0 ≤ 2 * (2 * s + 1) * eu := by positivity
      calc 2 * (2 * s + 1) * α ^ 2 * eu = (2 * (2 * s + 1) * eu) * α ^ 2 := by ring
        _ ≤ (2 * (2 * s + 1) * eu) * (2 * (1 + lam ^ 2)) := mul_le_mul_of_nonneg_left hα_sq hfac
        _ = 4 * (2 * s + 1) * ((1 + lam ^ 2) * eu) := by ring
    linarith
  have hfinal_real : (1 + lam ^ (1 - 2 * s)) * ‖g 0‖ ^ 2 ≤
      C₁ * ((1 + lam ^ 2) * eu + ev) := by
    have hlam_le := one_add_rpow_le_two_mul hlam h12s
    have h1 : (1 + lam ^ (1 - 2 * s)) * ‖g 0‖ ^ 2 ≤ 2 * (α ^ (1 - 2 * s) * ‖g 0‖ ^ 2) := by
      nlinarith [sq_nonneg ‖g 0‖]
    have hcoeff1 : 8 * (2 * s + 1) ≤ C₁ := by
      have : 0 < 4 / (1 - 2 * s) := by positivity
      linarith
    have hcoeff2 : 2 * ((2 * s + 1) / (1 - 2 * s)) ≤ C₁ := by
      have hle : 2 * ((2 * s + 1) / (1 - 2 * s)) ≤ 4 / (1 - 2 * s) := by
        rw [show 2 * ((2 * s + 1) / (1 - 2 * s)) = (2 * (2 * s + 1)) / (1 - 2 * s) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h12s)
      linarith
    have hterm1 : 8 * (2 * s + 1) * ((1 + lam ^ 2) * eu) ≤ C₁ * ((1 + lam ^ 2) * eu) :=
      mul_le_mul_of_nonneg_right hcoeff1 (by positivity)
    have hterm2 : 2 * ((2 * s + 1) / (1 - 2 * s)) * ev ≤ C₁ * ev :=
      mul_le_mul_of_nonneg_right hcoeff2 hev_nn
    linarith
  calc ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖g 0‖ ^ 2)
      ≤ ENNReal.ofReal (C₁ * ((1 + lam ^ 2) * eu + ev)) :=
        ENNReal.ofReal_le_ofReal hfinal_real
    _ = ENNReal.ofReal C₁ * E := by
        rw [ENNReal.ofReal_mul (le_of_lt hC₁),
            ENNReal.ofReal_add (by positivity) hev_nn,
            ENNReal.ofReal_mul (show 0 ≤ 1 + lam ^ 2 by positivity),
            ← hIu_eq, ← hIv_eq, ← hE_split]

private lemma pointwise_ext_bound {s lam : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (hlam : 0 ≤ lam) (z : ℂ) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (2 * s) *
        ((1 + lam ^ 2) * ‖((Real.exp (-(1 + lam) * t) : ℝ) : ℂ) * z‖ ^ 2 +
         ‖((-(1 + lam) * Real.exp (-(1 + lam) * t) : ℝ) : ℂ) * z‖ ^ 2)) ≤
    ENNReal.ofReal (32 + 8 / (2 * s + 1)) *
      ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2) := by
  set α : ℝ := 1 + lam
  set T : ℝ := (2 * α)⁻¹
  have h12s : 0 < 1 - 2 * s := by linarith
  have h2s1 : 0 < 2 * s + 1 := by linarith
  have hα : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hT0 : 0 < T := inv_pos.mpr (by positivity)
  have hpt_le : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (2 * s) *
        ((1 + lam ^ 2) * ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 +
         ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
        ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) := by
    intro t ht
    have hnorm1 : ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 =
        Real.exp (-2 * α * t) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
          mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hnorm2 : ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 =
        α ^ 2 * Real.exp (-2 * α * t) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hα0, abs_of_pos (Real.exp_pos _), mul_pow, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hnorm1, hnorm2]
    have hlam_sq : 1 + lam ^ 2 ≤ α ^ 2 := by
      change 1 + lam ^ 2 ≤ (1 + lam) ^ 2
      nlinarith
    have hreal : t ^ (2 * s) *
        ((1 + lam ^ 2) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2) +
         α ^ 2 * Real.exp (-2 * α * t) * ‖z‖ ^ 2) ≤
        (2 * α ^ 2 * ‖z‖ ^ 2) * (t ^ (2 * s) * Real.exp (-2 * α * t)) := by
      have hfac : 0 ≤ t ^ (2 * s) * Real.exp (-2 * α * t) * ‖z‖ ^ 2 := by
        have := Real.rpow_nonneg (le_of_lt ht) (2 * s)
        positivity
      have hsum : (1 + lam ^ 2) + α ^ 2 ≤ 2 * α ^ 2 := by linarith
      calc t ^ (2 * s) *
            ((1 + lam ^ 2) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2) +
             α ^ 2 * Real.exp (-2 * α * t) * ‖z‖ ^ 2)
          = ((1 + lam ^ 2) + α ^ 2) * (t ^ (2 * s) * Real.exp (-2 * α * t) * ‖z‖ ^ 2) := by ring
        _ ≤ (2 * α ^ 2) * (t ^ (2 * s) * Real.exp (-2 * α * t) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsum hfac
        _ = (2 * α ^ 2 * ‖z‖ ^ 2) * (t ^ (2 * s) * Real.exp (-2 * α * t)) := by ring
    rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * α ^ 2 * ‖z‖ ^ 2 by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmain_int :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
        ENNReal.ofReal ((1 / (2 * s + 1) + 4) * α ^ (-(2 * s + 1))) := by
    have hunion : Ioi (0 : ℝ) ⊆ Ioc (0 : ℝ) T ∪ Ioi T := by
      intro t ht
      rcases le_or_gt t T with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    have hsplit :
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))) +
          (∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))) :=
      (lintegral_mono_set hunion).trans (lintegral_union_le _ _ _)
    have hpart1 :
        ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          ENNReal.ofReal ((1 / (2 * s + 1)) * α ^ (-(2 * s + 1))) := by
      have h1 : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s)) := by
        refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun t ht => ?_)
        apply ENNReal.ofReal_le_ofReal
        have hexp : Real.exp (-2 * α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have ht0 : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg (le_of_lt ht.1) _
        nlinarith
      rw [lintegral_rpow_Ioc (by linarith) hT0] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hTpow : T ^ (2 * s + 1) = (2 : ℝ) ^ (-(2 * s + 1)) * α ^ (-(2 * s + 1)) := by
        rw [show T = (2 * α)⁻¹ from rfl, Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) (le_of_lt hα0)]
      have h2le : (2 : ℝ) ^ (-(2 * s + 1)) ≤ 1 := by
        calc (2 : ℝ) ^ (-(2 * s + 1)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2
      rw [hTpow]
      have hpos : 0 ≤ α ^ (-(2 * s + 1)) / (2 * s + 1) := by positivity
      calc (2 : ℝ) ^ (-(2 * s + 1)) * α ^ (-(2 * s + 1)) / (2 * s + 1)
          = (2 : ℝ) ^ (-(2 * s + 1)) * (α ^ (-(2 * s + 1)) / (2 * s + 1)) := by ring
        _ ≤ 1 * (α ^ (-(2 * s + 1)) / (2 * s + 1)) := mul_le_mul_of_nonneg_right h2le hpos
        _ = (1 / (2 * s + 1)) * α ^ (-(2 * s + 1)) := by ring
    have hpart2 :
        ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          ENNReal.ofReal (4 * α ^ (-(2 * s + 1))) := by
      have h2bound : ∀ t ∈ Ioi T,
          ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
            ENNReal.ofReal (2 * (2 * α) ^ (-2 * s)) * ENNReal.ofReal (Real.exp (-α * t)) := by
        intro t ht
        have ht0 : 0 < t := lt_trans hT0 ht
        have h1lt : 1 ≤ 2 * α * t := by
          have h : (2 * α)⁻¹ < t := ht
          have := mul_lt_mul_of_pos_left h (show 0 < 2 * α by positivity)
          rw [mul_inv_cancel₀ (by positivity)] at this
          linarith
        have hpow_le : (2 * α * t) ^ (2 * s) ≤ 2 * α * t := by
          calc (2 * α * t) ^ (2 * s) ≤ (2 * α * t) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1lt (by linarith)
            _ = 2 * α * t := Real.rpow_one _
        have hexp_le : (2 * α * t) * Real.exp (-2 * α * t) ≤ 2 * Real.exp (-α * t) := by
          have hlin : α * t ≤ Real.exp (α * t) := by linarith [Real.add_one_le_exp (α * t)]
          have hmul := mul_le_mul_of_nonneg_right hlin (le_of_lt (Real.exp_pos (-2 * α * t)))
          have hexp_eq : Real.exp (α * t) * Real.exp (-2 * α * t) = Real.exp (-α * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq] at hmul
          linarith
        have ht_eq : t ^ (2 * s) = (2 * α) ^ (-2 * s) * (2 * α * t) ^ (2 * s) := by
          have hmul_rpow : (2 * α * t) ^ (2 * s) = (2 * α) ^ (2 * s) * t ^ (2 * s) :=
            Real.mul_rpow (show 0 ≤ 2 * α by positivity) (le_of_lt ht0)
          rw [hmul_rpow, ← mul_assoc, ← Real.rpow_add (show 0 < 2 * α by positivity),
              show -2 * s + 2 * s = 0 by ring, Real.rpow_zero, one_mul]
        have hreal : t ^ (2 * s) * Real.exp (-2 * α * t) ≤
            (2 * (2 * α) ^ (-2 * s)) * Real.exp (-α * t) := by
          rw [ht_eq, mul_assoc]
          have h1 : (2 * α * t) ^ (2 * s) * Real.exp (-2 * α * t) ≤
              (2 * α * t) * Real.exp (-2 * α * t) :=
            mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
          have h2 : (2 * α * t) ^ (2 * s) * Real.exp (-2 * α * t) ≤ 2 * Real.exp (-α * t) :=
            h1.trans hexp_le
          calc (2 * α) ^ (-2 * s) * ((2 * α * t) ^ (2 * s) * Real.exp (-2 * α * t))
              ≤ (2 * α) ^ (-2 * s) * (2 * Real.exp (-α * t)) :=
                mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)
            _ = (2 * (2 * α) ^ (-2 * s)) * Real.exp (-α * t) := by ring
        rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * (2 * α) ^ (-2 * s) by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      calc ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))
          ≤ ∫⁻ t in Ioi T,
              ENNReal.ofReal (2 * (2 * α) ^ (-2 * s)) * ENNReal.ofReal (Real.exp (-α * t)) :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall h2bound)
        _ ≤ ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (2 * (2 * α) ^ (-2 * s)) * ENNReal.ofReal (Real.exp (-α * t)) :=
            lintegral_mono_set (Ioi_subset_Ioi (le_of_lt hT0))
        _ = ENNReal.ofReal (2 * (2 * α) ^ (-2 * s)) * ENNReal.ofReal α⁻¹ := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_Ioi hα0]
        _ = ENNReal.ofReal (2 * (2 * α) ^ (-2 * s) * α⁻¹) :=
            (ENNReal.ofReal_mul (show 0 ≤ 2 * (2 * α) ^ (-2 * s) by positivity)).symm
        _ ≤ ENNReal.ofReal (4 * α ^ (-(2 * s + 1))) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : (2 * α) ^ (-2 * s) * α⁻¹ = (2 : ℝ) ^ (-2 * s) * α ^ (-(2 * s + 1)) := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt hα0), mul_assoc,
                  ← Real.rpow_neg_one α, ← Real.rpow_add hα0]
              congr 2; ring
            have h2le : 2 * (2 : ℝ) ^ (-2 * s) ≤ 4 := by
              have hle : (2 : ℝ) ^ (-2 * s) ≤ 2 := by
                calc (2 : ℝ) ^ (-2 * s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  _ = 2 := Real.rpow_one 2
              linarith
            rw [mul_assoc, hpow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (le_of_lt hα0) _)
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))
        ≤ ENNReal.ofReal ((1 / (2 * s + 1)) * α ^ (-(2 * s + 1))) +
          ENNReal.ofReal (4 * α ^ (-(2 * s + 1))) := hsplit.trans (add_le_add hpart1 hpart2)
      _ = ENNReal.ofReal ((1 / (2 * s + 1) + 4) * α ^ (-(2 * s + 1))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 * s) *
          ((1 + lam ^ 2) * ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 +
           ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2))
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
            ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) :=
        setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt_le)
    _ = ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
          ENNReal.ofReal ((1 / (2 * s + 1) + 4) * α ^ (-(2 * s + 1))) := by
        gcongr
    _ = ENNReal.ofReal ((2 * (1 / (2 * s + 1) + 4)) * α ^ (1 - 2 * s) * ‖z‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * α ^ 2 * ‖z‖ ^ 2 by positivity)]
        congr 1
        have hpow : α ^ 2 * α ^ (-(2 * s + 1)) = α ^ (1 - 2 * s) := by
          rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα0]
          congr 1; push_cast; ring
        calc 2 * α ^ 2 * ‖z‖ ^ 2 * ((1 / (2 * s + 1) + 4) * α ^ (-(2 * s + 1)))
            = (2 * (1 / (2 * s + 1) + 4)) * (α ^ 2 * α ^ (-(2 * s + 1))) * ‖z‖ ^ 2 := by ring
          _ = (2 * (1 / (2 * s + 1) + 4)) * α ^ (1 - 2 * s) * ‖z‖ ^ 2 := by rw [hpow]
    _ ≤ ENNReal.ofReal ((32 + 8 / (2 * s + 1)) * ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hα_up := one_add_rpow_upper hlam h12s (by linarith)
        have hfac : 0 ≤ (2 * (1 / (2 * s + 1) + 4)) * ‖z‖ ^ 2 := by positivity
        calc (2 * (1 / (2 * s + 1) + 4)) * α ^ (1 - 2 * s) * ‖z‖ ^ 2
            = ((2 * (1 / (2 * s + 1) + 4)) * ‖z‖ ^ 2) * α ^ (1 - 2 * s) := by ring
          _ ≤ ((2 * (1 / (2 * s + 1) + 4)) * ‖z‖ ^ 2) * (4 * (1 + lam ^ (1 - 2 * s))) :=
              mul_le_mul_of_nonneg_left hα_up hfac
          _ = (32 + 8 / (2 * s + 1)) * ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2) := by ring
    _ = ENNReal.ofReal (32 + 8 / (2 * s + 1)) *
          ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2) :=
        ENNReal.ofReal_mul (by positivity)

private lemma exp_extension_ac {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam : Ω → ℝ) (f : Ω → ℂ) :
    IsACWithDeriv μ
      (fun t ω => ((Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω)
      (fun t ω => ((-(1 + lam ω) * Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω) := by
  refine Eventually.of_forall fun ω b _ => ?_
  set α : ℝ := 1 + lam ω
  have hcont : Continuous fun t : ℝ => ((-(α) * Real.exp (-α * t) : ℝ) : ℂ) * f ω := by
    fun_prop
  refine ⟨hcont.intervalIntegrable 0 b, ?_⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ => ((Real.exp (-α * x) : ℝ) : ℂ) * f ω)
        (((-α * Real.exp (-α * t) : ℝ) : ℂ) * f ω) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t :=
      (Real.hasDerivAt_exp (-α * t)).comp t h1
    have h2' : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (-α * Real.exp (-α * t)) t := by
      rwa [mul_comm] at h2
    exact h2'.ofReal_comp.mul_const (f ω)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 b)
  change ((Real.exp (-α * b) : ℝ) : ℂ) * f ω =
    ((Real.exp (-α * 0) : ℝ) : ℂ) * f ω +
      ∫ t in (0 : ℝ)..b, ((-α * Real.exp (-α * t) : ℝ) : ℂ) * f ω
  rw [hftc]
  ring

private lemma energyW_swap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (lam : Ω → ℝ) (s : ℝ) (U V : ℝ → Ω → ℂ)
    (hlam : Measurable lam) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) :
    energyW μ lam s U V =
      ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) ∂μ := by
  unfold energyW
  have hmeas : Measurable (Function.uncurry fun t ω =>
      ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) := by
    have h1 : Measurable fun p : ℝ × Ω => p.1 ^ (2 * s) := measurable_fst.pow_const _
    have h2 : Measurable fun p : ℝ × Ω => 1 + lam p.2 ^ 2 :=
      measurable_const.add ((hlam.comp measurable_snd).pow_const 2)
    have h3 : Measurable fun p : ℝ × Ω => ‖Function.uncurry U p‖ ^ 2 := hU.norm.pow_const 2
    have h4 : Measurable fun p : ℝ × Ω => ‖Function.uncurry V p‖ ^ 2 := hV.norm.pow_const 2
    exact (h1.mul ((h2.mul h3).add h4)).ennreal_ofReal
  exact lintegral_lintegral_swap hmeas.aemeasurable

end OMA.Mo222534Proof

theorem OMA.solution : type_of% @OMA.S_mo_222534.main := by
  intro s hs1 hs2
  have h12s : 0 < 1 - 2 * s := by linarith
  have h2s1 : 0 < 2 * s + 1 := by linarith
  refine ⟨32 + 4 / (1 - 2 * s) + 8 / (2 * s + 1), by positivity, ?_⟩
  intro Ω _ μ _ lam hlam hlam_nn
  constructor
  · intro U V hU hV hAC
    rw [OMA.Mo222534Proof.energyW_swap μ lam s U V hlam hU hV]
    unfold OMA.S_mo_222534.traceNormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hAC] with ω hACω
    have hg : Measurable (fun t : ℝ => U t ω) := hU.comp (measurable_id.prodMk measurable_const)
    have hg' : Measurable (fun t : ℝ => V t ω) := hV.comp (measurable_id.prodMk measurable_const)
    have hpt := OMA.Mo222534Proof.pointwise_trace_bound hs1 hs2 (hlam_nn ω)
      (fun t => U t ω) (fun t => V t ω) hg hg' hACω
    have hC : ENNReal.ofReal (16 + 4 / (1 - 2 * s)) ≤
        ENNReal.ofReal (32 + 4 / (1 - 2 * s) + 8 / (2 * s + 1)) :=
      ENNReal.ofReal_le_ofReal (by linarith [show 0 < 8 / (2 * s + 1) by positivity])
    exact hpt.trans (by gcongr)
  · intro f hf
    let U : ℝ → Ω → ℂ := fun t ω => ((Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω
    let V : ℝ → Ω → ℂ := fun t ω => ((-(1 + lam ω) * Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω
    have hU : Measurable (Function.uncurry U) := by
      change Measurable fun p : ℝ × Ω => ((Real.exp (-(1 + lam p.2) * p.1) : ℝ) : ℂ) * f p.2
      have hα : Measurable fun p : ℝ × Ω => -(1 + lam p.2) * p.1 :=
        (measurable_const.add (hlam.comp measurable_snd)).neg.mul measurable_fst
      exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hα)).mul
        (hf.comp measurable_snd)
    have hV : Measurable (Function.uncurry V) := by
      change Measurable fun p : ℝ × Ω =>
        ((-(1 + lam p.2) * Real.exp (-(1 + lam p.2) * p.1) : ℝ) : ℂ) * f p.2
      have hα : Measurable fun p : ℝ × Ω => -(1 + lam p.2) :=
        (measurable_const.add (hlam.comp measurable_snd)).neg
      have hexp : Measurable fun p : ℝ × Ω => Real.exp (-(1 + lam p.2) * p.1) :=
        Real.continuous_exp.measurable.comp (hα.mul measurable_fst)
      exact (Complex.continuous_ofReal.measurable.comp (hα.mul hexp)).mul (hf.comp measurable_snd)
    refine ⟨U, V, hU, hV, OMA.Mo222534Proof.exp_extension_ac μ lam f, ?_, ?_⟩
    · funext ω; simp [U]
    · rw [OMA.Mo222534Proof.energyW_swap μ lam s U V hlam hU hV]
      unfold OMA.S_mo_222534.traceNormSq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      have hpt := OMA.Mo222534Proof.pointwise_ext_bound hs1 hs2 (hlam_nn ω) (f ω)
      have hC : ENNReal.ofReal (32 + 8 / (2 * s + 1)) ≤
          ENNReal.ofReal (32 + 4 / (1 - 2 * s) + 8 / (2 * s + 1)) :=
        ENNReal.ofReal_le_ofReal (by linarith [show 0 < 4 / (1 - 2 * s) by positivity])
      exact hpt.trans (by gcongr)
