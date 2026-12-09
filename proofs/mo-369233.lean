import OMAStatements.S_mo_369233

open OMA.S_mo_369233

lemma weight_cont (p q : ℕ) : Continuous (weight p q) := by
  unfold weight
  fun_prop

lemma weight_abs_le (p q : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : |weight p q u| ≤ 1 := by
  unfold weight
  rw [abs_mul, abs_pow, abs_pow]
  have h1 : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
  have h2 : |Real.sqrt (1 - u^2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg u]
  have a1 : |u|^(q-1) ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
  have a2 : |Real.sqrt (1 - u^2)|^(p-2) ≤ 1 := pow_le_one₀ (abs_nonneg _) h2
  calc |u|^(q-1) * |Real.sqrt (1 - u^2)|^(p-2) ≤ 1 * 1 :=
        mul_le_mul a1 a2 (by positivity) zero_le_one
    _ = 1 := by norm_num

theorem OMA.solution : type_of% @OMA.S_mo_369233.main := by
  intro p q hp hq a b hab φ ψ hcont hder hode
  have hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (deriv φ t) t := fun t ht => (hder t ht).1
  have hψ : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (deriv ψ t) t := fun t ht => (hder t ht).2.1
  have hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t ht => (hder t ht).2.2
  have hbound : ∀ t ∈ Set.Icc a b, deriv φ t ∈ Set.Icc (-1:ℝ) 1 := by
    intro t ht
    have h := (hode t ht).2.2.2
    have hψ2 : 0 ≤ (deriv ψ t)^2 := sq_nonneg _
    constructor <;> nlinarith [sq_nonneg (deriv φ t)]
  -- the integrand rewritten
  have hint : ∀ t ∈ Set.Icc a b, (φ t)^(p-1) * (ψ t)^(q-1)
      = (weight p q ∘ deriv φ) t * deriv (deriv φ) t := by
    intro t ht
    obtain ⟨_, hpos, heq, hsum⟩ := hode t ht
    have hsq : Real.sqrt (1 - (deriv φ t)^2) = deriv ψ t := by
      have : 1 - (deriv φ t)^2 = (deriv ψ t)^2 := by linarith
      rw [this]
      exact Real.sqrt_sq hpos.le
    simp only [Function.comp, weight]
    rw [hsq]
    rw [← heq]
    ring
  have hcφ : ContinuousOn φ (Set.Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hcψ : ContinuousOn ψ (Set.Icc a b) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hcφ' : ContinuousOn (deriv φ) (Set.Icc a b) :=
    fun t ht => (hφ' t ht).continuousAt.continuousWithinAt
  have hsubst : (∫ t in a..b, (weight p q ∘ deriv φ) t * deriv (deriv φ) t)
      = ∫ u in deriv φ a..deriv φ b, weight p q u := by
    apply intervalIntegral.integral_comp_mul_deriv''
    · rw [Set.uIcc_of_le hab.le]; exact hcφ'
    · intro x hx
      rw [min_eq_left hab.le, max_eq_right hab.le] at hx
      exact (hφ' x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt
    · rw [Set.uIcc_of_le hab.le]; exact hcont
    · exact (weight_cont p q).continuousOn
  have hmain : (∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)) = ∫ u in deriv φ a..deriv φ b, weight p q u := by
    rw [← hsubst]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    exact hint t ht
  have ha := hbound a ⟨le_refl _, hab.le⟩
  have hb := hbound b ⟨hab.le, le_refl _⟩
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := deriv φ a) (b := deriv φ b)
      (f := weight p q) (C := 1) (by
        intro u hu
        rw [Set.uIoc_eq_union] at hu
        have hu' : u ∈ Set.Icc (-1:ℝ) 1 := by
          rcases hu with hu | hu
          · exact ⟨by linarith [hu.1, ha.1], by linarith [hu.2, hb.2]⟩
          · exact ⟨by linarith [hu.1, hb.1], by linarith [hu.2, ha.2]⟩
        exact (by simpa using weight_abs_le p q u hu'))
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [one_mul, abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro c hc hcle
    have hI : IntervalIntegrable (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab.le]
      exact (hcφ.pow _).mul (hcψ.pow _)
    have hge : ∫ t in a..b, c ≤ ∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1) :=
      intervalIntegral.integral_mono_on hab.le (by simp) hI hcle
    have hup : |∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)| ≤ 2 := by
      rw [hmain]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := deriv φ a) (b := deriv φ b)
        (f := weight p q) (C := 1) (by
          intro u hu
          rw [Set.uIoc_eq_union] at hu
          have hu' : u ∈ Set.Icc (-1:ℝ) 1 := by
            rcases hu with hu | hu
            · exact ⟨by linarith [hu.1, ha.1], by linarith [hu.2, hb.2]⟩
            · exact ⟨by linarith [hu.1, hb.1], by linarith [hu.2, ha.2]⟩
          exact (by simpa using weight_abs_le p q u hu'))
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      rw [one_mul, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h2 := (abs_le.mp hup).2
    rw [intervalIntegral.integral_const] at hge
    simp only [smul_eq_mul] at hge
    rw [le_div_iff₀ hc]
    nlinarith
