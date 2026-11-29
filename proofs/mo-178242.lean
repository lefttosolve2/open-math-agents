import OMAStatements.S_mo_178242

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178242.main) := by
  intro hmain
  obtain ⟨m, ⟨hm_prob, hm0, _, _, _, _⟩, hdom⟩ := hmain 1 1 zero_lt_one zero_lt_one
  have hge : ∀ n : ℕ, ENNReal.ofReal (1 / 2) ≤ m (Set.Iic (1 / ((n : ℝ) + 2))) := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_lt1 : t < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    let u : ℝ := 1 - t
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hu_lt1 : u < 1 := by dsimp only [u]; linarith
    let b : ℝ := 1 + 1 / u
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    let p : ℝ := 1 / (1 + u ^ 2)
    have hden_pos : 0 < 1 + u ^ 2 := by positivity
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hp_gt_half : (1 : ℝ) / 2 < p := by
      dsimp only [p]
      have hu2 : 1 + u ^ 2 < 2 := by nlinarith
      exact one_div_lt_one_div_of_lt hden_pos hu2
    have h1p_pos : 0 < 1 - p := by
      have hp_lt1 : p < 1 := by
        dsimp only [p]
        rw [div_lt_one hden_pos]
        nlinarith
      linarith
    let P : Measure ℝ :=
      ENNReal.ofReal p • Measure.dirac t + ENNReal.ofReal (1 - p) • Measure.dirac b
    have hP_prob : IsProbabilityMeasure P := ⟨by
      simp only [P, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hp_pos.le h1p_pos.le, show p + (1 - p) = 1 by ring,
        ENNReal.ofReal_one]⟩
    have hP_zero : P (Set.Iic 0) = 0 := by
      have ht_not : t ∉ Set.Iic (0 : ℝ) := not_le.mpr ht_pos
      have hb_not : b ∉ Set.Iic (0 : ℝ) := not_le.mpr hb_pos
      simp only [P, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply, Set.indicator_of_notMem ht_not, Set.indicator_of_notMem hb_not,
        smul_zero, add_zero]
    have hP_int : ∀ f : ℝ → ℝ, Integrable f P := fun f =>
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hP_integ : ∀ f : ℝ → ℝ, ∫ x, f x ∂P = p * f t + (1 - p) * f b := fun f => by
      have ht_int : Integrable f (ENNReal.ofReal p • Measure.dirac t) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hb_int : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac b) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [show P = ENNReal.ofReal p • Measure.dirac t + ENNReal.ofReal (1 - p) • Measure.dirac b
        from rfl, integral_add_measure ht_int hb_int, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp_pos.le,
        ENNReal.toReal_ofReal h1p_pos.le, smul_eq_mul, smul_eq_mul]
    have hP_mean : ∫ x, x ∂P = 1 := by
      rw [hP_integ]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hden_ne : 1 + u ^ 2 ≠ 0 := hden_pos.ne'
      have ht_eq : t = 1 - u := by dsimp only [u]; ring
      dsimp only [p, b]
      rw [ht_eq]
      field_simp
      ring
    have hP_var : ∫ x, (x - 1) ^ 2 ∂P = 1 ^ 2 := by
      rw [hP_integ]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hden_ne : 1 + u ^ 2 ≠ 0 := hden_pos.ne'
      have ht_eq : t = 1 - u := by dsimp only [u]; ring
      dsimp only [p, b]
      rw [ht_eq]
      field_simp
      ring
    have hP_T : P ∈ {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Iic 0) = 0 ∧
        Integrable (fun x => x) Q ∧ Integrable (fun x => x ^ 2) Q ∧
        ∫ x, x ∂Q = 1 ∧ ∫ x, (x - 1) ^ 2 ∂Q = 1 ^ 2} :=
      ⟨hP_prob, hP_zero, hP_int _, hP_int _, hP_mean, hP_var⟩
    have hPt : ENNReal.ofReal (1 / 2) ≤ P (Set.Iic t) := by
      have h1 : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp_gt_half.le
      have h2 : ENNReal.ofReal p ≤ P (Set.Iic t) := by
        simp only [P, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_Iic.mpr le_rfl : t ∈ Set.Iic t), smul_eq_mul, mul_one]
        exact le_self_add
      exact h1.trans h2
    exact hPt.trans (hdom P hP_T t)
  let s : ℕ → Set ℝ := fun n => Set.Iic (1 / ((n : ℝ) + 2))
  have hanti : Antitone s := fun i j hij => by
    apply Set.Iic_subset_Iic.mpr
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 2
  have hinter : (⋂ n, s n) = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_iInter, s, Set.mem_Iic]
    constructor
    · intro hx
      by_contra hpos
      push Not at hpos
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
      have h1 : 1 < (N : ℝ) * x := (div_lt_iff₀ hpos).mp hN
      have h2 : x ≤ 1 / ((N : ℝ) + 2) := hx N
      have h3 : x * ((N : ℝ) + 2) ≤ 1 := by
        have hp : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right h2 hp.le
        rwa [one_div_mul_cancel hp.ne'] at hm
      nlinarith
    · intro hx n
      exact hx.trans (by positivity)
  have hfin : ∃ n, m (s n) ≠ ⊤ := ⟨0, measure_ne_top m (s 0)⟩
  have hmeas : ∀ n, NullMeasurableSet (s n) m := fun _ => measurableSet_Iic.nullMeasurableSet
  have hinf : ENNReal.ofReal (1 / 2) ≤ m (Set.Iic 0) := by
    rw [← hinter, hanti.measure_iInter hmeas hfin]
    exact le_iInf hge
  rw [hm0] at hinf
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hinf hpos
