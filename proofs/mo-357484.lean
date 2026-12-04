import OMAStatements.S_mo_357484

namespace OMA.X_mo_357484
open MeasureTheory Filter Topology OMA.S_mo_357484

noncomputable def P8 : Measure (Fin 8) := (8 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure P8 := ⟨by
  simp only [P8, Measure.smul_apply, Measure.count_univ, Fintype.card_fin, smul_eq_mul]
  norm_num [ENNReal.inv_mul_cancel]⟩

theorem P8_real (x : Fin 8) : P8.real {x} = 1 / 8 := by
  simp [P8, measureReal_def, Measure.smul_apply, ENNReal.toReal_inv]

noncomputable def ζ : Fin 8 → ℝ := ![2, -2, 0, 0, 0, 0, 0, 0]

noncomputable def Xf : (n : ℕ) → Fin 8 → Fin n → ℝ := fun _ ω _ => ζ ω

theorem int8 (f : Fin 8 → ℝ) : ∫ ω, f ω ∂P8 = (∑ ω, f ω) / 8 := by
  rw [integral_fintype]
  · simp only [P8_real, smul_eq_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Integrable.of_finite

theorem tail_of_bdd {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (M : ℝ) (hM : 0 < M) (hV : ∀ ω, |V ω| ≤ M) :
    TailBound P V (1 / (2 * M ^ 2)) := by
  intro t ht
  by_cases htM : M < t
  · have : {ω | t ≤ |V ω|} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (hV ω).trans_lt htM
    rw [this, measure_empty]; exact zero_le
  · push_neg at htM
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 / (2 * M ^ 2) * t ^ 2 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : (1:ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
    have h3 : Real.exp (-(1 / 2)) ≤ Real.exp (-(1 / (2 * M ^ 2) * t ^ 2)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith

theorem exp_quarter : Real.exp (1 / 4) ≤ 2 := by
  by_contra h
  push_neg at h
  have h4 : Real.exp 1 = Real.exp (1 / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  have h5 : (2:ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by gcongr
  linarith

theorem psi2_ge_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (B : ℝ) (h1 : ∀ ω, 1 ≤ V ω ^ 2) (hB : ∀ ω, V ω ^ 2 ≤ B) : 1 ≤ psi2 P V := by
  apply le_csInf
  · refine ⟨2 * (|B| + 1), by positivity, ?_⟩
    have hle : ∀ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / (2 * (|B| + 1)) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (1 / 4)) := by
      intro ω
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hB ω, abs_nonneg B, le_abs_self B]
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / (2 * (|B| + 1)) ^ 2)) ∂P)
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (1 / 4)) ∂P := lintegral_mono hle
      _ = ENNReal.ofReal (Real.exp (1 / 4)) := by simp
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal exp_quarter
      _ = 2 := by simp
  · rintro t ⟨ht, hint⟩
    by_contra hlt
    push_neg at hlt
    have hc : 2 < Real.exp (1 / t ^ 2) := by
      have hx : 1 < 1 / t ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have := Real.add_one_lt_exp (x := 1 / t ^ 2) (by linarith)
      linarith
    have hgt : ∀ ω, ENNReal.ofReal (Real.exp (1 / t ^ 2)) ≤
        ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) := by
      intro ω
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      exact div_le_div_of_nonneg_right (h1 ω) (by positivity)
    have : ENNReal.ofReal (Real.exp (1 / t ^ 2)) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P := by
      calc ENNReal.ofReal (Real.exp (1 / t ^ 2)) = ∫⁻ _, ENNReal.ofReal (Real.exp (1 / t ^ 2)) ∂P := by simp
        _ ≤ _ := lintegral_mono hgt
    have h2 := this.trans hint
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    linarith

theorem ζ_bd (ω : Fin 8) : |ζ ω| ≤ 2 := by
  fin_cases ω <;> norm_num [ζ]

theorem ζ_sq (ω : Fin 8) : (|ζ ω| - 1) ^ 2 = 1 := by
  fin_cases ω <;> norm_num [ζ]

theorem sum_ζ : ∑ ω, ζ ω = 0 := by
  simp [Fin.sum_univ_eight, ζ]

theorem sum_ζ2 : ∑ ω, ζ ω ^ 2 = 8 := by
  simp [Fin.sum_univ_eight, ζ]; norm_num

theorem sum_absζ : ∑ ω, |ζ ω| = 4 := by
  simp [Fin.sum_univ_eight, ζ]; norm_num

theorem norm_Xf (n : ℕ) (ω : Fin 8) : euclNorm (Xf n ω) = |ζ ω| * Real.sqrt n := by
  simp only [euclNorm, Xf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs, mul_comm]

theorem adm : Admissible P8 Xf := by
  refine ⟨fun n => measurable_of_finite _, fun n i => ⟨Integrable.of_finite, ?_⟩,
    fun n i => ⟨Integrable.of_finite, ?_⟩, ⟨1 / (2 * 2 ^ 2), by norm_num, fun n i => ?_⟩,
    fun n x => ?_⟩
  · rw [int8]; simp [Xf, sum_ζ]
  · rw [int8]; simp [Xf, sum_ζ2]
  · exact tail_of_bdd P8 _ 2 (by norm_num) (fun ω => ζ_bd ω)
  · refine ⟨1 / (2 * (2 * |∑ i, x i| + 1) ^ 2), by positivity,
      tail_of_bdd P8 _ _ (by positivity) (fun ω => ?_)⟩
    simp only [Xf, ← Finset.mul_sum, abs_mul]
    nlinarith [ζ_bd ω, abs_nonneg (∑ i, x i), abs_nonneg (ζ ω)]

theorem not_tendsto_zero (f : ℕ → ℝ) (h : ∀ n, 1 ≤ n → 1 / 2 ≤ |f n|) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro ht
  have h1 : ∀ᶠ n in atTop, |f n| < 1 / 2 := by
    have := (continuous_abs.tendsto 0).comp ht
    simp only [abs_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨n, hn1, hn2⟩ := (h1.and (eventually_ge_atTop 1)).exists
  linarith [h n hn2]

end OMA.X_mo_357484

open MeasureTheory Filter Topology OMA.S_mo_357484 OMA.X_mo_357484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  have hint : ∀ n : ℕ, (∫ ω, euclNorm (Xf n ω) ∂P8) = Real.sqrt n / 2 := by
    intro n
    simp only [norm_Xf, int8, ← Finset.sum_mul, sum_absζ]
    ring
  have hsq : ∀ n : ℕ, 1 ≤ n → 0 < Real.sqrt n := fun n hn =>
    Real.sqrt_pos.2 (by exact_mod_cast hn)
  rintro (h | h | h | h)
  · apply not_tendsto_zero _ _ (h (Fin 8) P8 Xf adm)
    intro n hn
    rw [hint]
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rw [abs_of_neg (by linarith)]
    linarith
  · have h2 := h (Fin 8) P8 Xf adm
    have h3 : Tendsto (fun n : ℕ => (∫ ω, euclNorm (Xf n ω) ∂P8) / Real.sqrt n) atTop (𝓝 (1 / 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hint]; field_simp [(hsq n hn).ne']
    have := tendsto_nhds_unique h2 h3
    norm_num at this
  · apply not_tendsto_zero _ _ (h (Fin 8) P8 Xf adm)
    intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp := psi2_ge_one P8 (fun ω => euclNorm (Xf n ω) - Real.sqrt n) n
      (fun ω => by
        rw [norm_Xf, show |ζ ω| * Real.sqrt n - Real.sqrt n = Real.sqrt n * (|ζ ω| - 1) by ring,
          mul_pow, ζ_sq, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith)
      (fun ω => by
        rw [norm_Xf, show |ζ ω| * Real.sqrt n - Real.sqrt n = Real.sqrt n * (|ζ ω| - 1) by ring,
          mul_pow, ζ_sq, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith)
    linarith [le_abs_self (psi2 P8 (fun ω => euclNorm (Xf n ω) - Real.sqrt n)), le_abs_self (psi2 P8 (fun ω => euclNorm (Xf n ω) / Real.sqrt n - 1))]
  · apply not_tendsto_zero _ _ (h (Fin 8) P8 Xf adm)
    intro n hn
    have hp := psi2_ge_one P8 (fun ω => euclNorm (Xf n ω) / Real.sqrt n - 1) 1
      (fun ω => by
        rw [norm_Xf, mul_div_assoc, div_self (hsq n hn).ne', mul_one, ζ_sq])
      (fun ω => by
        rw [norm_Xf, mul_div_assoc, div_self (hsq n hn).ne', mul_one, ζ_sq])
    linarith [le_abs_self (psi2 P8 (fun ω => euclNorm (Xf n ω) - Real.sqrt n)), le_abs_self (psi2 P8 (fun ω => euclNorm (Xf n ω) / Real.sqrt n - 1))]
