import OMAStatements.S_mo_357484
import Mathlib

namespace OMA.P357484

open MeasureTheory Filter Topology OMA.S_mo_357484
open scoped NNReal ENNReal

/-- The two-point probability measure on `Bool`: mass `1/5` at `true`, `4/5` at `false`. -/
noncomputable def P : Measure Bool :=
  (1/5 : ℝ≥0) • Measure.dirac true + (4/5 : ℝ≥0) • Measure.dirac false

instance instProbP : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add]
  norm_num

theorem integral_P (f : Bool → ℝ) : ∫ ω, f ω ∂P = (1/5) * f true + (4/5) * f false := by
  rw [P, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

theorem lint_le_two_iff (g : Bool → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ 2 ↔ (1/5) * g true + (4/5) * g false ≤ 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hg), integral_P]
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal_iff (by norm_num)

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1/2:ℝ))
  have h2 : Real.exp (1/2) * Real.exp (-(1/2)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (1/2:ℝ)]

theorem psi2_ge (V : Bool → ℝ) (t₀ : ℝ) (ht₀ : 0 < t₀) (h1 : ∀ ω, V ω ^ 2 / t₀ ^ 2 ≤ 1/2)
    (h2 : 1/4 ≤ V false ^ 2) : 2/5 ≤ psi2 P V := by
  unfold psi2
  apply le_csInf
  · refine ⟨t₀, ht₀, ?_⟩
    rw [lint_le_two_iff (fun ω => Real.exp (V ω ^ 2 / t₀ ^ 2)) (fun ω => (Real.exp_pos _).le)]
    have ha : ∀ ω, Real.exp (V ω ^ 2 / t₀ ^ 2) ≤ 2 := fun ω =>
      le_trans (Real.exp_le_exp.mpr (h1 ω)) exp_half_le_two
    linarith [ha true, ha false]
  · rintro t ⟨ht, hle⟩
    rw [lint_le_two_iff (fun ω => Real.exp (V ω ^ 2 / t ^ 2)) (fun ω => (Real.exp_pos _).le)]
      at hle
    have h3 := Real.exp_pos (V true ^ 2 / t ^ 2)
    have h4 := Real.add_one_le_exp (V false ^ 2 / t ^ 2)
    have h5 : V false ^ 2 / t ^ 2 ≤ 3/2 := by linarith
    have h6 : V false ^ 2 ≤ 3/2 * t ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h5
    by_contra hlt
    have hlt' : t < 2/5 := not_le.mp hlt
    nlinarith [mul_pos (sub_pos.mpr hlt') (by linarith : (0:ℝ) < 2/5 + t)]

theorem tail_of_bdd {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (M c : ℝ) (hc : 0 ≤ c) (hV : ∀ ω, |V ω| ≤ M) (hcM : c * M ^ 2 ≤ 1/2) :
    TailBound P V c := by
  intro t ht
  by_cases h : t ≤ M
  · have h0 : t ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ht h 2
    have h1 : c * t ^ 2 ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left h0 hc) hcM
    have h2 : (1:ℝ) ≤ 2 * Real.exp (-(c * t ^ 2)) := by
      have h3 := Real.add_one_le_exp (-(1/2:ℝ))
      have h4 : Real.exp (-(1/2:ℝ)) ≤ Real.exp (-(c * t ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg h1)
      linarith
    calc P {ω | t ≤ |V ω|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := ENNReal.ofReal_le_ofReal h2
  · have h5 : {ω | t ≤ |V ω|} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => ?_)
      have hω' : t ≤ |V ω| := hω
      linarith [hV ω]
    rw [h5, measure_empty]
    exact bot_le

noncomputable def Y : Bool → ℝ := fun b => if b then 2 else -1/2

noncomputable def X : (n : ℕ) → Bool → Fin n → ℝ := fun _ ω _ => Y ω

theorem Y_true : Y true = 2 := by simp [Y]

theorem Y_false : Y false = -1/2 := by simp [Y]

theorem abs_Y_true : |Y true| = 2 := by rw [Y_true]; exact abs_of_pos (by norm_num)

theorem abs_Y_false : |Y false| = 1/2 := by
  rw [Y_false, abs_of_neg (by norm_num)]; norm_num

theorem abs_Y_le (ω : Bool) : |Y ω| ≤ 2 := by
  cases ω
  · rw [abs_Y_false]; norm_num
  · rw [abs_Y_true]

theorem euclNorm_X (n : ℕ) (ω : Bool) : euclNorm (X n ω) = Real.sqrt n * |Y ω| := by
  unfold euclNorm X
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

theorem admissible : Admissible P X := by
  refine ⟨fun n => Measurable.of_discrete, fun n i => ⟨Integrable.of_finite, ?_⟩,
    fun n i => ⟨Integrable.of_finite, ?_⟩, ⟨1/8, by norm_num, fun n i => ?_⟩, fun n x => ?_⟩
  · simp only [X]
    rw [integral_P, Y_true, Y_false]; norm_num
  · simp only [X]
    rw [integral_P, Y_true, Y_false]; norm_num
  · exact tail_of_bdd P _ 2 (1/8) (by norm_num) (fun ω => abs_Y_le ω) (by norm_num)
  · refine ⟨1 / (8 * ((∑ i, x i) ^ 2 + 1)), by positivity, ?_⟩
    refine tail_of_bdd P _ (2 * |∑ i, x i|) _ (by positivity) ?_ ?_
    · intro ω
      have h1 : ∑ i, X n ω i * x i = Y ω * ∑ i, x i := by simp [X, Finset.mul_sum]
      rw [h1, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_Y_le ω) (abs_nonneg _)
    · rw [mul_pow, sq_abs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (∑ i, x i)]

theorem not_tendsto_of (u : ℕ → ℝ) (a ε : ℝ) (hε : 0 < ε)
    (h : ∀ n : ℕ, 1 ≤ n → ε ≤ |u n - a|) : ¬ Tendsto u atTop (𝓝 a) := by
  intro ht
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε
  have h1 := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq] at h1
  linarith [h (max N 1) (le_max_right _ _)]

theorem one_le_sqrt_cast (n : ℕ) (hn : 1 ≤ n) : (1:ℝ) ≤ Real.sqrt n := by
  rw [Real.one_le_sqrt]; exact_mod_cast hn

theorem int_norm (n : ℕ) : ∫ ω, euclNorm (X n ω) ∂P = (4/5) * Real.sqrt n := by
  rw [integral_P, euclNorm_X, euclNorm_X, abs_Y_true, abs_Y_false]
  ring

theorem not_1a :
    ¬ Tendsto (fun n : ℕ => (∫ ω, euclNorm (X n ω) ∂P) - Real.sqrt n) atTop (𝓝 0) := by
  refine not_tendsto_of _ 0 (1/5) (by norm_num) (fun n hn => ?_)
  have h1 := one_le_sqrt_cast n hn
  have h2 : (∫ ω, euclNorm (X n ω) ∂P) - Real.sqrt n - 0 = -(Real.sqrt n / 5) := by
    rw [int_norm]; ring
  show 1/5 ≤ |(∫ ω, euclNorm (X n ω) ∂P) - Real.sqrt n - 0|
  rw [h2, abs_neg, abs_of_nonneg (by positivity)]
  linarith

theorem not_1b :
    ¬ Tendsto (fun n : ℕ => (∫ ω, euclNorm (X n ω) ∂P) / Real.sqrt n) atTop (𝓝 1) := by
  refine not_tendsto_of _ 1 (1/5) (by norm_num) (fun n hn => ?_)
  have h1 := one_le_sqrt_cast n hn
  have h3 : Real.sqrt n ≠ 0 := by linarith
  have h2 : (∫ ω, euclNorm (X n ω) ∂P) / Real.sqrt n - 1 = -(1/5) := by
    rw [int_norm, mul_div_assoc, div_self h3]; norm_num
  show 1/5 ≤ |(∫ ω, euclNorm (X n ω) ∂P) / Real.sqrt n - 1|
  rw [h2, abs_neg, abs_of_nonneg (by norm_num)]

theorem not_2a :
    ¬ Tendsto (fun n : ℕ => psi2 P (fun ω => euclNorm (X n ω) - Real.sqrt n)) atTop (𝓝 0) := by
  refine not_tendsto_of _ 0 (2/5) (by norm_num) (fun n hn => ?_)
  have h1 := one_le_sqrt_cast n hn
  have hge : 2/5 ≤ psi2 P (fun ω => euclNorm (X n ω) - Real.sqrt n) := by
    refine psi2_ge _ (2 * Real.sqrt n) (by linarith) (fun ω => ?_) ?_
    · rw [div_le_iff₀ (pow_pos (by linarith) 2), euclNorm_X]
      cases ω
      · rw [abs_Y_false]; nlinarith
      · rw [abs_Y_true]; nlinarith
    · rw [euclNorm_X, abs_Y_false]; nlinarith
  show 2/5 ≤ |psi2 P (fun ω => euclNorm (X n ω) - Real.sqrt n) - 0|
  rw [sub_zero]
  exact le_trans hge (le_abs_self _)

theorem not_2b :
    ¬ Tendsto (fun n : ℕ => psi2 P (fun ω => euclNorm (X n ω) / Real.sqrt n - 1))
      atTop (𝓝 0) := by
  refine not_tendsto_of _ 0 (2/5) (by norm_num) (fun n hn => ?_)
  have h1 := one_le_sqrt_cast n hn
  have h3 : Real.sqrt n ≠ 0 := by linarith
  have hV : ∀ ω, euclNorm (X n ω) / Real.sqrt n - 1 = |Y ω| - 1 := by
    intro ω
    rw [euclNorm_X, mul_div_cancel_left₀ _ h3]
  have hge : 2/5 ≤ psi2 P (fun ω => euclNorm (X n ω) / Real.sqrt n - 1) := by
    refine psi2_ge _ 2 (by norm_num) (fun ω => ?_) ?_
    · rw [hV]
      cases ω
      · rw [abs_Y_false]; norm_num
      · rw [abs_Y_true]; norm_num
    · rw [hV, abs_Y_false]; norm_num
  show 2/5 ≤ |psi2 P (fun ω => euclNorm (X n ω) / Real.sqrt n - 1) - 0|
  rw [sub_zero]
  exact le_trans hge (le_abs_self _)

end OMA.P357484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  intro h
  rcases h with h | h | h | h
  · exact OMA.P357484.not_1a (h Bool OMA.P357484.P OMA.P357484.X OMA.P357484.admissible)
  · exact OMA.P357484.not_1b (h Bool OMA.P357484.P OMA.P357484.X OMA.P357484.admissible)
  · exact OMA.P357484.not_2a (h Bool OMA.P357484.P OMA.P357484.X OMA.P357484.admissible)
  · exact OMA.P357484.not_2b (h Bool OMA.P357484.P OMA.P357484.X OMA.P357484.admissible)
