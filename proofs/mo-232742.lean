import OMAStatements.S_mo_232742
import Mathlib

namespace OMA.W259G

open MeasureTheory ProbabilityTheory OMA.S_mo_232742

instance normal_prob : IsProbabilityMeasure normal := by
  unfold normal; infer_instance

instance vn_prob (n : ℕ) : IsProbabilityMeasure (vectorNormal n) := by
  unfold vectorNormal; infer_instance

theorem gauss_exp : ∫ x, Real.exp (-(3 / 2) * x ^ 2) ∂normal = 1 / 2 := by
  unfold normal
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-(3 / 2) * x ^ 2))
      = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 * x ^ 2) := by
    funext x
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian]
  have h2 : Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) / 2 := by
    rw [show Real.pi / 2 = (2 * Real.pi) / 4 by ring, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h2]
  have hp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem vec_exp (n : ℕ) (j : Fin n) :
    ∫ w, Real.exp (-(3 / 2) * (w j) ^ 2) ∂(vectorNormal n) = 1 / 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin n => normal) j
  rw [← gauss_exp, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  · rfl
  · exact (by fun_prop : Measurable fun x : ℝ => Real.exp (-(3 / 2) * x ^ 2)).aestronglyMeasurable

theorem chernoff (n m : ℕ) (j : Fin n) :
    (Measure.pi fun _ : Fin m => vectorNormal n).real
      {a | ∑ k, (a k j) ^ 2 ≤ (m : ℝ) / 3} ≤ (Real.exp (1 / 2) / 2) ^ m := by
  set μ := Measure.pi fun _ : Fin m => vectorNormal n
  set g : (Fin m → Fin n → ℝ) → ℝ := fun a => ∏ k, Real.exp (-(3 / 2) * (a k j) ^ 2) with hg
  have hint : ∫ a, g a ∂μ = (1 / 2) ^ m := by
    show ∫ a, ∏ k, Real.exp (-(3 / 2) * (a k j) ^ 2) ∂(Measure.pi fun _ : Fin m => vectorNormal n) = _
    rw [integral_fintype_prod_eq_prod
      (fun (_ : Fin m) (w : Fin n → ℝ) => Real.exp (-(3 / 2) * (w j) ^ 2))]
    simp only [vec_exp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmeas : Measurable g := by
    rw [hg]; fun_prop
  have hgle : ∀ a, ‖g a‖ ≤ 1 := by
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hg]; positivity)]
    rw [hg]
    apply Finset.prod_le_one
    · intro i _; positivity
    · intro i _
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (a i j)]
  have hI : Integrable g μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hgle)
  have hnn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall (fun a => by rw [hg]; positivity)
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hI (Real.exp (-(m : ℝ) / 2))
  rw [hint] at hM
  have hsub : {a : Fin m → Fin n → ℝ | ∑ k, (a k j) ^ 2 ≤ (m : ℝ) / 3}
      ⊆ {a | Real.exp (-(m : ℝ) / 2) ≤ g a} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    show Real.exp _ ≤ ∏ k, Real.exp (-(3 / 2) * (a k j) ^ 2)
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    linarith
  have hmono := measureReal_mono (μ := μ) hsub
  have hepos : 0 < Real.exp (-(m : ℝ) / 2) := Real.exp_pos _
  have h3 : μ.real {a | ∑ k, (a k j) ^ 2 ≤ (m : ℝ) / 3}
      ≤ (1 / 2) ^ m / Real.exp (-(m : ℝ) / 2) := by
    rw [le_div_iff₀ hepos]
    nlinarith
  refine h3.trans (le_of_eq ?_)
  rw [div_eq_iff hepos.ne']
  rw [show (Real.exp (1 / 2) / 2) ^ m = Real.exp (m * (1 / 2)) / 2 ^ m by
    rw [div_pow, Real.exp_nat_mul]]
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  have h0 : (m : ℝ) * (1 / 2) + -(m : ℝ) / 2 = 0 := by ring
  rw [h0, Real.exp_zero, one_div_pow]

theorem disproof_aux : ¬ (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
        ∀ n m : ℕ, 0 < n → N ≤ n → 0 < m → C * (n : ℝ) ≤ (m : ℝ) →
          ∀ weights : Measure (Fin m → ℝ), IsProbabilityMeasure weights →
            (∀ k, weights.map (Function.eval k) = normal) →
              1 - ε ≤ (samples n m weights).real (upperEvent n m δ)) := by
  intro h
  obtain ⟨C, hC, hmain⟩ := h (1 / 2) (by norm_num)
  set p0 := normal.real (Set.Ioi (3 : ℝ)) with hp0
  have hp0pos : 0 < p0 := by
    have hac : (volume : Measure ℝ) ≪ normal := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    have hv : (volume : Measure ℝ) (Set.Ioi 3) ≠ 0 := by simp
    have hn : normal (Set.Ioi (3 : ℝ)) ≠ 0 := fun h0 => hv (hac h0)
    exact ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨N, hN⟩ := hmain (p0 / 2) (by positivity)
  have hr0 : 0 ≤ Real.exp (1 / 2) / 2 := by positivity
  have hr1 : Real.exp (1 / 2) / 2 < 1 := by
    have : Real.exp (1 / 2) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  obtain ⟨M0, hM0⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < p0 / 4) hr1
  set n := N + 1 with hn
  set m := max M0 (Nat.ceil (C * (n : ℝ))) + 1 with hm
  have hmpos : 0 < m := by omega
  have hCm : C * (n : ℝ) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (C * (n : ℝ))
    have h2 : (Nat.ceil (C * (n : ℝ)) : ℝ) ≤ (m : ℝ) := by
      rw [hm]; push_cast
      have := le_max_right (M0 : ℝ) (Nat.ceil (C * (n : ℝ)) : ℝ)
      exact_mod_cast (by
        have h3 : (Nat.ceil (C * (n : ℝ))) ≤ max M0 (Nat.ceil (C * (n : ℝ))) + 1 := by omega
        exact_mod_cast h3)
    linarith
  have hpow : (Real.exp (1 / 2) / 2) ^ m ≤ p0 / 4 := by
    have : (Real.exp (1 / 2) / 2) ^ m ≤ (Real.exp (1 / 2) / 2) ^ M0 :=
      pow_le_pow_of_le_one hr0 hr1.le (by omega)
    linarith
  set diag : ℝ → (Fin m → ℝ) := fun x _ => x with hdiag
  have hdm : Measurable diag := by rw [hdiag]; exact measurable_pi_lambda _ (fun _ => measurable_id)
  set weights := normal.map diag with hw
  have hwP : IsProbabilityMeasure weights := Measure.isProbabilityMeasure_map hdm.aemeasurable
  have hmarg : ∀ k, weights.map (Function.eval k) = normal := by
    intro k
    rw [hw, Measure.map_map (measurable_pi_apply k) hdm]
    have : Function.eval k ∘ diag = id := by funext x; rfl
    rw [this, Measure.map_id]
  have hb := hN n m (by omega) (by omega) hmpos hCm weights hwP hmarg
  -- upper bound
  set j0 : Fin n := ⟨0, by omega⟩
  set E' : Set (Sample n m) :=
    {s | ∑ k, s.2 k ^ 2 * (s.1 k j0) ^ 2 ≤ (m : ℝ) * (1 + 1 / 2)} with hE'
  have hsub : upperEvent n m (1 / 2) ⊆ E' := by
    intro s hs
    have := hs (Pi.single j0 1)
    simpa [Pi.single_apply, hE'] using this
  have hE'm : MeasurableSet E' := by
    rw [hE']
    exact measurableSet_le (by fun_prop) (by fun_prop)
  set ν := (Measure.pi fun _ : Fin m => vectorNormal n).prod normal with hν
  have hsamp : samples n m weights = ν.map (Prod.map id diag) := by
    rw [samples, hw, hν, ← Measure.map_prod_map _ _ measurable_id hdm, Measure.map_id]
  set A : Set ((Fin m → Fin n → ℝ) × ℝ) := Set.univ ×ˢ Set.Iic 3 with hA
  set B : Set ((Fin m → Fin n → ℝ) × ℝ) :=
    {a : Fin m → Fin n → ℝ | ∑ k, (a k j0) ^ 2 ≤ (m : ℝ) / 3} ×ˢ Set.univ with hB
  have hpre : Prod.map id diag ⁻¹' E' ⊆ A ∪ B := by
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_preimage, Prod.map, hE', Set.mem_ofPred_eq, id, hdiag] at hab
    rw [← Finset.mul_sum] at hab
    by_contra hc
    simp only [hA, hB, Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_Iic, Set.mem_ofPred_eq,
      true_and, and_true, not_or, not_le] at hc
    obtain ⟨hb3, hS⟩ := hc
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hb2 : 9 < b ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hb2) (sub_pos.2 hS), mul_nonneg (sub_nonneg.2 hb2.le) hm0]
  have hA_val : ν.real A = 1 - p0 := by
    rw [hA, hν, measureReal_prod_prod, probReal_univ, one_mul]
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  have hB_val : ν.real B ≤ p0 / 4 := by
    rw [hB, hν, measureReal_prod_prod, probReal_univ, mul_one]
    exact (chernoff n m j0).trans hpow
  have hfin : (samples n m weights).real (upperEvent n m (1 / 2)) ≤ 1 - p0 + p0 / 4 := by
    calc (samples n m weights).real (upperEvent n m (1 / 2))
        ≤ (samples n m weights).real E' :=
          measureReal_mono hsub (by rw [hsamp]; exact measure_ne_top _ _)
      _ = ν.real (Prod.map id diag ⁻¹' E') := by
          rw [hsamp, map_measureReal_apply (measurable_id.prodMap hdm) hE'm]
      _ ≤ ν.real (A ∪ B) := measureReal_mono hpre
      _ ≤ ν.real A + ν.real B := measureReal_union_le _ _
      _ ≤ 1 - p0 + p0 / 4 := by rw [hA_val]; linarith
  linarith

end OMA.W259G

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232742.main) := OMA.W259G.disproof_aux
