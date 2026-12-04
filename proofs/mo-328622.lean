import OMAStatements.S_mo_328622

namespace OMA.X_mo_328622
open MeasureTheory ProbabilityTheory Complex

theorem gsum (n : ℕ) (hn : 0 < n) (v : NNReal) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (fun z => (∑ i, z i) / Real.sqrt n)
      = gaussianReal 0 v := by
  have hmeas : Measurable (fun z : Fin n → ℝ => (∑ i, z i) / Real.sqrt n) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have h1 : ∀ z : Fin n → ℝ, cexp (↑t * ↑((∑ i, z i) / Real.sqrt n) * I) =
      ∏ i, cexp (↑(t / Real.sqrt n) * ↑(z i) * I) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : ℝ) => cexp (↑(t / Real.sqrt n) * ↑x * I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  have hs : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  push_cast
  field_simp
  rw [← Complex.ofReal_pow, hs]
  push_cast
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  simp

open OMA.S_mo_328622 in
theorem cost_nonneg (p : ℝ × ℝ) : 0 ≤ cost p := abs_nonneg _

open OMA.S_mo_328622 in
theorem cost_meas : Measurable cost := by
  unfold cost; fun_prop

open OMA.S_mo_328622 in
theorem bdd_costs (μ ν : Measure ℝ) : BddBelow (costs μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, -, -, -, rfl⟩
  exact integral_nonneg cost_nonneg

open OMA.S_mo_328622 in
theorem coupling (n : ℕ) (hn : 0 < n) (μ : Fin n → Measure ℝ) (γ : Fin n → Measure (ℝ × ℝ))
    (hγ1 : ∀ i, (γ i).map Prod.fst = μ i) (hγ2 : ∀ i, (γ i).map Prod.snd = gaussianReal 0 1)
    [∀ i, IsProbabilityMeasure (μ i)] (hγi : ∀ i, Integrable cost (γ i)) :
    ∃ r ∈ costs (normalizedLaw μ) (gaussianReal 0 1), r ≤ (∑ i, ∫ p, cost p ∂(γ i)) / Real.sqrt n := by
  have hprob : ∀ i, IsProbabilityMeasure (γ i) := by
    intro i
    constructor
    have h := congrArg (fun m => m Set.univ) (hγ1 i)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    rw [h, measure_univ]
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let g : (Fin n → ℝ) → ℝ := fun x => (∑ i, x i) / Real.sqrt n
  have hg : Measurable g := by fun_prop
  let Φ : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun w => (g (fun i => (w i).1), g (fun i => (w i).2))
  have hΦ : Measurable Φ := by fun_prop
  let Γ := (Measure.pi γ).map Φ
  have hP1 : (Measure.pi γ).map (fun w i => (w i).1) = Measure.pi μ := by
    rw [Measure.pi_map_pi (fun i => measurable_fst.aemeasurable)]
    congr 1; funext i; exact hγ1 i
  have hP2 : (Measure.pi γ).map (fun w i => (w i).2) = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    rw [Measure.pi_map_pi (fun i => measurable_snd.aemeasurable)]
    congr 1; funext i; exact hγ2 i
  have hm1 : Γ.map Prod.fst = normalizedLaw μ := by
    rw [Measure.map_map measurable_fst hΦ]
    have : Prod.fst ∘ Φ = g ∘ (fun w i => (w i).1) := rfl
    rw [this, ← Measure.map_map hg (by fun_prop), hP1]
    rfl
  have hm2 : Γ.map Prod.snd = gaussianReal 0 1 := by
    rw [Measure.map_map measurable_snd hΦ]
    have : Prod.snd ∘ Φ = g ∘ (fun w i => (w i).2) := rfl
    rw [this, ← Measure.map_map hg (by fun_prop), hP2]
    exact gsum n hn 1
  have hbound : ∀ w, cost (Φ w) ≤ (∑ i, cost (w i)) / Real.sqrt n := by
    intro w
    simp only [cost, Φ, g]
    rw [← sub_div, abs_div, abs_of_pos hsq, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsq.le
  have hsumint : Integrable (fun w : Fin n → ℝ × ℝ => (∑ i, cost (w i)) / Real.sqrt n) (Measure.pi γ) :=
    (integrable_finset_sum _ fun i _ => integrable_comp_eval (hγi i)).div_const _
  have hint : Integrable (cost ∘ Φ) (Measure.pi γ) := by
    refine hsumint.mono' (cost_meas.comp hΦ).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cost_nonneg _)]
    exact hbound w
  have hΓint : Integrable cost Γ :=
    (integrable_map_measure cost_meas.aestronglyMeasurable hΦ.aemeasurable).2 hint
  refine ⟨∫ p, cost p ∂Γ, ⟨Γ, hm1, hm2, hΓint, rfl⟩, ?_⟩
  rw [integral_map hΦ.aemeasurable cost_meas.aestronglyMeasurable]
  calc ∫ w, cost (Φ w) ∂(Measure.pi γ)
      ≤ ∫ w, (∑ i, cost (w i)) / Real.sqrt n ∂(Measure.pi γ) :=
        integral_mono hint hsumint hbound
    _ = (∑ i, ∫ p, cost p ∂(γ i)) / Real.sqrt n := by
        rw [integral_div, integral_finset_sum _ fun i _ => integrable_comp_eval (hγi i)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => integral_comp_eval cost_meas.aestronglyMeasurable

open OMA.S_mo_328622 in
theorem part1 : ∀ (n : ℕ), 0 < n → ∀ (μ : Fin n → Measure ℝ)
      [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, (costs (μ i) (gaussianReal 0 1)).Nonempty) →
      wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤
        (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  intro n hn μ _ hne
  have hsq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hsq : 0 < Real.sqrt n := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / n := div_pos hε (by exact_mod_cast hn)
  have hex : ∀ i, ∃ γ : Measure (ℝ × ℝ), γ.map Prod.fst = μ i ∧
      γ.map Prod.snd = gaussianReal 0 1 ∧ Integrable cost γ ∧
      ∫ p, cost p ∂γ < wassersteinOne (μ i) (gaussianReal 0 1) + ε / n := by
    intro i
    obtain ⟨r, ⟨γ, h1, h2, h3, rfl⟩, hr⟩ := Real.lt_sInf_add_pos (hne i) hδ
    exact ⟨γ, h1, h2, h3, hr⟩
  choose γ hγ1 hγ2 hγi hlt using hex
  obtain ⟨r, hr, hle⟩ := coupling n hn μ γ hγ1 hγ2 hγi
  have h0 : wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤ r := csInf_le (bdd_costs _ _) hr
  have hsum : ∑ i, ∫ p, cost p ∂(γ i) ≤ ∑ i, wassersteinOne (μ i) (gaussianReal 0 1) + ε := by
    calc ∑ i, ∫ p, cost p ∂(γ i) ≤ ∑ i, (wassersteinOne (μ i) (gaussianReal 0 1) + ε / n) :=
          Finset.sum_le_sum fun i _ => (hlt i).le
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          field_simp
  calc wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤ r := h0
    _ ≤ _ := hle
    _ ≤ (∑ i, wassersteinOne (μ i) (gaussianReal 0 1) + ε) / Real.sqrt n :=
        div_le_div_of_nonneg_right hsum hsq.le
    _ = (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) / Real.sqrt n + ε / Real.sqrt n := add_div _ _ _
    _ ≤ _ := by gcongr; exact div_le_self hε.le hsq1

open OMA.S_mo_328622 in
theorem part2 : ∀ (D : Measure ℝ → Measure ℝ → ℝ),
      (∀ μ ν, μ ≠ ν → 0 < D μ ν) → ∀ C : ℝ,
      ∃ (n : ℕ) (_ : 0 < n) (μ : Fin n → Measure ℝ),
        (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, (∫ x, x ∂μ i) = 0) ∧
        D (normalizedLaw μ) (gaussianReal 0 1) >
          C * (⨆ i, D (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  intro D hD C
  refine ⟨⌈C ^ 2⌉₊ + 1, Nat.succ_pos _, fun _ => gaussianReal 0 4, fun _ => inferInstance,
    fun _ => integral_id_gaussianReal, ?_⟩
  have hnorm : normalizedLaw (fun _ : Fin (⌈C ^ 2⌉₊ + 1) => gaussianReal (0:ℝ) 4) = gaussianReal 0 4 :=
    gsum _ (Nat.succ_pos _) 4
  have hne : gaussianReal (0:ℝ) 4 ≠ gaussianReal 0 1 := by
    intro h
    have := congrArg (fun m => Var[fun x => x; m]) h
    simp only [variance_fun_id_gaussianReal] at this
    norm_num at this
  rw [hnorm, ciSup_const]
  have hd := hD _ _ hne
  set d := D (gaussianReal 0 4) (gaussianReal 0 1)
  have hC : |C| < Real.sqrt ((⌈C ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (abs_nonneg C), sq_abs]
    push_cast
    linarith [Nat.le_ceil (C ^ 2)]
  have hsq : 0 < Real.sqrt ((⌈C ^ 2⌉₊ + 1 : ℕ) : ℝ) := lt_of_le_of_lt (abs_nonneg C) hC
  rw [gt_iff_lt, div_lt_iff₀ hsq]
  calc C * d ≤ |C| * d := mul_le_mul_of_nonneg_right (le_abs_self C) hd.le
    _ < Real.sqrt ((⌈C ^ 2⌉₊ + 1 : ℕ) : ℝ) * d := mul_lt_mul_of_pos_right hC hd
    _ = _ := mul_comm _ _

end OMA.X_mo_328622

theorem OMA.solution : type_of% @OMA.S_mo_328622.main := ⟨OMA.X_mo_328622.part1, OMA.X_mo_328622.part2⟩
