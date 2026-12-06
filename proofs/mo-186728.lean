import OMAStatements.S_mo_186728

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro hMain
  let ν : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  have hν_univ : ν Set.univ = 1 := by
    simp [ν]
    exact ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let μ : Fin 1 → Measure Bool := fun _ => ν
  have hμ_prob : ∀ i : Fin 1, IsProbabilityMeasure (μ i) := fun _ => inferInstance
  let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else 0
  let c : Fin 1 → ℝ := fun _ => 1
  have hf_meas : StronglyMeasurable f := by
    have h0 : Measurable (fun x : Fin 1 → Bool => x 0) := measurable_pi_apply 0
    exact (Measurable.ite (measurableSet_eq_fun h0 measurable_const) measurable_const measurable_const).stronglyMeasurable
  have hdiff : ∀ (x : Fin 1 → Bool) (i : Fin 1) (y : Bool), ‖f x - f (Function.update x i y)‖ ≤ c i := by
    intro x i y
    fin_cases i
    cases hx : x 0 <;> cases y <;> simp [f, c, hx] <;> norm_num
  have hIneq := hMain 1 Bool μ hμ_prob ℝ f c hf_meas hdiff (1 / 3) (by norm_num)
  have hpi_sing : ∀ z : Fin 1 → Bool, Measure.pi μ {z} = 1 / 2 := by
    intro z
    have hset : ({z} : Set (Fin 1 → Bool)) = Set.univ.pi (fun i => {z i}) := by
      ext w
      simp [Set.mem_pi, funext_iff]
    rw [hset, Measure.pi_pi]
    simp only [Fin.prod_univ_one, μ, ν]
    cases h : z 0 <;> simp [h]
  have hint : ∫ z, f z ∂(Measure.pi μ) = 1 / 2 := by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [Measure.real_def, smul_eq_mul, hpi_sing, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    let zT : Fin 1 → Bool := fun _ => true
    let zF : Fin 1 → Bool := fun _ => false
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {zT, zF} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, funext_iff]
      cases h : x 0
      · right; intro i; fin_cases i; exact h
      · left; intro i; fin_cases i; exact h
    have hne : zT ≠ zF := by
      intro h
      have := congr_fun h 0
      simp [zT, zF] at this
    rw [huniv, Finset.sum_pair hne]
    simp [f, zT, zF]
  have hset_univ : {x : Fin 1 → Bool | (1 / 3 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hint, Real.norm_eq_abs]
    cases h : x 0 <;> simp [f, h] <;> norm_num
  rw [hset_univ, measure_univ] at hIneq
  have hsum_c : ∑ i : Fin 1, c i ^ 2 = 1 := by simp [c]
  rw [hsum_c] at hIneq
  have h1 : (1 : ℝ) ≤ Real.exp (-2 * (1 / 3 : ℝ) ^ 2 / 1) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hIneq
    exact hIneq
  have h2 : Real.exp (-2 * (1 / 3 : ℝ) ^ 2 / 1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith