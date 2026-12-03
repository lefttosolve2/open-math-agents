import OMAStatements.S_arxiv_2310_09284

open MeasureTheory Finset OMA.S_arxiv_2310_09284

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu₀ hu₁ hw₀ hw₁
  let mass (t : ℝ) (b : Bool) := if b then t else 1-t
  have hpos (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (b : Bool) : 0 < mass t b := by
    cases b <;> simp [mass, ht₀, sub_pos.mpr ht₁]
  haveI hfinite (t : ℝ) : IsFiniteMeasure (ber t) := by
    constructor
    simp [ber, ENNReal.add_lt_top, ENNReal.ofReal_ne_top]
  have hpt (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (x : Fin m → Bool) :
      P m t {x} = ENNReal.ofReal (∏ i, mass t (x i)) := by
    rw [P, Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (hpos t ht₀ ht₁ (x i)).le)]
    apply prod_congr rfl
    intro i _
    cases x i <;> simp [ber, mass, Measure.smul_apply]
  have hden (u w : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) (hw₀ : 0 < w) (hw₁ : w < 1)
      (x : Fin m → Bool) : OMA.S_arxiv_2310_09284.dens m u w x = ∏ i, mass w (x i) / mass u (x i) := by
    have hu : 0 < 1-u := sub_pos.mpr hu₁
    have hw : 0 < 1-w := sub_pos.mpr hw₁
    unfold OMA.S_arxiv_2310_09284.dens
    rw [mul_sum, Real.exp_sum, ← Fin.prod_const m ((1-w)/(1-u)), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases x i
    · simp [mass]
    · simp [mass, Real.exp_sub, Real.exp_log (div_pos hu₀ hu), Real.exp_log (div_pos hw₀ hw)]
      field_simp
  have hchange (u w : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) (hw₀ : 0 < w) (hw₁ : w < 1) :
      P m w = (P m u).withDensity (fun x => ENNReal.ofReal (OMA.S_arxiv_2310_09284.dens m u w x)) := by
    apply Measure.ext_of_singleton
    intro x
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hpt u hu₀ hu₁, hpt w hw₀ hw₁]
    have hp : 0 < ∏ i, mass u (x i) := prod_pos (fun i _ => hpos u hu₀ hu₁ (x i))
    rw [← ENNReal.ofReal_mul hp.le, hden u w hu₀ hu₁ hw₀ hw₁, prod_div_distrib]
    congr 1
    field_simp
  have he := hchange u w hu₀ hu₁ hw₀ hw₁
  have he' := hchange w u hw₀ hw₁ hu₀ hu₁
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact withDensity_absolutelyContinuous _ _
  · rw [he']
    exact withDensity_absolutelyContinuous _ _
