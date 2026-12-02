import OMAStatements.S_mo_417348

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro hmain
  -- Kernel k x t = exp(-∑ i, (x i - t i)^2) > 0, constant direction v _ = Pi.single 0 1
  let g : OMA.S_mo_417348.Space → ℝ := fun u => Real.exp (-(∑ i : Fin 3, (u i) ^ 2))
  let k : OMA.S_mo_417348.Space → OMA.S_mo_417348.Space → ℝ := fun x t => g (x - t)
  let v : OMA.S_mo_417348.Space → OMA.S_mo_417348.Space := fun _ => Pi.single 0 1
  have hk_pos : ∀ x t, 0 < k x t := fun x t => Real.exp_pos _
  obtain ⟨F, hF⟩ := hmain k v hk_pos
  -- Two smooth strictly positive bounded functions f₁, f₂ with identical transform k f
  let f₁ : OMA.S_mo_417348.Space → ℝ := fun _ => 1
  let f₂ : OMA.S_mo_417348.Space → ℝ := fun u => 1 + (1 / 4 : ℝ) * Real.arctan (u 0)
  have hg_cont : Continuous g := by
    dsimp [g]; fun_prop
  have hg_pos : ∀ u, 0 < g u := fun u => Real.exp_pos _
  have hg_int : Integrable g (volume : Measure OMA.S_mo_417348.Space) := by
    have hprod : g = fun u : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(u i) ^ 2) := by
      ext u
      simp only [g, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    rw [hprod]
    have h1d : Integrable (fun r : ℝ => Real.exp (-r ^ 2)) (volume : Measure ℝ) := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin 3) (r : ℝ) => Real.exp (-r ^ 2))
      fun _ => h1d
  -- Change of variables u = x - t shows transform k f x = ∫ u, g u * f u
  have htrans_eq : ∀ (f : OMA.S_mo_417348.Space → ℝ) (x : OMA.S_mo_417348.Space),
      OMA.S_mo_417348.transform k f x = ∫ u, g u * f u := by
    intro f x
    unfold OMA.S_mo_417348.transform
    simpa [k] using integral_sub_left_eq_self (fun u => g u * f u) (volume : Measure OMA.S_mo_417348.Space) x
  have hint_shift : ∀ (f : OMA.S_mo_417348.Space → ℝ) (x : OMA.S_mo_417348.Space),
      Integrable (fun u => g u * f u) → Integrable (fun t => k x t * f (x - t)) := by
    intro f x h
    simpa [k] using h.comp_sub_left x
  -- Compute directional derivatives of f₁ and f₂
  have hdir1 : OMA.S_mo_417348.direction v f₁ = fun _ => 0 := by
    ext u
    unfold OMA.S_mo_417348.direction
    simp [f₁]
  have hdir2 : OMA.S_mo_417348.direction v f₂ = fun u => (1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹ := by
    ext u
    unfold OMA.S_mo_417348.direction
    have hfun : (fun s : ℝ => f₂ (u + s • v u)) = fun s => 1 + (1 / 4 : ℝ) * Real.arctan (u 0 + s) := by
      ext s
      simp [f₂, v]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => u 0 + s) 1 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (u 0)).fun_add (hasDerivAt_id (0 : ℝ))
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => Real.arctan (u 0 + s)) ((1 + (u 0) ^ 2)⁻¹) 0 := by
      have h := (Real.hasDerivAt_arctan (u 0 + 0)).comp (0 : ℝ) h1
      simpa [Function.comp_def, one_div] using h
    have h3 : HasDerivAt (fun s : ℝ => 1 + (1 / 4 : ℝ) * Real.arctan (u 0 + s))
        ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (h2.const_mul (1 / 4 : ℝ))
      simpa using h
    exact h3.deriv
  -- Verify hypotheses for f₁
  have hf1_smooth : ContDiff ℝ ⊤ f₁ := contDiff_const
  have hf1_pos : ∀ u, 0 < f₁ u := fun _ => zero_lt_one
  have hf1_int : ∀ x, Integrable (fun t => k x t * f₁ (x - t)) := fun x =>
    hint_shift f₁ x (by simpa [f₁] using hg_int)
  have hdf1_int : ∀ x, Integrable (fun t => k x t * OMA.S_mo_417348.direction v f₁ (x - t)) := fun x => by
    rw [hdir1]; simp
  -- Verify hypotheses for f₂
  have hf2_smooth : ContDiff ℝ ⊤ f₂ := by
    dsimp [f₂]
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)))
  have hf2_pos : ∀ u, 0 < f₂ u := by
    intro u
    dsimp [f₂]
    have hlt := Real.neg_pi_div_two_lt_arctan (u 0)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hf2_int : ∀ x, Integrable (fun t => k x t * f₂ (x - t)) := by
    intro x
    apply hint_shift f₂ x
    have hbdd : Integrable (fun u => f₂ u * g u) :=
      hg_int.bdd_mul (hf2_smooth.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => by
          dsimp [f₂]
          have h1 := Real.neg_pi_div_two_lt_arctan (u 0)
          have h2 := Real.arctan_lt_pi_div_two (u 0)
          have hpi : Real.pi < 4 := Real.pi_lt_four
          show ‖1 + (1 / 4 : ℝ) * Real.arctan (u 0)‖ ≤ 2
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith)
    simpa [mul_comm] using hbdd
  have hdf2_int : ∀ x, Integrable (fun t => k x t * OMA.S_mo_417348.direction v f₂ (x - t)) := by
    intro x
    apply hint_shift _ x
    rw [hdir2]
    have hcont_d2 : Continuous (fun u : OMA.S_mo_417348.Space => (1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹) :=
      continuous_const.mul ((continuous_const.add ((continuous_apply 0).pow 2)).inv₀
        fun u => ne_of_gt (by positivity : (0 : ℝ) < 1 + (u 0) ^ 2))
    have hbdd : Integrable (fun u => ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹) * g u) :=
      hg_int.bdd_mul hcont_d2.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          have hpos : 0 < 1 + (u 0) ^ 2 := by positivity
          have hle1 : (1 + (u 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
          show ‖(1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith)
    simpa [mul_comm] using hbdd
  -- Show transform k f₁ = transform k f₂ (by oddness of g u * arctan (u 0))
  have hodd : ∫ u : OMA.S_mo_417348.Space, g u * Real.arctan (u 0) = 0 := by
    have hneg : (∫ u : OMA.S_mo_417348.Space, g (-u) * Real.arctan ((-u) 0)) =
        ∫ u : OMA.S_mo_417348.Space, g u * Real.arctan (u 0) :=
      integral_neg_eq_self (fun u => g u * Real.arctan (u 0)) _
    have hsimp : (fun u : OMA.S_mo_417348.Space => g (-u) * Real.arctan ((-u) 0)) =
        fun u => -(g u * Real.arctan (u 0)) := by
      ext u
      have hgneg : g (-u) = g u := by simp [g]
      rw [hgneg, Pi.neg_apply, Real.arctan_neg, mul_neg]
    rw [hsimp, integral_neg] at hneg
    linarith
  have hT_eq : OMA.S_mo_417348.transform k f₁ = OMA.S_mo_417348.transform k f₂ := by
    ext x
    rw [htrans_eq f₁ x, htrans_eq f₂ x]
    have hf2_split : (fun u => g u * f₂ u) = fun u => g u * 1 + (1 / 4 : ℝ) * (g u * Real.arctan (u 0)) := by
      ext u; dsimp [f₂]; ring
    rw [hf2_split]
    have hint_arc : Integrable (fun u => g u * Real.arctan (u 0)) := by
      have hbdd : Integrable (fun u => Real.arctan (u 0) * g u) :=
        hg_int.bdd_mul ((Real.continuous_arctan.comp (continuous_apply 0)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => by
            have h1 := Real.neg_pi_div_two_lt_arctan (u 0)
            have h2 := Real.arctan_lt_pi_div_two (u 0)
            have hpi : Real.pi < 4 := Real.pi_lt_four
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith)
      simpa [mul_comm] using hbdd
    rw [integral_add (by simpa using hg_int) (hint_arc.const_mul _),
      integral_const_mul, hodd, mul_zero, add_zero]
  -- Now compare F (transform k f₁) 0 and F (transform k f₂) 0
  have h1 := hF f₁ hf1_smooth hf1_pos hf1_int hdf1_int
  have h2 := hF f₂ hf2_smooth hf2_pos hf2_int hdf2_int
  have hD_eq : OMA.S_mo_417348.transform k (OMA.S_mo_417348.direction v f₁) 0 =
      OMA.S_mo_417348.transform k (OMA.S_mo_417348.direction v f₂) 0 := by
    rw [← h1, ← h2, hT_eq]
  rw [htrans_eq _ 0, htrans_eq _ 0, hdir1, hdir2] at hD_eq
  simp only [mul_zero, integral_zero] at hD_eq
  -- But ∫ u, g u * ((1/4) * (1 + (u 0)^2)⁻¹) > 0 since integrand is strictly positive!
  have hpos_int : 0 < ∫ u : OMA.S_mo_417348.Space, g u * ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹) := by
    have hint_pos : Integrable (fun u : OMA.S_mo_417348.Space => g u * ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹)) := by
      have := hdf2_int 0
      rw [hdir2] at this
      have hsub := this.comp_sub_left 0
      simpa [k] using hsub
    have hpos_pt : ∀ u : OMA.S_mo_417348.Space, 0 < g u * ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹) := fun u => by
      have hg0 : 0 < g u := hg_pos u
      positivity
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun u => (hpos_pt u).le) hint_pos]
    have hsupp : Function.support (fun u : OMA.S_mo_417348.Space => g u * ((1 / 4 : ℝ) * (1 + (u 0) ^ 2)⁻¹)) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hpos_pt u).ne'
    rw [hsupp]
    exact pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩)
  linarith
