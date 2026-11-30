import OMAStatements.S_mo_9551

-- Problem: mo-9551 (statement written in this run, statements/mo-9551.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory

namespace OMA.GaussianInnerProduct

private noncomputable abbrev G : Measure ℝ := gaussianReal 0 1

private lemma density_mul_exp_sq (s x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp ((s * x) ^ 2 / 2) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((1 - s ^ 2) / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  rw [show -x ^ 2 / 2 + (s * x) ^ 2 / 2 = -((1 - s ^ 2) / 2) * x ^ 2 by ring]
  simp only [one_div]

private lemma gaussian_exp_sq (s : ℝ) (hs : s ^ 2 < 1) :
    Integrable (fun x : ℝ ↦ Real.exp ((s * x) ^ 2 / 2)) G ∧
    (∫ x : ℝ, Real.exp ((s * x) ^ 2 / 2) ∂G) = Real.sqrt (1 / (1 - s ^ 2)) := by
  have hb : 0 < (1 - s ^ 2) / 2 := by linarith
  constructor
  · rw [show G = volume.withDensity (gaussianPDF 0 1) from
      gaussianReal_of_var_ne_zero _ one_ne_zero]
    rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, density_mul_exp_sq]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul (v := 1) (μ := 0) one_ne_zero]
    simp only [smul_eq_mul, density_mul_exp_sq]
    rw [integral_const_mul, integral_gaussian, one_div_mul_eq_div,
      ← Real.sqrt_div (by positivity)]
    congr 1
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hs' : 1 - s ^ 2 ≠ 0 := by linarith
    field_simp

private lemma gaussian_pair_mgf (s : ℝ) (hs : s ^ 2 ≤ 1 / 2) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * (z.1 * z.2))) (G.prod G) ∧
    mgf (fun z : ℝ × ℝ ↦ z.1 * z.2) (G.prod G) s ≤ Real.exp (s ^ 2) := by
  have hsq := gaussian_exp_sq s (by linarith)
  have hf : ∀ x : ℝ,
      (∫ y : ℝ, Real.exp (s * (x * y)) ∂G) = Real.exp ((s * x) ^ 2 / 2) := by
    intro x
    simpa [mgf, G, mul_assoc] using congrFun
      (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (s * x)
  have hi : Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * (z.1 * z.2))) (G.prod G) := by
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).2
    constructor
    · exact ae_of_all _ fun x ↦ by
        simpa [mul_assoc] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (s * x))
    · simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hf]
      exact hsq.1
  refine ⟨hi, ?_⟩
  rw [mgf, integral_prod _ hi, show (fun x ↦ ∫ y : ℝ, Real.exp (s * (x * y)) ∂G) =
    (fun x : ℝ ↦ Real.exp ((s * x) ^ 2 / 2)) from funext hf, hsq.2]
  apply (Real.sqrt_le_left (Real.exp_pos _).le).2
  rw [show (Real.exp (s ^ 2)) ^ 2 = Real.exp (s ^ 2 + s ^ 2) by rw [Real.exp_add, pow_two]]
  have hd : 0 < 1 - s ^ 2 := by linarith
  calc
    1 / (1 - s ^ 2) ≤ (s ^ 2 + s ^ 2) + 1 := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - 2 * s ^ 2 by linarith)]
    _ ≤ Real.exp (s ^ 2 + s ^ 2) := Real.add_one_le_exp _

private lemma indep_curry {ι κ Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ι → κ → Ω → ℝ)
    (hW : ∀ i j, Measurable (W i j))
    (h : iIndepFun (fun (p : Sigma fun _ : ι ↦ κ) ↦ W p.1 p.2) P) :
    iIndepFun (fun i ω j ↦ W i j ω) P := by
  have hrow (i : ι) : iIndepFun (W i) P :=
    h.precomp (g := Sigma.mk i) (fun _ _ e ↦ by simpa using e)
  have hprob : ∀ i j, IsProbabilityMeasure (P.map (W i j)) :=
    fun i j ↦ Measure.isProbabilityMeasure_map (hW i j).aemeasurable
  let e := MeasurableEquiv.piCurry (fun (_ : ι) (_ : κ) ↦ ℝ)
  have he : (fun ω i j ↦ W i j ω) =
      e ∘ (fun ω (p : Sigma fun _ : ι ↦ κ) ↦ W p.1 p.2 ω) := rfl
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).2
  have hjoint : P.map (fun ω (p : Sigma fun _ : ι ↦ κ) ↦ W p.1 p.2 ω) =
      Measure.infinitePi (fun (p : Sigma fun _ : ι ↦ κ) ↦ P.map (W p.1 p.2)) :=
    iIndepFun.map_fun_eq_infinitePi_map
      (X := fun (p : Sigma fun _ : ι ↦ κ) ↦ W p.1 p.2) (fun p ↦ hW p.1 p.2) h
  rw [he, ← Measure.map_map e.measurable (by fun_prop), hjoint]
  change (Measure.infinitePi (fun (p : Sigma fun _ : ι ↦ κ) ↦ P.map (W p.1 p.2))).map e =
    Measure.infinitePi (fun i ↦ P.map (fun ω j ↦ W i j ω))
  rw [show (Measure.infinitePi (fun (p : Sigma fun _ : ι ↦ κ) ↦ P.map (W p.1 p.2))).map e =
      Measure.infinitePi (fun i ↦ Measure.infinitePi (fun j ↦ P.map (W i j))) from
    Measure.infinitePi_map_piCurry (fun i j ↦ P.map (W i j))]
  congr 1
  funext i
  exact (iIndepFun.map_fun_eq_infinitePi_map (hW i) (hrow i)).symm

private lemma gaussian_products_indep {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun (Sum.elim X Y) P) :
    iIndepFun (fun i ω ↦ X i ω * Y i ω) P := by
  let W : Fin n → Bool → Ω → ℝ := fun i b ↦ if b then Y i else X i
  have hW (i : Fin n) (b : Bool) : Measurable (W i b) := by
    cases b <;> simp [W, hX, hY]
  let f : (Sigma fun _ : Fin n ↦ Bool) → Fin n ⊕ Fin n :=
    fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ eq
    cases b <;> cases c <;> simp_all [f]
  have hc : iIndepFun (fun (p : Sigma fun _ : Fin n ↦ Bool) ↦ W p.1 p.2) P := by
    convert h.precomp hf using 1
    funext p
    rcases p with ⟨i, b⟩
    cases b <;> rfl
  have hp := indep_curry P W hW hc
  exact hp.comp (fun _ z ↦ z false * z true) (by fun_prop)

private lemma chernoff_parameter {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 ≤ 1 / 2 ∧
      -(s * t) + n * s ^ 2 ≤ -min (t ^ 2 / (4 * n)) (t / (2 * Real.sqrt 2)) := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let s := min (t / (2 * n)) (1 / Real.sqrt 2)
  have hs : 0 ≤ s := le_min (by positivity) (by positivity)
  have hs₁ : s ≤ t / (2 * n) := min_le_left _ _
  have hs₂ : s ≤ 1 / Real.sqrt 2 := min_le_right _ _
  have hcap : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, hr2, one_pow]
  have hquad : n * s ^ 2 ≤ s * t / 2 := by
    have hb := (le_div_iff₀ (show 0 < 2 * n by positivity)).1 hs₁
    nlinarith [mul_le_mul_of_nonneg_right hb hs]
  have he : s * t / 2 = min (t ^ 2 / (4 * n)) (t / (2 * Real.sqrt 2)) := by
    rw [show s * t / 2 = s * (t / 2) by ring]
    dsimp only [s]
    rw [min_mul_of_nonneg _ _ (show 0 ≤ t / 2 by positivity)]
    congr 1 <;> field_simp <;> ring
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← hcap]
    exact pow_le_pow_left₀ hs hs₂ 2
  · linarith

private lemma tail_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (h : ∀ s : ℝ, s ^ 2 ≤ 1 / 2 →
      Integrable (fun ω ↦ Real.exp (s * Z ω)) P ∧ mgf Z P s ≤ Real.exp (n * s ^ 2)) :
    (P {ω | t ≤ |Z ω|}).toReal ≤
      2 * Real.exp (-min (t ^ 2 / (4 * n)) (t / (2 * Real.sqrt 2))) := by
  obtain ⟨s, hs, hsq, hparam⟩ := chernoff_parameter hn ht
  have hpos := h s hsq
  have hneg := h (-s) (by simpa only [neg_sq] using hsq)
  have hupper := measure_ge_le_exp_mul_mgf (X := Z) t hs hpos.1
  have hlower := measure_le_le_exp_mul_mgf (X := Z) (-t) (neg_nonpos.mpr hs) hneg.1
  have hmul : Real.exp (-s * t) * Real.exp (n * s ^ 2) ≤
      Real.exp (-min (t ^ 2 / (4 * n)) (t / (2 * Real.sqrt 2))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using hparam
  have hu := hupper.trans ((mul_le_mul_of_nonneg_left hpos.2 (Real.exp_pos _).le).trans hmul)
  have hl := hlower.trans (show Real.exp (-(-s) * -t) * mgf Z P (-s) ≤ _ by
    simp only [neg_neg, mul_neg, ← neg_mul, neg_sq] at *
    exact (mul_le_mul_of_nonneg_left hneg.2 (Real.exp_pos _).le).trans hmul)
  have he : {ω | t ≤ |Z ω|} = {ω | t ≤ Z ω} ∪ {ω | Z ω ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    exact or_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change P.real {ω | t ≤ |Z ω|} ≤ _
  rw [he, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hu hl)

end OMA.GaussianInnerProduct

theorem OMA.solution : type_of% @OMA.S_mo_9551.main := by
  intro n hn Ω _ P _ X Y hX hY hI hGX hGY t ht
  let Z : Fin n → Ω → ℝ := fun i ω ↦ X i ω * Y i ω
  have hZ (i : Fin n) : Measurable (Z i) := (hX i).mul (hY i)
  have hIZ : iIndepFun Z P := GaussianInnerProduct.gaussian_products_indep P X Y hX hY hI
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change (P {ω | t ≤ |∑ i, Z i ω|}).toReal ≤ _
  simp_rw [← Finset.sum_apply]
  apply GaussianInnerProduct.tail_bound P (∑ i, Z i) hn' ht
  intro s hs
  have hterm (i : Fin n) :
      Integrable (fun ω ↦ Real.exp (s * Z i ω)) P ∧ mgf (Z i) P s ≤ Real.exp (s ^ 2) := by
    let W : Ω → ℝ × ℝ := fun ω ↦ (X i ω, Y i ω)
    have hW : Measurable W := (hX i).prodMk (hY i)
    have hXY : IndepFun (X i) (Y i) P :=
      hI.indepFun (show Sum.inl i ≠ Sum.inr i from Sum.inl_ne_inr)
    have hmap : P.map W = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      exact (hXY.map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable).trans
        (by rw [hGX i, hGY i])
    have hpair := GaussianInnerProduct.gaussian_pair_mgf s hs
    have hi : Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * (z.1 * z.2))) (P.map W) := by
      rw [hmap]
      exact hpair.1
    refine ⟨hi.comp_aemeasurable hW.aemeasurable, ?_⟩
    change mgf ((fun z : ℝ × ℝ ↦ z.1 * z.2) ∘ W) P s ≤ _
    rw [← mgf_map hW.aemeasurable hi.aestronglyMeasurable, hmap]
    exact hpair.2
  refine ⟨hIZ.integrable_exp_mul_sum hZ (fun i _ ↦ (hterm i).1), ?_⟩
  rw [hIZ.mgf_sum hZ Finset.univ, Real.exp_nat_mul]
  calc
    (∏ i, mgf (Z i) P s) ≤ ∏ _i : Fin n, Real.exp (s ^ 2) :=
      Finset.prod_le_prod (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ (hterm i).2)
    _ = (Real.exp (s ^ 2)) ^ n := by simp
