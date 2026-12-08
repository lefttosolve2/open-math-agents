import OMAStatements.S_mo_133780

open OMA.S_mo_133780 MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma pi_pdf {κ : Type} [Fintype κ] (v : κ → ℝ≥0) (hv : ∀ j, v j ≠ 0) :
    Measure.pi (fun j => gaussianReal 0 (v j)) =
      (volume : Measure (κ → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (y j))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas]
  have hint : Integrable (fun y : κ → ℝ => ∏ j, gaussianPDFReal 0 (v j) (y j)) volume := by
    refine Integrable.fintype_prod (f := fun j (x : ℝ) => gaussianPDFReal 0 (v j) x) ?_
    intro j
    exact integrable_gaussianPDFReal _ _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.univ.pi s)] (fun y : κ → ℝ => ∏ j, gaussianPDFReal 0 (v j) (y j)) :=
    ae_of_all _ (fun y => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint.restrict hnn]
  have hind : ∫ y in Set.univ.pi s, ∏ j, gaussianPDFReal 0 (v j) (y j) =
      ∏ j, ∫ x in s j, gaussianPDFReal 0 (v j) x := by
    rw [← integral_indicator hmeas]
    have : (Set.univ.pi s).indicator (fun y : κ → ℝ => ∏ j, gaussianPDFReal 0 (v j) (y j)) =
        fun y => ∏ j, (s j).indicator (gaussianPDFReal 0 (v j)) (y j) := by
      funext y
      by_cases hy : y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hy]
        apply Finset.prod_congr rfl
        intro j _
        rw [Set.indicator_of_mem (hy j (Set.mem_univ j))]
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
        obtain ⟨j, hj⟩ := hy
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact Set.indicator_of_notMem hj _
    rw [this, integral_fintype_prod_volume_eq_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [integral_indicator (hs j)]
  rw [hind, ENNReal.ofReal_prod_of_nonneg
    (fun j _ => setIntegral_nonneg (hs j) (fun x _ => gaussianPDFReal_nonneg _ _ _))]
  apply Finset.prod_congr rfl
  intro j _
  exact (gaussianReal_apply_eq_integral 0 (hv j) (s j)).symm

lemma law_sum {κ : Type} [Fintype κ] (v : κ → ℝ≥0) (α : κ → ℝ) :
    (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun y : κ → ℝ => ∑ j, α j * y j) =
      gaussianReal 0 (Real.toNNReal (∑ j, α j ^ 2 * (v j : ℝ))) := by
  classical
  have hS : Measurable (fun y : κ → ℝ => ∑ j, α j * y j) := by fun_prop
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_apply_real, integral_map hS.aemeasurable (by fun_prop)]
  have h1 : ∀ y : κ → ℝ, Complex.exp (↑u * ↑(∑ j, α j * y j) * Complex.I) =
      ∏ j, Complex.exp (↑(u * α j) * ↑(y j) * Complex.I) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod
    (f := fun j (x : ℝ) => Complex.exp (↑(u * α j) * ↑x * Complex.I))]
  have h2 : ∀ j, ∫ x : ℝ, Complex.exp (↑(u * α j) * ↑x * Complex.I) ∂(gaussianReal 0 (v j)) =
      Complex.exp (-(↑(v j : ℝ) * ↑(u * α j) ^ 2 / 2)) := by
    intro j
    have := charFun_gaussianReal (μ := 0) (v := v j) (u * α j)
    rw [charFun_apply_real] at this
    rw [this]
    simp
  simp_rw [h2]
  rw [← Complex.exp_sum, charFun_gaussianReal]
  congr 1
  have hnn : 0 ≤ ∑ j, α j ^ 2 * (v j : ℝ) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (v j).2)
  simp only [Real.coe_toNNReal _ hnn]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_133780.main := by
  classical
  intro n i v hv α t
  have hvκ : ∀ j : {j : Fin n // j ≠ i}, v j ≠ 0 := fun j => hv j
  have hint : ∀ y : {j : Fin n // j ≠ i} → ℝ,
      (∏ j : Fin n, gaussianPDFReal 0 (v j) (if h : j = i then t else y ⟨j, h⟩)) *
        (if 0 < ∑ j : Fin n, α j * (if h : j = i then t else y ⟨j, h⟩) then (1 : ℝ) else 0)
      = gaussianPDFReal 0 (v i) t *
        ((∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j)) *
          (if 0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j then (1 : ℝ) else 0)) := by
    intro y
    have h1 : ∀ j : {j : Fin n // j ≠ i},
        (if h : (j : Fin n) = i then t else y ⟨j, h⟩) = y j := fun j => by rw [dif_neg j.2]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [h1, dite_true]
    ring
  simp_rw [hint]
  rw [integral_const_mul]
  congr 1
  set ν : Measure ({j : Fin n // j ≠ i} → ℝ) :=
    Measure.pi (fun j : {j : Fin n // j ≠ i} => gaussianReal 0 (v j)) with hν
  set A : Set ({j : Fin n // j ≠ i} → ℝ) :=
    {y | 0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j} with hAdef
  have hS : Measurable (fun y : {j : Fin n // j ≠ i} → ℝ => ∑ j : {j : Fin n // j ≠ i}, α j * y j) := by fun_prop
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hPint : Integrable (fun y : {j : Fin n // j ≠ i} → ℝ =>
      ∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j)) volume := by
    refine Integrable.fintype_prod
      (f := fun (j : {j : Fin n // j ≠ i}) (x : ℝ) => gaussianPDFReal 0 (v j) x) ?_
    intro j
    exact integrable_gaussianPDFReal _ _
  have hP0 : ∀ y : {j : Fin n // j ≠ i} → ℝ, 0 ≤ ∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j) :=
    fun y => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _)
  have h1 : ∫ y : {j : Fin n // j ≠ i} → ℝ, (∏ j : {j : Fin n // j ≠ i},
        gaussianPDFReal 0 (v j) (y j)) *
      (if 0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j then (1 : ℝ) else 0) = ν.real A := by
    have e : ∀ y : {j : Fin n // j ≠ i} → ℝ, (∏ j : {j : Fin n // j ≠ i},
        gaussianPDFReal 0 (v j) (y j)) *
      (if 0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j then (1 : ℝ) else 0) =
        A.indicator (fun y => ∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j)) y := by
      intro y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        have : 0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j := hy
        rw [if_pos this, mul_one]
      · rw [Set.indicator_of_notMem hy]
        have : ¬ (0 < α i * t + ∑ j : {j : Fin n // j ≠ i}, α j * y j) := hy
        rw [if_neg this, mul_zero]
    simp_rw [e]
    rw [integral_indicator hA, measureReal_def, hν, pi_pdf _ hvκ, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hPint.restrict (ae_of_all _ hP0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA (fun y _ => hP0 y))]
  rw [h1]
  have h2 : ν.real A = (ν.map (fun y : {j : Fin n // j ≠ i} → ℝ => ∑ j : {j : Fin n // j ≠ i}, α j * y j)).real
      (Set.Ioi (-(α i * t))) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hS measurableSet_Ioi]
    congr 2
    ext y
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [h2, hν, law_sum]
  have h3 : ∑ j : {j : Fin n // j ≠ i}, α j ^ 2 * (v j : ℝ) =
      ∑ j ∈ Finset.univ.erase i, α j ^ 2 * (v j : ℝ) :=
    (Finset.sum_subtype (Finset.univ.erase i) (by simp) (fun j => α j ^ 2 * (v j : ℝ))).symm
  rw [h3]
