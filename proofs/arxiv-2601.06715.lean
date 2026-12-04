import OMAStatements.S_arxiv_2601_06715

namespace OMA.P_arxiv_2601_06715

open OMA.S_arxiv_2601_06715
open MeasureTheory

theorem solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x
  set Z : ℝ := gaussianNormalizer d t
  have hZpos : 0 < Z := by
    unfold Z gaussianNormalizer
    positivity
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gaussianKernel d t (y - x)
  have hf_cont : Continuous f := by
    unfold f gaussianKernel
    fun_prop
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => by
    unfold f gaussianKernel
    exact div_nonneg (Real.exp_nonneg _) (le_of_lt hZpos)
  have hf_le : ∀ y, f y ≤ Z⁻¹ := fun y => by
    unfold f gaussianKernel
    rw [div_eq_mul_inv]
    have hexp : Real.exp (-‖y - x‖ ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc Real.exp (-‖y - x‖ ^ 2 / (2 * t)) * Z⁻¹ ≤ 1 * Z⁻¹ :=
          mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (le_of_lt hZpos))
      _ = Z⁻¹ := one_mul _
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable Z⁻¹
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hf_nonneg y)]
        exact hf_le y)
  have hf_sq_int : Integrable (fun y => f y ^ 2) μ :=
    Integrable.of_bound (hf_cont.pow 2).aestronglyMeasurable (Z⁻¹ ^ 2)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hf_nonneg y) (hf_le y) 2)
  set p : ℝ := ∫ y, f y ∂μ
  set ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin n => μ)
  -- For each i, ∫ sample, f (sample i) ∂ν = p, and ∫ sample, (f (sample i) - p)^2 ∂ν = ∫ y, (f y - p)^2 ∂μ
  have hproj_mp : ∀ i : Fin n, MeasurePreserving (fun s : Fin n → EuclideanSpace ℝ (Fin d) => s i) ν μ :=
    fun i => MeasureTheory.measurePreserving_eval (fun _ : Fin n => μ) i
  have hterm_int : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i) - p) ν := by
    intro i
    have h1 : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i)) ν :=
      (hproj_mp i).integrable_comp_of_integrable hf_int
    exact h1.sub (integrable_const p)
  have hsq_int : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => (f (s i) - p) ^ 2) ν := by
    intro i
    have hsub : Integrable (fun y => (f y - p) ^ 2) μ := by
      have : (fun y => (f y - p) ^ 2) = fun y => f y ^ 2 - (2 * p) * f y + p ^ 2 := by ext y; ring
      rw [this]
      exact (hf_sq_int.sub (hf_int.const_mul _)).add (integrable_const _)
    exact (hproj_mp i).integrable_comp_of_integrable hsub
  have hcross_int : ∀ i j : Fin n,
      Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => (f (s i) - p) * (f (s j) - p)) ν := by
    intro i j
    have hcont : Continuous (fun s : Fin n → EuclideanSpace ℝ (Fin d) => (f (s i) - p) * (f (s j) - p)) :=
      ((hf_cont.comp (continuous_apply i)).sub continuous_const).mul
        ((hf_cont.comp (continuous_apply j)).sub continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable ((Z⁻¹ + |p|) * (Z⁻¹ + |p|))
      (Filter.Eventually.of_forall fun s => ?_)
    have hb : ∀ k : Fin n, ‖f (s k) - p‖ ≤ Z⁻¹ + |p| := fun k => by
      calc ‖f (s k) - p‖ ≤ ‖f (s k)‖ + ‖p‖ := norm_sub_le _ _
        _ = f (s k) + |p| := by rw [Real.norm_of_nonneg (hf_nonneg _), Real.norm_eq_abs]
        _ ≤ Z⁻¹ + |p| := by linarith [hf_le (s k)]
    rw [norm_mul]
    exact mul_le_mul (hb i) (hb j) (norm_nonneg _) (by positivity)
  have hcross_zero : ∀ i j : Fin n, i ≠ j →
      ∫ s, (f (s i) - p) * (f (s j) - p) ∂ν = 0 := by
    intro i j hij
    have hindep : ProbabilityTheory.IndepFun (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i) - p)
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s j) - p) ν := by
      have hcoord : ProbabilityTheory.IndepFun (fun s : Fin n → EuclideanSpace ℝ (Fin d) => s i)
          (fun s : Fin n → EuclideanSpace ℝ (Fin d) => s j) ν :=
        (ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)).indepFun hij
      exact hcoord.comp (hf_cont.measurable.sub measurable_const) (hf_cont.measurable.sub measurable_const)
    change ∫ (s : Fin n → EuclideanSpace ℝ (Fin d)),
        ((fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i) - p) *
         (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s j) - p)) s ∂ν = 0
    rw [hindep.integral_mul_eq_mul_integral
      ((hf_cont.comp (continuous_apply i)).sub continuous_const).aestronglyMeasurable
      ((hf_cont.comp (continuous_apply j)).sub continuous_const).aestronglyMeasurable]
    have hmean0 : ∫ s, (f (s i) - p) ∂ν = 0 := by
      have hfi : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i)) ν :=
        (hproj_mp i).integrable_comp_of_integrable hf_int
      have hint_eq : ∫ s, f (s i) ∂ν = ∫ y, f y ∂μ := by
        rw [← (hproj_mp i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable hf_cont.aestronglyMeasurable]
      rw [integral_sub hfi (integrable_const p), hint_eq, integral_const, probReal_univ,
        one_smul, sub_self]
    rw [hmean0, zero_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  -- Express (estimate s - p)^2 = (n⁻¹)^2 * ∑ i, ∑ j, (f (s i) - p) * (f (s j) - p)
  have hexpand : ∀ s : Fin n → EuclideanSpace ℝ (Fin d),
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f (s i) - p) ^ 2 =
      ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (f (s i) - p) * (f (s j) - p) := by
    intro s
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, f (s i) - p =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (f (s i) - p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
    rw [h1, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  change (∫ s, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (s i) - p) ^ 2 ∂ν) ≤ p / ((n : ℝ) * Z)
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hcross_int i j))]
  have hsum_eq : ∑ i : Fin n, ∫ s, ∑ j : Fin n, (f (s i) - p) * (f (s j) - p) ∂ν =
      (n : ℝ) * ∫ y, (f y - p) ^ 2 ∂μ := by
    have hterm : ∀ i : Fin n,
        ∫ s, ∑ j : Fin n, (f (s i) - p) * (f (s j) - p) ∂ν = ∫ y, (f y - p) ^ 2 ∂μ := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hcross_int i j)]
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        rw [← (hproj_mp i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable
            ((hf_cont.sub continuous_const).pow 2).aestronglyMeasurable]
      · intro j _ hji
        exact hcross_zero i j hji.symm
      · intro h; exact (h (Finset.mem_univ i)).elim
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_eq]
  -- Now ∫ (f y - p)^2 dμ = ∫ f y^2 dμ - p^2 ≤ ∫ f y^2 dμ ≤ Z⁻¹ * p
  have hvar_le : ∫ y, (f y - p) ^ 2 ∂μ ≤ p / Z := by
    have hexp2 : (fun y => (f y - p) ^ 2) = fun y => f y ^ 2 - (2 * p) * f y + p ^ 2 := by
      ext y; ring
    have hmul_int : Integrable (fun y => (2 * p) * f y) μ := hf_int.const_mul (2 * p)
    have hsub_int : Integrable (fun y => f y ^ 2 - (2 * p) * f y) μ := hf_sq_int.sub hmul_int
    rw [hexp2, integral_add hsub_int (integrable_const (p ^ 2)),
      integral_sub hf_sq_int hmul_int, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hsq_le : ∫ y, f y ^ 2 ∂μ ≤ Z⁻¹ * p := by
      rw [← integral_const_mul]
      refine integral_mono hf_sq_int (hf_int.const_mul Z⁻¹) fun y => ?_
      have h1 := hf_nonneg y
      have h2 := hf_le y
      nlinarith
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    have hp_def : ∫ y, f y ∂μ = p := rfl
    rw [hp_def, div_eq_inv_mul]
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoef : ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) = (n : ℝ)⁻¹ := by
    field_simp [hn_ne]
  rw [← mul_assoc, hcoef]
  calc (n : ℝ)⁻¹ * ∫ y, (f y - p) ^ 2 ∂μ
      ≤ (n : ℝ)⁻¹ * (p / Z) := mul_le_mul_of_nonneg_left hvar_le (inv_nonneg.mpr (le_of_lt hn_pos))
    _ = p / ((n : ℝ) * Z) := by field_simp [hn_ne, ne_of_gt hZpos]

end OMA.P_arxiv_2601_06715

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main :=
  OMA.P_arxiv_2601_06715.solution
