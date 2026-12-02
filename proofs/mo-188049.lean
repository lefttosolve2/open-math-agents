import OMAStatements.S_mo_188049
import Mathlib

namespace OMA.P_mo_188049

open OMA.S_mo_188049 MeasureTheory
open scoped ENNReal

section Algebra

lemma unitary_entries_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖U.1 0 0‖ ^ 2 + ‖U.1 0 1‖ ^ 2 = 1 ∧
    ‖U.1 1 0‖ ^ 2 + ‖U.1 1 1‖ ^ 2 = 1 ∧
    ‖U.1 0 0‖ ^ 2 + ‖U.1 1 0‖ ^ 2 = 1 ∧
    ‖U.1 0 1‖ ^ 2 + ‖U.1 1 1‖ ^ 2 = 1 ∧
    U.1 0 0 * star (U.1 1 0) + U.1 0 1 * star (U.1 1 1) = 0 := by
  have h1 := U.2
  rw [Matrix.mem_unitaryGroup_iff] at h1
  have h2 := U.2
  rw [Matrix.mem_unitaryGroup_iff'] at h2
  have h1_00 := congr_arg Complex.re (congr_fun (congr_fun h1 0) 0)
  have h1_11 := congr_arg Complex.re (congr_fun (congr_fun h1 1) 1)
  have h1_01 := congr_fun (congr_fun h1 0) 1
  have h2_00 := congr_arg Complex.re (congr_fun (congr_fun h2 0) 0)
  have h2_11 := congr_arg Complex.re (congr_fun (congr_fun h2 1) 1)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Fin.sum_univ_two, Complex.star_def] at h1_00 h1_11 h1_01 h2_00 h2_11
  simp only [Complex.add_re, Complex.mul_conj', Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1_00 h1_11 h2_00 h2_11
  exact ⟨h1_00, h1_11, h2_00, h2_11, by simpa using h1_01⟩

lemma unitary_norm_offdiag_eq (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖U.1 0 1‖ = ‖U.1 1 0‖ := by
  obtain ⟨h00, _, h00', _, _⟩ := unitary_entries_sq U
  have hsq : ‖U.1 0 1‖ ^ 2 = ‖U.1 1 0‖ ^ 2 := by linarith
  have hsub : (‖U.1 0 1‖ - ‖U.1 1 0‖) * (‖U.1 0 1‖ + ‖U.1 1 0‖) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsub with h | h
  · linarith
  · linarith [norm_nonneg (U.1 0 1), norm_nonneg (U.1 1 0)]

lemma polar_of_norm_eq {z : ℂ} {r : ℝ} (_hr : 0 ≤ r) (hz : ‖z‖ = r) :
    ∃ θ : ℝ, z = (r : ℂ) * Complex.exp (Complex.I * θ) := by
  by_cases h0 : z = 0
  · refine ⟨0, ?_⟩
    have hr0 : r = 0 := by simpa [h0] using hz.symm
    simp [h0, hr0]
  · refine ⟨Complex.arg z, ?_⟩
    have hnorm := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at hnorm
    conv_lhs => rw [← hnorm]
    rw [mul_comm (Complex.I : ℂ) _]

lemma unitary_param_exists_unique (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    alphaParam U ∈ Set.Icc 0 (Real.pi / 2) ∧
      (∃ β₁ β₂ β₃ : ℝ, U.1 = paramMatrix (alphaParam U) β₁ β₂ β₃) ∧
      (∀ α ∈ Set.Icc 0 (Real.pi / 2), ∀ β₁ β₂ β₃ : ℝ,
        U.1 = paramMatrix α β₁ β₂ β₃ → α = alphaParam U) := by
  obtain ⟨h00, h11, h00', h11', horth⟩ := unitary_entries_sq U
  have hnorm01_le : ‖U.1 0 1‖ ≤ 1 := by
    have : ‖U.1 0 1‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖U.1 0 0‖]
    nlinarith [norm_nonneg (U.1 0 1)]
  have ha_mem : alphaParam U ∈ Set.Icc 0 (Real.pi / 2) := by
    refine ⟨Real.arcsin_nonneg.mpr (norm_nonneg _), Real.arcsin_le_pi_div_two _⟩
  refine ⟨ha_mem, ?_, ?_⟩
  · set α := alphaParam U
    have hsin : Real.sin α = ‖U.1 0 1‖ := Real.sin_arcsin (by linarith [norm_nonneg (U.1 0 1)]) hnorm01_le
    have hcos_nonneg : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, ha_mem.1], ha_mem.2⟩
    have hcos_sq : Real.cos α ^ 2 = ‖U.1 0 0‖ ^ 2 := by
      have := Real.sin_sq_add_cos_sq α
      rw [hsin] at this
      linarith
    have hcos : Real.cos α = ‖U.1 0 0‖ := by
      have hsub : (Real.cos α - ‖U.1 0 0‖) * (Real.cos α + ‖U.1 0 0‖) = 0 := by nlinarith
      rcases mul_eq_zero.mp hsub with h | h
      · linarith
      · linarith [norm_nonneg (U.1 0 0)]
    have hnorm10 : ‖U.1 1 0‖ = Real.sin α := by rw [← unitary_norm_offdiag_eq, hsin]
    have hnorm11 : ‖U.1 1 1‖ = Real.cos α := by
      have hsq : ‖U.1 1 1‖ ^ 2 = Real.cos α ^ 2 := by linarith
      have hsub : (‖U.1 1 1‖ - Real.cos α) * (‖U.1 1 1‖ + Real.cos α) = 0 := by nlinarith
      rcases mul_eq_zero.mp hsub with h | h
      · linarith
      · linarith [norm_nonneg (U.1 1 1)]
    by_cases hc0 : Real.cos α = 0
    · have hs1 : Real.sin α = 1 := by
        have := Real.sin_sq_add_cos_sq α
        nlinarith [Real.sin_nonneg_of_mem_Icc ⟨ha_mem.1, by linarith [Real.pi_pos, ha_mem.2]⟩]
      have hU00 : U.1 0 0 = 0 := norm_eq_zero.mp (by rw [← hcos, hc0])
      have hU11 : U.1 1 1 = 0 := norm_eq_zero.mp (by rw [hnorm11, hc0])
      obtain ⟨β₃, hβ₃⟩ := polar_of_norm_eq (by linarith : 0 ≤ Real.sin α) (by rw [norm_neg, hsin])
      obtain ⟨β₁, hβ₁⟩ := polar_of_norm_eq (by linarith : 0 ≤ Real.sin α) hnorm10
      refine ⟨β₁, 0, β₃, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [paramMatrix, Matrix.mul_apply, Fin.sum_univ_two, hc0, hs1]
      · simp [hU00]
      · have h01' : U.1 0 1 = -(Real.sin α : ℂ) * Complex.exp (Complex.I * β₃) := by
          linear_combination -hβ₃
        rw [h01', hs1]; simp
      · simpa [hs1] using hβ₁
      · simp [hU11]
    · by_cases hs0 : Real.sin α = 0
      · have hU01 : U.1 0 1 = 0 := norm_eq_zero.mp (by rw [← hsin, hs0])
        have hU10 : U.1 1 0 = 0 := norm_eq_zero.mp (by rw [hnorm10, hs0])
        obtain ⟨β₂, hβ₂⟩ := polar_of_norm_eq hcos_nonneg hcos.symm
        obtain ⟨β₁, hβ₁⟩ := polar_of_norm_eq hcos_nonneg hnorm11
        refine ⟨β₁, β₂, 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [paramMatrix, Matrix.mul_apply, Fin.sum_univ_two, hs0]
        · simpa [Complex.ofReal_cos] using hβ₂
        · simp [hU01]
        · simp [hU10]
        · simpa [mul_comm, Complex.ofReal_cos] using hβ₁
      · obtain ⟨β₂, hβ₂⟩ := polar_of_norm_eq hcos_nonneg hcos.symm
        obtain ⟨β₃, hβ₃⟩ := polar_of_norm_eq
          (Real.sin_nonneg_of_mem_Icc ⟨ha_mem.1, by linarith [Real.pi_pos, ha_mem.2]⟩)
          (by rw [norm_neg, hsin])
        have hU01 : U.1 0 1 = -(Real.sin α : ℂ) * Complex.exp (Complex.I * β₃) := by
          have := neg_eq_iff_eq_neg.mp hβ₃
          simpa [neg_mul] using this
        have hrel : (Real.cos α : ℂ) * (U.1 1 0 * Complex.exp (-Complex.I * β₂)) =
            (Real.sin α : ℂ) * (U.1 1 1 * Complex.exp (-Complex.I * β₃)) := by
          have hst := congr_arg star horth
          simp only [star_add, star_zero, star_mul, star_star] at hst
          rw [hβ₂, hU01] at hst
          simp only [Complex.star_def, star_mul, star_neg, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul] at hst
          have hexp2 : Complex.exp (Complex.I * β₂) * Complex.exp (-(Complex.I * β₂)) = 1 := by
            rw [← Complex.exp_add]; simp
          have hexp3 : Complex.exp (Complex.I * β₃) * Complex.exp (-(Complex.I * β₃)) = 1 := by
            rw [← Complex.exp_add]; simp
          calc (Real.cos α : ℂ) * (U.1 1 0 * Complex.exp (-Complex.I * β₂))
              = ((Real.cos α : ℂ) * Complex.exp (-(Complex.I * β₂)) * U.1 1 0) := by ring
            _ = (Real.sin α : ℂ) * Complex.exp (-(Complex.I * β₃)) * U.1 1 1 := by
                linear_combination hst
            _ = (Real.sin α : ℂ) * (U.1 1 1 * Complex.exp (-Complex.I * β₃)) := by ring
        set w : ℂ := U.1 1 0 * Complex.exp (-Complex.I * β₂) * ((Real.sin α : ℂ)⁻¹)
        have hw_norm : ‖w‖ = 1 := by
          simp only [w, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha_mem.1, by linarith [Real.pi_pos, ha_mem.2]⟩)]
          have : ‖Complex.exp (-Complex.I * (β₂ : ℂ))‖ = 1 := by
            have := Complex.norm_exp_ofReal_mul_I (-β₂)
            simpa [mul_comm, neg_mul] using this
          rw [this, hnorm10, mul_one, mul_inv_cancel₀ hs0]
        obtain ⟨β₁, hβ₁⟩ := polar_of_norm_eq zero_le_one hw_norm
        have hβ₁' : w = Complex.exp (Complex.I * β₁) := by simpa using hβ₁
        have hU10 : U.1 1 0 = (Real.sin α : ℂ) * Complex.exp (Complex.I * β₁) * Complex.exp (Complex.I * β₂) := by
          have hs_ne : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          have hw2 : U.1 1 0 * Complex.exp (-Complex.I * β₂) = (Real.sin α : ℂ) * Complex.exp (Complex.I * β₁) := by
            rw [← hβ₁']
            simp only [w]
            field_simp [hs_ne]
          have hexp2 : Complex.exp (-Complex.I * (β₂ : ℂ)) * Complex.exp (Complex.I * β₂) = 1 := by
            rw [← Complex.exp_add]; simp
          calc U.1 1 0 = (U.1 1 0 * Complex.exp (-Complex.I * β₂)) * Complex.exp (Complex.I * β₂) := by
                rw [mul_assoc, hexp2, mul_one]
            _ = _ := by rw [hw2]
        have hU11 : U.1 1 1 = (Real.cos α : ℂ) * Complex.exp (Complex.I * β₁) * Complex.exp (Complex.I * β₃) := by
          have hs_ne : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          have hc_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
          have hw3 : U.1 1 1 * Complex.exp (-Complex.I * β₃) = (Real.cos α : ℂ) * Complex.exp (Complex.I * β₁) := by
            have : (Real.sin α : ℂ) * (U.1 1 1 * Complex.exp (-Complex.I * β₃)) =
                (Real.sin α : ℂ) * ((Real.cos α : ℂ) * Complex.exp (Complex.I * β₁)) := by
              rw [← hrel]
              rw [← hβ₁']
              simp only [w]
              field_simp [hs_ne]
            exact mul_left_cancel₀ hs_ne this
          have hexp3 : Complex.exp (-Complex.I * (β₃ : ℂ)) * Complex.exp (Complex.I * β₃) = 1 := by
            rw [← Complex.exp_add]; simp
          calc U.1 1 1 = (U.1 1 1 * Complex.exp (-Complex.I * β₃)) * Complex.exp (Complex.I * β₃) := by
                rw [mul_assoc, hexp3, mul_one]
            _ = _ := by rw [hw3]
        refine ⟨β₁, β₂, β₃, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [paramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        · simpa [mul_assoc] using hβ₂
        · simpa [mul_assoc] using hU01
        · rw [hU10, Complex.ofReal_sin]; ring
        · rw [hU11, Complex.ofReal_cos]; ring
  · intro α hα β₁ β₂ β₃ hU
    have h01 : U.1 0 1 = -(Real.sin α : ℂ) * Complex.exp (Complex.I * β₃) := by
      rw [hU]
      simp [paramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    have hnorm : ‖U.1 0 1‖ = Real.sin α := by
      rw [h01, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (Complex.I * (β₃ : ℂ))‖ = 1 := by simp
      rw [hexp, mul_one, abs_of_nonneg
        (Real.sin_nonneg_of_mem_Icc ⟨hα.1, by linarith [Real.pi_pos, hα.2]⟩)]
    simp only [alphaParam, hnorm]
    exact (Real.arcsin_sin (by linarith [Real.pi_pos, hα.1]) hα.2).symm

end Algebra

section TopologyAndHaar

lemma compactSpace_unitaryGroup_two : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) := by
  change CompactSpace ↥(Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))
  rw [← isCompact_iff_compactSpace]
  have hK : IsCompact (Set.univ.pi fun (_ : Fin 2) => Set.univ.pi fun (_ : Fin 2) =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A * star A = 1} :=
      isClosed_singleton.preimage (continuous_id.mul (continuous_star.comp continuous_id))
    have heq : (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A : Matrix (Fin 2) (Fin 2) ℂ | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [heq]; exact h1
  · intro A hA i _ j _
    have hA' : (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := hA
    obtain ⟨h00, h11, _, _, _⟩ := unitary_entries_sq ⟨A, hA'⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      fin_cases i <;> fin_cases j <;> dsimp <;>
        nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖]
    nlinarith [norm_nonneg (A i j)]

lemma measurePreserving_mul_right_haar
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    MeasurePreserving (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U * V) μ μ := by
  have : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) := compactSpace_unitaryGroup_two
  let ν : Measure (Matrix.unitaryGroup (Fin 2) ℂ) := Measure.map (fun U => U * V) μ
  have hmeas : Measurable (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U * V) :=
    (continuous_mul_const V).measurable
  refine ⟨hmeas, ?_⟩
  have : ν.IsMulLeftInvariant := by
    constructor
    intro g
    change Measure.map (fun x => g * x) (Measure.map (fun U => U * V) μ) =
      Measure.map (fun U => U * V) μ
    rw [Measure.map_map (continuous_const_mul g).measurable hmeas]
    have hcomp : ((fun x : Matrix.unitaryGroup (Fin 2) ℂ => g * x) ∘ fun U => U * V) =
        (fun x => x * V) ∘ (fun x => g * x) := by
      ext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul g).measurable, map_mul_left_eq_self μ g]
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have h1 : ν Set.univ = (ν.haarScalarFactor μ : ℝ≥0∞) * μ Set.univ := by
    conv_lhs => rw [hsmul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [measure_univ, measure_univ, mul_one] at h1
  have hfac : ν.haarScalarFactor μ = 1 := by
    exact_mod_cast h1.symm
  change ν = μ
  rw [hsmul, hfac, one_smul]

end TopologyAndHaar

section LinearIsometry

lemma toLpLin_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toLpLin 2 2 (A * B) v = Matrix.toLpLin 2 2 A (Matrix.toLpLin 2 2 B v) := by
  ext i
  simp [Matrix.toLpLin_apply]

noncomputable def unitaryToLinearIsometryEquiv (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun := Matrix.toLpLin 2 2 U.1
  invFun := Matrix.toLpLin 2 2 (star U.1)
  left_inv v := by
    rw [← toLpLin_mul]
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff'] at h
    simp [h]
  right_inv v := by
    rw [← toLpLin_mul]
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff] at h
    simp [h]
  map_add' x y := map_add _ x y
  map_smul' r x := by
    simp only [RingHom.id_apply]
    exact (Matrix.toLpLin 2 2 U.1).map_smul (r : ℂ) x
  norm_map' v := by
    change ‖Matrix.toLpLin 2 2 U.1 v‖ = ‖v‖
    have hsq : ‖Matrix.toLpLin 2 2 U.1 v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hc : ((∑ i : Fin 2, ‖(Matrix.toLpLin 2 2 U.1 v) i‖ ^ 2 : ℝ) : ℂ) =
          ((∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj',
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
        have h2 := U.2
        rw [Matrix.mem_unitaryGroup_iff'] at h2
        have h2_01 := congr_fun (congr_fun h2 0) 1
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_ne, Fin.sum_univ_two,
          zero_ne_one, ne_eq, not_false_eq_true] at h2_01
        have h00c : U.1 0 0 * star (U.1 0 0) + U.1 1 0 * star (U.1 1 0) = 1 := by
          have := congr_fun (congr_fun h2 0) 0
          simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at this
          linear_combination this
        have h11c : U.1 0 1 * star (U.1 0 1) + U.1 1 1 * star (U.1 1 1) = 1 := by
          have := congr_fun (congr_fun h2 1) 1
          simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at this
          linear_combination this
        have h01c : star (U.1 0 0) * U.1 0 1 + star (U.1 1 0) * U.1 1 1 = 0 := by
          linear_combination h2_01
        have h10c : star (U.1 0 1) * U.1 0 0 + star (U.1 1 1) * U.1 1 0 = 0 := by
          have := congr_arg star h01c
          simpa [mul_comm] using this
        simp only [Complex.star_def, map_add, map_mul] at h00c h11c h01c h10c ⊢
        linear_combination (v 0 * starRingEnd ℂ (v 0)) * h00c + (v 1 * starRingEnd ℂ (v 1)) * h11c +
          (starRingEnd ℂ (v 0) * v 1) * h01c + (starRingEnd ℂ (v 1) * v 0) * h10c
      exact Complex.ofReal_injective hc
    have hsub : (‖Matrix.toLpLin 2 2 U.1 v‖ - ‖v‖) * (‖Matrix.toLpLin 2 2 U.1 v‖ + ‖v‖) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · linarith [norm_nonneg (Matrix.toLpLin 2 2 U.1 v), norm_nonneg v]

lemma exists_unitary_mulVec_e0 (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) :
    ∃ V : Matrix.unitaryGroup (Fin 2) ℂ, Matrix.toLpLin 2 2 V.1 !₂[1, 0] = w := by
  have hsq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_two] at this
    exact this.symm
  have hw0 : w 0 * starRingEnd ℂ (w 0) + w 1 * starRingEnd ℂ (w 1) = 1 := by
    have hc := congr_arg (fun r : ℝ => (r : ℂ)) hsq
    simpa [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj'] using hc
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![w 0, -star (w 1); w 1, star (w 0)]
  have hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · linear_combination hw0
    · ring
    · ring
    · linear_combination hw0
  refine ⟨⟨M, hM⟩, ?_⟩
  ext i
  fin_cases i <;>
    simp [M, Matrix.toLpLin_apply]

end LinearIsometry

section VolumeComputations

lemma volume_disk_sq (r : ℝ) (hr : 0 ≤ r) :
    volume {z : ℂ | ‖z‖ ^ 2 ≤ r} = ENNReal.ofReal r * NNReal.pi := by
  have h : {z : ℂ | ‖z‖ ^ 2 ≤ r} = Metric.closedBall 0 (Real.sqrt r) := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hz; exact Real.le_sqrt_of_sq_le hz
    · intro hz; have := pow_le_pow_left₀ (norm_nonneg z) hz 2; simpa [Real.sq_sqrt hr] using this
  rw [h, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]

lemma volume_open_disk_sq (r : ℝ) (hr : 0 ≤ r) :
    volume {z : ℂ | ‖z‖ ^ 2 < r} = ENNReal.ofReal r * NNReal.pi := by
  have h : {z : ℂ | ‖z‖ ^ 2 < r} = Metric.ball 0 (Real.sqrt r) := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hz; exact Real.lt_sqrt_of_sq_lt hz
    · intro hz; have := pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero; simpa [Real.sq_sqrt hr] using this
  rw [h, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]

lemma volume_b4 :
    volume {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1} =
      ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
  set S : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hprod : (volume : Measure (ℂ × ℂ)) = volume.prod volume := rfl
  rw [hprod, Measure.prod_apply hSm]
  have hinner : ∀ z₁ : ℂ, volume (Prod.mk z₁ ⁻¹' S) = ENNReal.ofReal (max 0 (1 - ‖z₁‖ ^ 2)) * NNReal.pi := by
    intro z₁
    have hpre : Prod.mk z₁ ⁻¹' S = {z₂ : ℂ | ‖z₂‖ ^ 2 ≤ 1 - ‖z₁‖ ^ 2} := by
      ext z₂; simp [S, le_sub_iff_add_le']
    rw [hpre]
    by_cases hm : 0 ≤ 1 - ‖z₁‖ ^ 2
    · rw [max_eq_right hm, volume_disk_sq _ hm]
    · push Not at hm
      have hempty : {z₂ : ℂ | ‖z₂‖ ^ 2 ≤ 1 - ‖z₁‖ ^ 2} = ∅ := by
        ext z₂; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hm (sq_nonneg _)
      rw [hempty, measure_empty, max_eq_left hm.le, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (by fun_prop)]
  let g : ℂ → ℝ := fun z₁ => max 0 (1 - ‖z₁‖ ^ 2)
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun _ => le_max_left _ _
  have hg_meas : AEMeasurable g volume := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt volume hg_nn hg_meas]
  have hmeas_lt : ∀ y ∈ Set.Ioi (0 : ℝ),
      volume {z₁ : ℂ | y < g z₁} = if y < 1 then ENNReal.ofReal (1 - y) * NNReal.pi else 0 := by
    intro y hy
    rw [Set.mem_Ioi] at hy
    by_cases hy1 : y < 1
    · rw [if_pos hy1]
      have hset : {z₁ : ℂ | y < g z₁} = {z₁ : ℂ | ‖z₁‖ ^ 2 < 1 - y} := by
        ext z₁
        simp only [g, Set.mem_ofPred_eq, lt_max_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; right; linarith
      rw [hset, volume_open_disk_sq _ (by linarith)]
    · rw [if_neg hy1]
      have hempty : {z₁ : ℂ | y < g z₁} = ∅ := by
        ext z₁
        simp only [g, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, max_le_iff]
        exact ⟨hy.le, by linarith [sq_nonneg ‖z₁‖]⟩
      rw [hempty, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_lt]
  have h1 : (∫⁻ y in Set.Ioi (0 : ℝ), if y < 1 then ENNReal.ofReal (1 - y) * NNReal.pi else 0) =
      (∫⁻ y in Set.Ioo 0 1, ENNReal.ofReal (1 - y)) * NNReal.pi := by
    have hcongr : Set.EqOn (fun y => if y < 1 then ENNReal.ofReal (1 - y) * NNReal.pi else 0)
        (Set.indicator (Set.Ioo 0 1) (fun y => ENNReal.ofReal (1 - y) * NNReal.pi)) (Set.Ioi 0) := by
      intro y hy; rw [Set.mem_Ioi] at hy
      by_cases hy1 : y < 1 <;> simp [hy1, hy]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      lintegral_mul_const _ (by fun_prop)]
  rw [h1]
  have hint : ∫ y in Set.Ioo (0 : ℝ) 1, (1 - y) = 1 / 2 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => x - x ^ 2 / 2) (1 - y) y := by
      intro y _
      have h := (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)
      have hderiv : (1 : ℝ) - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2 = 1 - y := by norm_num
      exact hderiv ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have h2 : ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - y) = ENNReal.ofReal (1 / 2) := by
    rw [← hint, ← ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact sub_nonneg.mpr hy.2.le
  rw [h2]; ring

lemma volume_b4_cone (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    volume {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ ^ 2 ≤ s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)} =
      ENNReal.ofReal (s / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
  set S : Set (ℂ × ℂ) :=
    {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ ^ 2 ≤ s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)}
  have hSm : MeasurableSet S := by
    have hm1 : Measurable (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    have hm2 : Measurable (fun p : ℂ × ℂ => ‖p.2‖ ^ 2) := by fun_prop
    have hm3 : Measurable (fun p : ℂ × ℂ => s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by fun_prop
    exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 hm3)
  have hprod : (volume : Measure (ℂ × ℂ)) = volume.prod volume := rfl
  rw [hprod, Measure.prod_apply hSm]
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have hinner : ∀ z₁ : ℂ,
      volume (Prod.mk z₁ ⁻¹' S) =
        ENNReal.ofReal (max 0 (min (1 - ‖z₁‖ ^ 2) ((s / (1 - s)) * ‖z₁‖ ^ 2))) * NNReal.pi := by
    intro z₁
    have hpre : Prod.mk z₁ ⁻¹' S =
        {z₂ : ℂ | ‖z₂‖ ^ 2 ≤ min (1 - ‖z₁‖ ^ 2) ((s / (1 - s)) * ‖z₁‖ ^ 2)} := by
      ext z₂
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, le_min_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        rw [div_mul_eq_mul_div, le_div_iff₀ hs1']
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        rw [div_mul_eq_mul_div, le_div_iff₀ hs1'] at h2
        linarith
    rw [hpre]
    by_cases hm : 0 ≤ min (1 - ‖z₁‖ ^ 2) ((s / (1 - s)) * ‖z₁‖ ^ 2)
    · rw [max_eq_right hm, volume_disk_sq _ hm]
    · push Not at hm
      have hempty : {z₂ : ℂ | ‖z₂‖ ^ 2 ≤ min (1 - ‖z₁‖ ^ 2) ((s / (1 - s)) * ‖z₁‖ ^ 2)} = ∅ := by
        ext z₂
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hm (sq_nonneg _)
      rw [hempty, measure_empty, max_eq_left hm.le, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (by fun_prop)]
  let g : ℂ → ℝ := fun z₁ => max 0 (min (1 - ‖z₁‖ ^ 2) ((s / (1 - s)) * ‖z₁‖ ^ 2))
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun _ => le_max_left _ _
  have hg_meas : AEMeasurable g volume := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt volume hg_nn hg_meas]
  have hmeas_lt : ∀ y ∈ Set.Ioi (0 : ℝ),
      volume {z₁ : ℂ | y < g z₁} =
        if y < s then ENNReal.ofReal (1 - y / s) * NNReal.pi else 0 := by
    intro y hy
    rw [Set.mem_Ioi] at hy
    by_cases hys : y < s
    · rw [if_pos hys]
      have hs0' : 0 < s := lt_trans hy hys
      have hc0 : 0 < s / (1 - s) := div_pos hs0' hs1'
      have hset : {z₁ : ℂ | y < g z₁} =
          {z₁ : ℂ | ‖z₁‖ ^ 2 < 1 - y} \ {z₁ : ℂ | ‖z₁‖ ^ 2 ≤ y / (s / (1 - s))} := by
        ext z₁
        simp only [g, Set.mem_ofPred_eq, Set.mem_sdiff, lt_max_iff, lt_min_iff, not_le]
        constructor
        · rintro (hy0 | ⟨h1, h2⟩)
          · linarith
          · exact ⟨by linarith, (div_lt_iff₀' hc0).mpr h2⟩
        · rintro ⟨h1, h2⟩
          right
          exact ⟨by linarith, (div_lt_iff₀' hc0).mp h2⟩
      have hsub : {z₁ : ℂ | ‖z₁‖ ^ 2 ≤ y / (s / (1 - s))} ⊆ {z₁ : ℂ | ‖z₁‖ ^ 2 < 1 - y} := by
        intro z₁ hz₁
        simp only [Set.mem_ofPred_eq] at hz₁ ⊢
        have hlt : y / (s / (1 - s)) < 1 - y := by
          rw [div_div_eq_mul_div, div_lt_iff₀ hs0']
          nlinarith
        exact lt_of_le_of_lt hz₁ hlt
      have hm1 : MeasurableSet {z₁ : ℂ | ‖z₁‖ ^ 2 ≤ y / (s / (1 - s))} :=
        measurableSet_le (by fun_prop) measurable_const
      have hlt_top : volume {z₁ : ℂ | ‖z₁‖ ^ 2 ≤ y / (s / (1 - s))} ≠ ⊤ := by
        rw [volume_disk_sq _ (div_nonneg hy.le hc0.le)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
      rw [hset, measure_sdiff hsub hm1.nullMeasurableSet hlt_top,
        volume_open_disk_sq _ (by linarith), volume_disk_sq _ (div_nonneg hy.le hc0.le)]
      have hcalc : (1 - y) - y / (s / (1 - s)) = 1 - y / s := by field_simp; ring
      rw [← ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top),
        ← ENNReal.ofReal_sub _ (div_nonneg hy.le hc0.le), hcalc]
    · rw [if_neg hys]
      have hempty : {z₁ : ℂ | y < g z₁} = ∅ := by
        ext z₁
        simp only [g, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, max_le_iff]
        refine ⟨hy.le, ?_⟩
        simp only [min_le_iff]
        by_cases hz : ‖z₁‖ ^ 2 ≤ 1 - s
        · right
          have : (s / (1 - s)) * ‖z₁‖ ^ 2 ≤ s := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hs1']; nlinarith
          linarith
        · left; push Not at hz; linarith
      rw [hempty, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_lt]
  have h1 : (∫⁻ y in Set.Ioi (0 : ℝ), if y < s then ENNReal.ofReal (1 - y / s) * NNReal.pi else 0) =
      (∫⁻ y in Set.Ioo 0 s, ENNReal.ofReal (1 - y / s)) * NNReal.pi := by
    have hcongr : Set.EqOn (fun y => if y < s then ENNReal.ofReal (1 - y / s) * NNReal.pi else 0)
        (Set.indicator (Set.Ioo 0 s) (fun y => ENNReal.ofReal (1 - y / s) * NNReal.pi)) (Set.Ioi 0) := by
      intro y hy; rw [Set.mem_Ioi] at hy
      by_cases hys : y < s <;> simp [hys, hy]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      lintegral_mul_const _ (by fun_prop)]
  rw [h1]
  have h2 : ∫⁻ y in Set.Ioo 0 s, ENNReal.ofReal (1 - y / s) = ENNReal.ofReal (s / 2) := by
    by_cases hs_zero : s = 0
    · subst hs_zero; simp
    have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have hint : ∫ y in Set.Ioo 0 s, (1 - y / s) = s / 2 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs0'.le]
      have hd : ∀ y ∈ Set.uIcc 0 s, HasDerivAt (fun x => x - x ^ 2 / (2 * s)) (1 - y / s) y := by
        intro y _
        have h := (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (2 * s))
        have hderiv : (1 : ℝ) - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / (2 * s) = 1 - y / s := by
          norm_num; field_simp
        exact hderiv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_id.div_const s)).intervalIntegrable 0 s)]
      field_simp; ring
    rw [← hint, ← ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_const.sub (continuous_id.div_const s)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact sub_nonneg.mpr ((div_le_one hs0').mpr hy.2.le)
  rw [h2]; ring

noncomputable def eucToR4 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im]
  invFun x := !₂[⟨x 0, x 1⟩, ⟨x 2, x 3⟩]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(!₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im] : EuclideanSpace ℝ (Fin 4))‖ = ‖v‖
    have hsq : ‖(!₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsub : (‖(!₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im] : EuclideanSpace ℝ (Fin 4))‖ - ‖v‖) *
        (‖(!₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im] : EuclideanSpace ℝ (Fin 4))‖ + ‖v‖) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · linarith [norm_nonneg (!₂[(v 0).re, (v 0).im, (v 1).re, (v 1).im] : EuclideanSpace ℝ (Fin 4)), norm_nonneg v]

def eucToComplexProd (v : EuclideanSpace ℂ (Fin 2)) : ℂ × ℂ :=
  (v 0, v 1)

lemma volume_preserving_eucToComplexProd :
    MeasurePreserving eucToComplexProd volume volume := by
  have h1 := eucToR4.measurePreserving
  have h2 := PiLp.volume_preserving_ofLp (Fin 4)
  have h3 := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv (m := 2) (n := 2))).symm
  have h4 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  have h5 := (volume_preserving_piFinTwo (fun _ => ℝ)).prod (volume_preserving_piFinTwo (fun _ => ℝ))
  have h6 := Complex.volume_preserving_equiv_real_prod.symm.prod
    Complex.volume_preserving_equiv_real_prod.symm
  have hcomp : MeasurePreserving
    (Prod.map ⇑Complex.measurableEquivRealProd.symm ⇑Complex.measurableEquivRealProd.symm ∘
      Prod.map ⇑(MeasurableEquiv.piFinTwo fun _ => ℝ) ⇑(MeasurableEquiv.piFinTwo fun _ => ℝ) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm ∘ WithLp.ofLp ∘ ⇑eucToR4)
    volume volume := h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
  have hfun : eucToComplexProd =
    (Prod.map ⇑Complex.measurableEquivRealProd.symm ⇑Complex.measurableEquivRealProd.symm ∘
      Prod.map ⇑(MeasurableEquiv.piFinTwo fun _ => ℝ) ⇑(MeasurableEquiv.piFinTwo fun _ => ℝ) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm ∘ WithLp.ofLp ∘ ⇑eucToR4) := by
    ext v <;> simp [eucToComplexProd, eucToR4, Complex.measurableEquivRealProd_symm_apply,
      MeasurableEquiv.piFinTwo_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, finSumFinEquiv, Fin.addCases]
  rwa [hfun]

end VolumeComputations

section MainProof

lemma haar_cdf_sq
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    μ {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 0 1‖ ^ 2 ≤ s} = ENNReal.ofReal s := by
  have hset_eq : {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 0 1‖ ^ 2 ≤ s} =
      {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} := by
    ext U; simp only [Set.mem_ofPred_eq, unitary_norm_offdiag_eq]
  rw [hset_eq]
  let B4 : Set (EuclideanSpace ℂ (Fin 2)) := {v | ‖v‖ ≤ 1}
  let B4' : Set (EuclideanSpace ℂ (Fin 2)) := {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}
  have hB4_eq : eucToComplexProd ⁻¹' {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1} = B4 := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B4, eucToComplexProd]
    have hns : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    constructor
    · intro h; nlinarith [norm_nonneg v]
    · intro h; nlinarith [norm_nonneg v]
  have hB4_vol : volume B4 = ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
    rw [← hB4_eq, volume_preserving_eucToComplexProd.measure_preimage
      (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet, volume_b4]
  have hzero_vol : volume ({0} : Set (EuclideanSpace ℂ (Fin 2))) = 0 := by
    have h0 : eucToComplexProd ⁻¹' ({(0, 0)} : Set (ℂ × ℂ)) = {0} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eucToComplexProd, Prod.ext_iff]
      constructor
      · intro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
      · intro hv; subst hv; simp
    have hvol00 : volume ({(0, 0)} : Set (ℂ × ℂ)) = 0 := by
      have hprod00 : ({(0, 0)} : Set (ℂ × ℂ)) = ({0} : Set ℂ) ×ˢ ({0} : Set ℂ) := by
        ext ⟨a, b⟩; simp
      rw [hprod00, show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl, Measure.prod_prod,
        measure_singleton, mul_zero]
    rw [← h0, volume_preserving_eucToComplexProd.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, hvol00]
  have hB4'_eq : B4' = B4 \ {0} := by
    ext v
    simp only [B4', B4, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, norm_pos_iff, and_comm]
  have hB4'm : MeasurableSet B4' := by
    rw [hB4'_eq]
    exact (measurableSet_le (by fun_prop) measurable_const).diff (measurableSet_singleton _)
  have hB4'_vol : volume B4' = ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
    rw [hB4'_eq, measure_sdiff (by simp [B4]) (measurableSet_singleton _).nullMeasurableSet
      (by rw [hzero_vol]; exact ENNReal.zero_ne_top), hzero_vol, tsub_zero, hB4_vol]
  have hcone_eq : eucToComplexProd ⁻¹' {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧
      ‖p.2‖ ^ 2 ≤ s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)} = {v | v ∈ B4 ∧ ‖v 1‖ ^ 2 ≤ s * ‖v‖ ^ 2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B4, eucToComplexProd]
    have hns : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [← hns]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith [norm_nonneg v], h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith [norm_nonneg v], h2⟩
  have hcone_vol : volume {v : EuclideanSpace ℂ (Fin 2) | v ∈ B4' ∧ ‖v 1‖ ^ 2 ≤ s * ‖v‖ ^ 2} =
      ENNReal.ofReal (s / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
    have hdiff : {v : EuclideanSpace ℂ (Fin 2) | v ∈ B4' ∧ ‖v 1‖ ^ 2 ≤ s * ‖v‖ ^ 2} =
        {v : EuclideanSpace ℂ (Fin 2) | v ∈ B4 ∧ ‖v 1‖ ^ 2 ≤ s * ‖v‖ ^ 2} \ {0} := by
      ext v
      simp only [B4', B4, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, norm_pos_iff]
      tauto
    have hm1 : Measurable (fun v : EuclideanSpace ℂ (Fin 2) => ‖v 1‖ ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ => ℂ) 1).norm.pow 2).measurable
    have hm2 : Measurable (fun v : EuclideanSpace ℂ (Fin 2) => s * ‖v‖ ^ 2) :=
      (continuous_const.mul (continuous_norm.pow 2)).measurable
    have hsub : {0} ⊆ {v : EuclideanSpace ℂ (Fin 2) | v ∈ B4 ∧ ‖v 1‖ ^ 2 ≤ s * ‖v‖ ^ 2} := by
      intro v hv
      rw [Set.mem_singleton_iff] at hv; subst hv
      simp [B4]
    rw [hdiff, measure_sdiff hsub (measurableSet_singleton _).nullMeasurableSet
      (by rw [hzero_vol]; exact ENNReal.zero_ne_top), hzero_vol, tsub_zero,
      ← hcone_eq, volume_preserving_eucToComplexProd.measure_preimage]
    · exact volume_b4_cone s hs0 hs1
    · have hp1 : Measurable (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
        ((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_norm.comp continuous_snd).pow 2) |>.measurable
      have hp2 : Measurable (fun p : ℂ × ℂ => ‖p.2‖ ^ 2) :=
        ((continuous_norm.comp continuous_snd).pow 2).measurable
      have hp3 : Measurable (fun p : ℂ × ℂ => s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
        measurable_const.mul hp1
      exact ((measurableSet_le hp1 measurable_const).inter (measurableSet_le hp2 hp3)).nullMeasurableSet
  -- Now Fubini on μ × (volume.restrict B4')
  let E : Set (Matrix.unitaryGroup (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2)) :=
    {p | ‖(Matrix.toLpLin 2 2 p.1.1 p.2) 1‖ ^ 2 ≤ s * ‖p.2‖ ^ 2}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
        (Matrix.toLpLin 2 2 p.1.1 p.2) 1) := by
      have h0 : Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
          p.1.1 1 0 * p.2 0 + p.1.1 1 1 * p.2 1) := by
        have hc00 : Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ => p.1 1 0) :=
          (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
        have hc01 : Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ => p.1 1 1) :=
          (continuous_apply 1).comp ((continuous_apply 1).comp continuous_subtype_val)
        have hv0 : Continuous (fun v : EuclideanSpace ℂ (Fin 2) => v 0) :=
          PiLp.continuous_apply 2 (fun _ => ℂ) 0
        have hv1 : Continuous (fun v : EuclideanSpace ℂ (Fin 2) => v 1) :=
          PiLp.continuous_apply 2 (fun _ => ℂ) 1
        exact ((hc00.comp continuous_fst).mul (hv0.comp continuous_snd)).add
          ((hc01.comp continuous_fst).mul (hv1.comp continuous_snd))
      convert h0 using 1
      ext p
      simp [Matrix.toLpLin_apply]
    exact measurableSet_le (hcont.norm.pow 2).measurable
      ((continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).measurable)
  have : SigmaFinite (volume.restrict B4') := by
    have : IsFiniteMeasure (volume.restrict B4') := by
      constructor
      rw [Measure.restrict_apply_univ, hB4'_vol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    infer_instance
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict B4')
    (f := fun U v => E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v))
    (measurable_const.indicator hE_meas).aemeasurable
  have hlhs : (∫⁻ U, ∫⁻ v in B4', E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂volume ∂μ) =
      ENNReal.ofReal (s / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
    have hU : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        (∫⁻ v in B4', E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂volume) =
          ENNReal.ofReal (s / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := by
      intro U
      let L := unitaryToLinearIsometryEquiv U
      have hmp := L.measurePreserving
      have hset : (fun v => (U, v)) ⁻¹' E ∩ B4' = L ⁻¹' {w | w ∈ B4' ∧ ‖w 1‖ ^ 2 ≤ s * ‖w‖ ^ 2} := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, B4', L,
          unitaryToLinearIsometryEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hnorm : ‖Matrix.toLpLin 2 2 U.1 v‖ = ‖v‖ := L.norm_map v
        rw [hnorm]
        tauto
      have hm1 : Measurable (fun v : EuclideanSpace ℂ (Fin 2) => ‖v 1‖ ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ => ℂ) 1).norm.pow 2).measurable
      have hm2 : Measurable (fun v : EuclideanSpace ℂ (Fin 2) => s * ‖v‖ ^ 2) :=
        (continuous_const.mul (continuous_norm.pow 2)).measurable
      have hmS : MeasurableSet {w : EuclideanSpace ℂ (Fin 2) | w ∈ B4' ∧ ‖w 1‖ ^ 2 ≤ s * ‖w‖ ^ 2} :=
        hB4'm.inter (measurableSet_le hm1 hm2)
      have hmeas_pre : MeasurableSet ((fun v => (U, v)) ⁻¹' E) :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      calc (∫⁻ v in B4', E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂volume)
          = ∫⁻ v in B4', Set.indicator ((fun v => (U, v)) ⁻¹' E) (fun _ => 1) v ∂volume := rfl
        _ = volume ((fun v => (U, v)) ⁻¹' E ∩ B4') := by
            rw [lintegral_indicator hmeas_pre, lintegral_const, Measure.restrict_apply_univ,
              one_mul, Measure.restrict_apply hmeas_pre]
        _ = volume (L ⁻¹' {w | w ∈ B4' ∧ ‖w 1‖ ^ 2 ≤ s * ‖w‖ ^ 2}) := by rw [hset]
        _ = volume {w | w ∈ B4' ∧ ‖w 1‖ ^ 2 ≤ s * ‖w‖ ^ 2} :=
            hmp.measure_preimage hmS.nullMeasurableSet
        _ = ENNReal.ofReal (s / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 := hcone_vol
    simp_rw [hU, lintegral_const, measure_univ, mul_one]
  have hrhs : (∫⁻ v in B4', ∫⁻ U, E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂μ ∂volume) =
      μ {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} *
        (ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2) := by
    have hv : ∀ v ∈ B4', (∫⁻ U, E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂μ) =
        μ {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} := by
      intro v hv
      have hv_pos : 0 < ‖v‖ := hv.1
      let w : EuclideanSpace ℂ (Fin 2) := (‖v‖⁻¹ : ℂ) • v
      have hw_norm : ‖w‖ = 1 := by
        simp only [w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hv_pos]
        exact inv_mul_cancel₀ hv_pos.ne'
      obtain ⟨V, hV⟩ := exists_unitary_mulVec_e0 w hw_norm
      have hmp := measurePreserving_mul_right_haar μ V
      have hset : (fun U => (U, v)) ⁻¹' E =
          (fun U => U * V) ⁻¹' {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} := by
        ext U
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
        have hv_eq : v = (‖v‖ : ℂ) • w := by
          simp only [w, smul_smul]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
        have hlin : Matrix.toLpLin 2 2 U.1 v = (‖v‖ : ℂ) • Matrix.toLpLin 2 2 (U * V).1 !₂[1, 0] := by
          conv_lhs => rw [hv_eq, map_smul, ← hV, ← toLpLin_mul]
          rfl
        have h1 : (Matrix.toLpLin 2 2 U.1 v) 1 = (‖v‖ : ℂ) * (U * V).1 1 0 := by
          rw [hlin]
          simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_one, mul_zero, add_zero]
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos, mul_pow]
        have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      have hmeas_S : MeasurableSet {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} := by
        have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U.1 1 0) :=
          (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
        exact measurableSet_le (hcont.norm.pow 2).measurable measurable_const
      have hmeas_pre : MeasurableSet ((fun U => (U, v)) ⁻¹' E) :=
        hE_meas.preimage (measurable_id.prodMk measurable_const)
      calc (∫⁻ U, E.indicator (fun _ => (1 : ℝ≥0∞)) (U, v) ∂μ)
          = ∫⁻ U, Set.indicator ((fun U => (U, v)) ⁻¹' E) (fun _ => 1) U ∂μ := rfl
        _ = μ ((fun U => (U, v)) ⁻¹' E) := by
            rw [lintegral_indicator hmeas_pre, lintegral_const, Measure.restrict_apply_univ, one_mul]
        _ = μ ((fun U => U * V) ⁻¹' {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s}) := by rw [hset]
        _ = μ {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 1 0‖ ^ 2 ≤ s} :=
            hmp.measure_preimage hmeas_S.nullMeasurableSet
    rw [setLIntegral_congr_fun hB4'm hv, lintegral_const, Measure.restrict_apply_univ, hB4'_vol]
  rw [hlhs, hrhs] at hswap
  have hpi_ne0 : (NNReal.pi : ℝ≥0∞) ^ 2 ≠ 0 := by
    simp [NNReal.pi_ne_zero]
  have hpi_ne_top : (NNReal.pi : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hhalf_ne0 : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
  have hhalf_ne_top : ENNReal.ofReal (1 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB_ne0 : ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 ≠ 0 :=
    mul_ne_zero hhalf_ne0 hpi_ne0
  have hB_ne_top : ENNReal.ofReal (1 / 2) * (NNReal.pi : ℝ≥0∞) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top hhalf_ne_top hpi_ne_top
  have hs_eq : ENNReal.ofReal (s / 2) = ENNReal.ofReal s * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul hs0]; ring_nf
  rw [hs_eq, mul_assoc] at hswap
  exact (ENNReal.mul_left_inj hB_ne0 hB_ne_top).1 hswap.symm

lemma alphaParam_continuous : Continuous alphaParam := by
  have h01 : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U.1 0 1) :=
    (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
  exact Real.continuous_arcsin.comp h01.norm

theorem solution :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      alphaParam U ∈ Set.Icc 0 (Real.pi / 2) ∧
        (∃ β₁ β₂ β₃ : ℝ, U.1 = paramMatrix (alphaParam U) β₁ β₂ β₃) ∧
        (∀ α ∈ Set.Icc 0 (Real.pi / 2), ∀ β₁ β₂ β₃ : ℝ,
          U.1 = paramMatrix α β₁ β₂ β₃ → α = alphaParam U)) ∧
    (∀ [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
        [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
        (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ))
        [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
      Measure.map alphaParam μ =
        (volume.restrict (Set.Icc 0 (Real.pi / 2))).withDensity
          (fun t => ENNReal.ofReal (Real.sin (2 * t)))) := by
  refine ⟨unitary_param_exists_unique, ?_⟩
  intro _ _ μ _ _
  have hmeas_a : Measurable alphaParam := alphaParam_continuous.measurable
  have : IsFiniteMeasure (Measure.map alphaParam μ) := by
    have : IsProbabilityMeasure (Measure.map alphaParam μ) :=
      Measure.isProbabilityMeasure_map hmeas_a.aemeasurable
    infer_instance
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hmeas_a measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hsin_deriv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      ∫⁻ x in Set.Icc a b, ENNReal.ofReal (Real.sin (2 * x)) =
        ENNReal.ofReal (Real.sin b ^ 2 - Real.sin a ^ 2) := by
    intro a b ha hab hb
    have hint : ∫ x in a..b, Real.sin (2 * x) = Real.sin b ^ 2 - Real.sin a ^ 2 := by
      have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => Real.sin y ^ 2) (Real.sin (2 * x)) x := by
        intro x _
        have h := (Real.hasDerivAt_sin x).pow 2
        have hderiv : ((2 : ℕ) : ℝ) * Real.sin x ^ (2 - 1) * Real.cos x = Real.sin (2 * x) := by
          rw [Real.sin_two_mul]; norm_num
        exact hderiv ▸ h
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hint2 : ∫ x in Set.Ioc a b, Real.sin (2 * x) = Real.sin b ^ 2 - Real.sin a ^ 2 := by
      rw [← intervalIntegral.integral_of_le hab]; exact hint
    rw [← hint2, ← ofReal_integral_eq_lintegral_ofReal]
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith [hx.1]
      · linarith [hx.2]
  by_cases ht0 : t < 0
  · have hleft : alphaParam ⁻¹' Set.Iic t = ∅ := by
      ext U
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (unitary_param_exists_unique U).1.1
    have hright : Set.Iic t ∩ Set.Icc 0 (Real.pi / 2) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hleft, measure_empty, hright, Measure.restrict_empty, lintegral_zero_measure]
  · push Not at ht0
    by_cases htpi : t < Real.pi / 2
    · have hpre : alphaParam ⁻¹' Set.Iic t =
          {U : Matrix.unitaryGroup (Fin 2) ℂ | ‖U.1 0 1‖ ^ 2 ≤ Real.sin t ^ 2} := by
        ext U
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, alphaParam]
        have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith⟩
        constructor
        · intro h
          have h1 : ‖U.1 0 1‖ ≤ Real.sin t := by
            have hle := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [(unitary_param_exists_unique U).1.1],
                (unitary_param_exists_unique U).1.2⟩
              ⟨by linarith, htpi.le⟩ h
            simp only [alphaParam] at hle
            rwa [Real.sin_arcsin (by linarith [norm_nonneg (U.1 0 1)]) (by
              obtain ⟨h00, _⟩ := unitary_entries_sq U
              have : ‖U.1 0 1‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖U.1 0 0‖]
              nlinarith [norm_nonneg (U.1 0 1)])] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · intro h
          have h1 : ‖U.1 0 1‖ ≤ Real.sin t := by
            have hsub : (‖U.1 0 1‖ - Real.sin t) * (‖U.1 0 1‖ + Real.sin t) ≤ 0 := by nlinarith
            by_contra hgt
            push Not at hgt
            nlinarith [norm_nonneg (U.1 0 1)]
          calc Real.arcsin ‖U.1 0 1‖ ≤ Real.arcsin (Real.sin t) := Real.arcsin_le_arcsin h1
            _ = t := Real.arcsin_sin (by linarith) htpi.le
      have hsin_lt1 : Real.sin t ^ 2 < 1 := by
        have h1 : Real.sin t < 1 := by
          rw [← Real.sin_pi_div_two]
          exact Real.strictMonoOn_sin ⟨by linarith, htpi.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ htpi
        have hnn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith⟩
        nlinarith
      rw [hpre, haar_cdf_sq μ (Real.sin t ^ 2) (sq_nonneg _) hsin_lt1]
      have hinter : Set.Iic t ∩ Set.Icc 0 (Real.pi / 2) = Set.Icc 0 t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [hinter, hsin_deriv 0 t le_rfl ht0 htpi.le]
      simp
    · push Not at htpi
      have hpre : alphaParam ⁻¹' Set.Iic t = Set.univ := by
        ext U
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (unitary_param_exists_unique U).1.2 htpi
      have hinter : Set.Iic t ∩ Set.Icc 0 (Real.pi / 2) = Set.Icc 0 (Real.pi / 2) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
        intro ⟨_, h2⟩; exact le_trans h2 htpi
      rw [hpre, measure_univ, hinter, hsin_deriv 0 (Real.pi / 2) le_rfl
        (by linarith [Real.pi_pos]) le_rfl]
      simp

end MainProof

end OMA.P_mo_188049

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := OMA.P_mo_188049.solution
