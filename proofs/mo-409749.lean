import OMAStatements.S_mo_409749

open OMA.S_mo_409749
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ComplexOrder RealInnerProductSpace Topology ENNReal

namespace OMA.P_mo_409749

lemma pd_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, star (z i) * Complex.exp (- (‖x j - x i‖ : ℂ)^2 / 2) * z j := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ := stdGaussian E
  let A (v : E) (i : Fin n) := Complex.exp ((⟪v, x i⟫ : ℝ) * Complex.I) * z i
  let B (i j : Fin n) (v : E) :=
    star (z i) * Complex.exp ((⟪v, x j - x i⟫ : ℝ) * Complex.I) * z j
  have hB (i j : Fin n) : Integrable (B i j) μ := by
    apply (integrable_const (‖z i‖ * ‖z j‖)).mono'
    · dsimp [B]; fun_prop
    · exact ae_of_all _ fun v => by simp [B, norm_mul, Complex.norm_exp_ofReal_mul_I]
  have hchar (i j : Fin n) :
      star (z i) * Complex.exp (- (‖x j - x i‖ : ℂ)^2 / 2) * z j =
        ∫ v, B i j v ∂μ := by
    rw [← charFun_stdGaussian]
    simp only [B, integral_mul_const, integral_const_mul, charFun_apply, μ]
  simp_rw [hchar, ← integral_finsetSum _ (fun j _ => hB _ j)]
  rw [← integral_finsetSum]
  · have heq (v : E) : (∑ i, ∑ j, B i j v) =
         (Complex.normSq (∑ i, A v i) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [B, A, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, inner_sub_right, Complex.ofReal_sub]
      rw [show ((↑⟪v, x j⟫ - ↑⟪v, x i⟫) * Complex.I : ℂ) =
        ↑⟪v, x i⟫ * -Complex.I + ↑⟪v, x j⟫ * Complex.I by ring, Complex.exp_add]
      ring
    simp_rw [heq, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg fun v => Complex.normSq_nonneg _)
  · exact fun i _ => integrable_finsetSum _ fun j _ => hB i j

lemma pd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsPositiveDefinite (fun x : E => Complex.exp (- (‖x‖ : ℂ)^2 / 2)) := by
  intro n x z
  let S := Submodule.span ℝ (Set.range x)
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let y : Fin n → S := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  exact pd_finite n y z

end OMA.P_mo_409749

open OMA.P_mo_409749

universe u

namespace OMA.P_mo_409749

set_option maxHeartbeats 1200000 in
lemma counterexample : ¬ (∀ (X : Type u) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [T2Space X]
      [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
      (C : X → ℂ), IsPositiveDefinite C → C 0 = 1 → Continuous C →
        letI := borel (StrongDual ℝ X)
        ∃ μ : Measure (StrongDual ℝ X), IsLocallyFiniteMeasure μ ∧ μ.InnerRegular ∧
          ∀ x : X, C x = ∫ f : StrongDual ℝ X, Complex.exp (Complex.I * (f x : ℂ)) ∂μ) := by
  intro h
  let E := lp (fun _ : ULift.{u} ℕ => ℝ) 2
  let C : E → ℂ := fun x => Complex.exp (- (‖x‖ : ℂ)^2 / 2)
  have hC0 : C 0 = 1 := by simp [C]
  have hCc : Continuous C := by dsimp [C]; fun_prop
  obtain ⟨μ, _, _, hm⟩ := h E C pd hC0 hCc
  letI := borel (StrongDual ℝ E)
  letI : BorelSpace (StrongDual ℝ E) := ⟨rfl⟩
  have hone : (∫ _ : StrongDual ℝ E, (1 : ℂ) ∂μ) = 1 := by
    simpa [C] using (hm 0).symm
  have hfinite : IsFiniteMeasure μ := by
    have hi : Integrable (fun _ : StrongDual ℝ E => (1 : ℂ)) μ := by
      by_contra hn
      rw [integral_undef hn] at hone
      exact zero_ne_one hone
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  letI := hfinite
  let e (n : ℕ) : E := lp.single 2 (ULift.up n) 1
  have he (n : ℕ) : ‖e n‖ = 1 := by
    simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hweak (f : StrongDual ℝ E) : Tendsto (fun n => f (e n)) atTop (𝓝 0) := by
    let v := (InnerProductSpace.toDual ℝ E).symm f
    have hv : ∀ n, f (e n) = v (ULift.up n) := by
      intro n
      calc
        f (e n) = ⟪v, e n⟫ := (InnerProductSpace.toDual_symm_apply).symm
        _ = v (ULift.up n) := by
          change ⟪v, lp.single 2 (ULift.up n) 1⟫ = _
          rw [lp.inner_single_right]
          simp
    simp_rw [hv]
    have hs : Summable (fun n : ℕ => ‖v (ULift.up n)‖ ^ (2 : ℝ)) :=
      ((lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).comp_injective ULift.up_injective
    have ht := hs.tendsto_atTop_zero
    have ht' := Real.continuous_sqrt.continuousAt.tendsto.comp ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.rpow_two, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ht'
  have hlim : Tendsto (fun n => ∫ f : StrongDual ℝ E,
      Complex.exp (Complex.I * (f (e n) : ℂ)) ∂μ) atTop
      (𝓝 (∫ _ : StrongDual ℝ E, (1 : ℂ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      apply Continuous.aestronglyMeasurable
      fun_prop
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun f => by simp [Complex.norm_exp_I_mul_ofReal]
    · exact ae_of_all _ fun f => by
        have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (hweak f)
        simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp (ht.const_mul Complex.I)
  simp only [← hm, C, he, Complex.ofReal_one, one_pow, hone] at hlim
  have hbad : Complex.exp (-(1 : ℂ) / 2) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hr : Real.exp (-(1 : ℝ) / 2) = 1 := by
    exact_mod_cast (show Complex.exp ((-(1 : ℝ) / 2 : ℝ) : ℂ) = 1 by simpa using hbad)
  have := Real.exp_lt_one_iff.mpr (show -(1 : ℝ) / 2 < 0 by norm_num)
  linarith

end OMA.P_mo_409749

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409749.main) :=
  OMA.P_mo_409749.counterexample
