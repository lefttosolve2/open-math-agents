import OMAStatements.S_mo_461305

/-!
# Proof for MathOverflow 461305

Explicit formula and monotonicity/decay analysis for the characteristic function of a finite
convex mixture of nondegenerate centered Gaussian distributions on `ℝ`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_461305_Proof

private lemma charFun_mixture_eq {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (OMA.S_mo_461305.mixture w v) t =
      ∑ i : Fin n, (((w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ)) := by
  unfold OMA.S_mo_461305.mixture
  rw [charFun_apply_real]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I))
        (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
    intro i _
    have hint0 : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I))
        (gaussianReal 0 (v i)) := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by continuity)) 1
        (Filter.Eventually.of_forall fun x => ?_)
      have hexp : ((t : ℂ) * x * Complex.I) = (((t * x : ℝ) : ℂ) * Complex.I) := by
        push_cast
        rfl
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    exact hint0.smul_measure ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), ← charFun_apply_real,
    charFun_gaussianReal]
  have harg : (t : ℂ) * (0 : ℝ) * Complex.I - ((v i : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((-((v i : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Complex.real_smul, ← Complex.ofReal_mul]

end OMA.S_mo_461305_Proof

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [OMA.S_mo_461305_Proof.charFun_mixture_eq w v hw t, ← Complex.ofReal_sum,
      Complex.ofReal_im]
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only [OMA.S_mo_461305_Proof.charFun_mixture_eq w v hw, ← Complex.ofReal_sum,
      Complex.ofReal_re]
    have hexists : ∃ i₀ : Fin n, 0 < w i₀ := by
      by_contra hno
      have hzero : ∀ i : Fin n, w i = 0 :=
        fun i => le_antisymm (le_of_not_gt fun hi => hno ⟨i, hi⟩) (hw i)
      simp [hzero] at hsum
    obtain ⟨i₀, hi₀⟩ := hexists
    have hsq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith [ht₁.out, ht₂.out]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw i)
      have hv0 : (0 : ℝ) ≤ v i := (v i).2
      nlinarith
    · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hi₀
      have hvi₀ : (0 : ℝ) < v i₀ := hv i₀
      nlinarith
  · have hcf : charFun (OMA.S_mo_461305.mixture w v) =
        fun t => ∑ i : Fin n, (((w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ)) :=
      funext (OMA.S_mo_461305_Proof.charFun_mixture_eq w v hw)
    rw [hcf]
    rw [show (0 : ℂ) = ∑ _i : Fin n, (0 : ℂ) by simp]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hvi : (0 : ℝ) < v i := hv i
    have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hmul : Tendsto (fun t : ℝ => (v i : ℝ) / 2 * t ^ 2) atTop atTop :=
      hpow.const_mul_atTop (by positivity)
    have hneg : Tendsto (fun t : ℝ => -((v i : ℝ) * t ^ 2 / 2)) atTop atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp hmul
      refine h1.congr fun t => ?_
      dsimp [Function.comp_def]
      ring
    have hexp : Tendsto (fun t : ℝ => w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)))
        atTop (𝓝 (w i * 0)) :=
      (Real.tendsto_exp_atBot.comp hneg).const_mul (w i)
    simpa [Function.comp_def] using hexp
