import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @para1lel

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace BanachMassEstimate

private noncomputable abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

private theorem integral_continuous {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

-- The L² representation is adapted from the Parseval argument in the following source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/TernaryGoldbachConjecture.ternary_goldbach.R1.H1.R1.H2.R1.lean#L103-L110 (via LTS Wiki)
private theorem fourier_decay (f : C(UnitAddCircle, ℂ)) :
    Tendsto (fourierCoeff f) atTop (𝓝 0) := by
  have hs := (hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haar ℂ f)).summable
  simp_rw [fourierCoeff_toLp] at hs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have ht := (hs.tendsto_cofinite_zero.mono_left (atTop_le_cofinite (α := ℤ))).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

private theorem mass_le {n : ℕ} (f g : Fin n → UnitAddCircle → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∫ z, ∑ i, g i z ∂haar) ≤ (∫ z, ∑ i, f i z ∂haar) + ∑ i, ∫ z, |f i z - g i z| ∂haar := by
  rw [integral_finsetSum _ (fun i _ => integral_continuous (hg i)),
    integral_finsetSum _ (fun i _ => integral_continuous (hf i)), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hdiff : Continuous (fun z => |f i z - g i z|) := ((hf i).sub (hg i)).abs
  rw [← integral_add (integral_continuous (hf i)) (integral_continuous hdiff)]
  refine integral_mono (integral_continuous (hg i))
    (integral_continuous ((hf i).add hdiff)) (fun z => ?_)
  simpa using (show g i z ≤ f i z + |f i z - g i z| by
    linarith [neg_abs_le (f i z - g i z)])

private theorem oscillatory_mass {n : ℕ} (f : Fin n → UnitAddCircle → ℝ)
    (c : Fin n → UnitAddCircle → ℂ) (a e : ℝ)
    (hf : ∀ i, Continuous (f i)) (hc : ∀ i, Continuous (c i)) (he : 0 < e) :
    ∀ᶠ L : ℤ in atTop,
      (∫ z, ∑ i, f i z * (1 + 2 * a * (c i z * conj (fourier 1 (L • z))).re) ∂haar) <
        (∫ z, ∑ i, f i z ∂haar) + e := by
  let F (i : Fin n) : C(UnitAddCircle, ℂ) :=
    ⟨fun z => (f i z : ℂ) * c i z, (Complex.continuous_ofReal.comp (hf i)).mul (hc i)⟩
  have hdecay : Tendsto (fun L : ℤ => ∑ i, (fourierCoeff (F i) L).re) atTop (𝓝 0) := by
    have hterm (i : Fin n) : Tendsto (fun L : ℤ => (fourierCoeff (F i) L).re) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (fourier_decay (F i))
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  have hsmall : ∀ᶠ L : ℤ in atTop, 2 * a * (∑ i, (fourierCoeff (F i) L).re) < e := by
    have h : Tendsto (fun L : ℤ => 2 * a * (∑ i, (fourierCoeff (F i) L).re)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul (2 * a)
    exact h.eventually_lt tendsto_const_nhds he
  filter_upwards [hsmall] with L hL
  let G (i : Fin n) (z : UnitAddCircle) := fourier (-L) z * F i z
  have hG (i : Fin n) : Continuous (G i) := (fourier (-L)).continuous.mul (F i).continuous
  have hGre (i : Fin n) : Continuous (fun z => (G i z).re) :=
    Complex.continuous_re.comp (hG i)
  have hsplit : (∫ z, ∑ i, f i z * (1 + 2 * a * (c i z * conj (fourier 1 (L • z))).re) ∂haar) =
      (∫ z, ∑ i, f i z ∂haar) + 2 * a * ∑ i, (fourierCoeff (F i) L).re := by
    calc
      _ = ∫ z, (∑ i, f i z) + 2 * a * ∑ i, (G i z).re ∂haar := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          dsimp only
          have hchar : fourier 1 (L • z) = fourier L z := by rw [fourier_one, fourier_apply]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hre : (G i z).re = f i z * (c i z * conj (fourier 1 (L • z))).re := by
            change ((fourier (-L) z) * ((f i z : ℂ) * c i z)).re = _
            rw [hchar, ← fourier_neg]
            rw [show fourier (-L) z * ((f i z : ℂ) * c i z) =
              (f i z : ℂ) * (c i z * fourier (-L) z) by ring]
            simp [Complex.mul_re]
          rw [hre]
          ring)
      _ = _ := by
        have hsum : Continuous (fun z => ∑ i, (G i z).re) :=
          continuous_finsetSum _ (fun i _ => hGre i)
        have hbase : Integrable (fun z => ∑ i, f i z) haar :=
          integral_continuous (continuous_finsetSum _ (fun i _ => hf i))
        have hosc : Integrable (fun z => 2 * a * ∑ i, (G i z).re) haar :=
          integral_continuous (continuous_const.mul hsum)
        rw [integral_add hbase hosc, integral_const_mul,
          integral_finsetSum _ (fun i _ => integral_continuous (hGre i))]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        exact integral_re (integral_continuous (hG i))
  rw [hsplit]
  linarith

end BanachMassEstimate

theorem OMA.solution :
    OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n
  exact ⟨BanachMassEstimate.mass_le, BanachMassEstimate.oscillatory_mass⟩
