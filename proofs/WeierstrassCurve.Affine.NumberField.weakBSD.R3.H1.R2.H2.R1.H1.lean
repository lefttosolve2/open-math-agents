import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1
-- Credit: @rpinho
-- The L-series has integer coefficients and the Gamma factor is real on the real axis, so F is
-- real on (3/2, ∞). By the identity theorem F agrees with conj ∘ F ∘ conj on the half-plane,
-- hence G agrees with conj ∘ G ∘ conj near 1, so G 1 and deriv G 1 are both real.

open Filter Set Complex
open scoped Topology ComplexConjugate

namespace OMA.BSDRealSlope

lemma lseries_ofReal (f : ℕ → ℤ) (x : ℝ) :
    ∃ r : ℝ, LSeries (fun n => (f n : ℂ)) (x : ℂ) = r := by
  refine ⟨∑' n, (if n = 0 then 0 else (f n : ℝ) / (n : ℝ) ^ x), ?_⟩
  rw [Complex.ofReal_tsum]
  unfold LSeries
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    simp [hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]

lemma gammaC_ofReal (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ Complex.Gammaℂ (x : ℂ) = r := by
  refine ⟨2 * (2 * Real.pi) ^ (-x) * Real.Gamma x, by
    have := Real.Gamma_pos_of_pos hx; positivity, ?_⟩
  rw [Complex.Gammaℂ_def, Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity)]
  push_cast; ring

theorem real_slope (d : ℕ) (L : ℂ → ℂ) (hLr : ∀ x : ℝ, ∃ r : ℝ, L x = r) (F G : ℂ → ℂ) (n : ℕ)
    (hF : AnalyticOnNhd ℂ F {s | 1 / 2 < s.re})
    (hFL : ∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ d = L s)
    (hG : AnalyticAt ℂ G 1)
    (hFG : F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z-1)^n * G z) : (logDeriv G 1).im = 0 := by
  set U : Set ℂ := {s | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hFr : ∀ x : ℝ, 3/2 < x → conj (F x) = F x := by
    intro x hx
    obtain ⟨a, ha⟩ := hLr x
    obtain ⟨b, hb0, hb⟩ := gammaC_ofReal x (by linarith)
    have hbne : Complex.Gammaℂ x ≠ 0 := by rw [hb]; exact_mod_cast hb0.ne'
    have : F x = L x * Complex.Gammaℂ x ^ d := by
      rw [← hFL x (by simpa using hx), inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hbne),
        mul_one]
    rw [this, ha, hb, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.conj_ofReal]
  have hFc : AnalyticOnNhd ℂ (conj ∘ F ∘ conj) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : conj z ∈ U := by simpa [U] using hz
    have := (hF (conj z) hz').differentiableAt.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  have hEq : EqOn F (conj ∘ F ∘ conj) U := by
    refine hF.eqOn_of_preconnected_of_frequently_eq hFc (convex_halfSpace_re_gt _).isPreconnected
      (z₀ := 2) (by simp [U]; norm_num) ?_
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (2:ℝ)) (𝓝[≠] (2:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (2:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {(2:ℝ)}ᶜ))
        simpa using this
      · simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
        exact_mod_cast ht
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (3/2:ℝ) < 2 by norm_num))] with t ht
    simp [hFr t ht]
  have h1U : ∀ᶠ z in 𝓝 (1:ℂ), z ∈ U := hU.mem_nhds (by simp [U]; norm_num)
  have hconjT : Tendsto conj (𝓝 (1:ℂ)) (𝓝 1) := by
    simpa using (Complex.continuous_conj.tendsto (1:ℂ))
  set Gc := conj ∘ G ∘ conj with hGcdef
  have hGc : AnalyticAt ℂ Gc 1 := by
    rw [analyticAt_iff_eventually_differentiableAt] at hG ⊢
    filter_upwards [hconjT.eventually hG] with z hz
    have := hz.conj_conj
    rwa [Complex.conj_conj] at this
  have hGeq : ∀ᶠ z in 𝓝[≠] (1:ℂ), G z = Gc z := by
    have h2 : ∀ᶠ z in 𝓝 (1:ℂ), (z-1)^n * G z = (z-1)^n * Gc z := by
      filter_upwards [hFG, hconjT.eventually hFG, h1U] with z hz hzc hzU
      have := hEq hzU
      simp only [Function.comp] at this hzc
      rw [← hz, this, hzc]
      simp [Gc]
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz1
    exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hz1)) hz
  have hGG : G =ᶠ[𝓝 1] Gc := (hG.eventually_eq_or_eventually_ne hGc).resolve_right
    fun h => (h.and hGeq).exists.elim fun z hz => hz.1 hz.2
  have hval : G 1 = conj (G 1) := by simpa [Gc] using hGG.eq_of_nhds
  have hder : deriv G 1 = conj (deriv G 1) := by
    calc deriv G 1 = deriv Gc 1 := hGG.deriv_eq
      _ = conj (deriv G 1) := by simp [Gc]
  rw [logDeriv_apply, ← Complex.conj_eq_iff_im, map_div₀, ← hval, ← hder]

end OMA.BSDRealSlope

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro K _ _ _ E _ F G n hF hFL hG _ hFG
  exact OMA.BSDRealSlope.real_slope _ E.LSeries
    (fun x => OMA.BSDRealSlope.lseries_ofReal E.LFunction x) F G n hF hFL hG hFG
