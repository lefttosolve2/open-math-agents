import OMAStatements.S_arxiv_2202_10607

open OMA.S_arxiv_2202_10607

namespace OMA.Arxiv220210607Proof

/-- `(z - 1) P(z) = z^(q+1) - (1+δ) z^J + δ`. -/
theorem keyId (J q : ℕ) (δ : ℝ) (hJq : J ≤ q + 1) (z : ℂ) :
    (z - 1) * P J q δ z = z ^ (q + 1) - (1 + (δ : ℂ)) * z ^ J + δ := by
  unfold P
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ hJq]
  have g1 := geom_sum_mul z (q + 1)
  have g2 := geom_sum_mul z J
  linear_combination g1 - g2 - (δ : ℂ) * g2

/-- `f(s) > 0` beyond a root `t₀` of `f(t) = t^(q+1) - (1+δ) t^J - δ`. -/
theorem f_pos (J q : ℕ) (δ : ℝ) (hδ : 0 < δ) (hJq : J < q) (t s : ℝ) (ht : 0 < t)
    (hts : t < s) (hf : t ^ (q + 1) - (1 + δ) * t ^ J - δ = 0) :
    0 < s ^ (q + 1) - (1 + δ) * s ^ J - δ := by
  have hs : 0 < s := ht.trans hts
  obtain ⟨m, hqm⟩ : ∃ m, q + 1 = J + m := ⟨q + 1 - J, by omega⟩
  have hm : 0 < m := by omega
  rw [hqm] at hf ⊢
  have htJ : 0 < t ^ J := pow_pos ht J
  have hsJ : 0 < s ^ J := pow_pos hs J
  have hJle : t ^ J ≤ s ^ J := pow_le_pow_left₀ ht.le hts.le J
  have hmlt : t ^ m < s ^ m := pow_lt_pow_left₀ hts ht.le hm.ne'
  rw [pow_add] at hf ⊢
  -- `t^m = (1+δ) + δ/t^J`, so `s^m > (1+δ) + δ/s^J`
  have e1 : t ^ m * t ^ J = (1 + δ) * t ^ J + δ := by linarith
  have e2 : (1 + δ) * s ^ J + δ < s ^ m * s ^ J := by
    have h1 : δ * t ^ J ≤ δ * s ^ J := mul_le_mul_of_nonneg_left hJle hδ.le
    -- `δ/s^J ≤ δ/t^J` and `s^m > t^m`
    have h2 : (t ^ m - (1 + δ)) * t ^ J = δ := by linarith
    have h3 : 0 < t ^ m - (1 + δ) := by
      by_contra hc
      push Not at hc
      nlinarith
    have h4 : δ ≤ (t ^ m - (1 + δ)) * s ^ J := by
      calc δ = (t ^ m - (1 + δ)) * t ^ J := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hJle h3.le
    nlinarith
  nlinarith

end OMA.Arxiv220210607Proof

open OMA.Arxiv220210607Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_10607.main := by
  intro J q δ hJq hJ hq hδ
  set f : ℝ → ℝ := fun t => t ^ (q + 1) - (1 + δ) * t ^ J - δ with hfdef
  -- a root `t₀ > 1` of `f`
  set T : ℝ := 2 + 2 * δ
  have hT1 : 1 ≤ T := by simp only [T]; linarith
  have hf1 : f 1 < 0 := by simp only [hfdef]; norm_num; linarith
  have hfT : 0 ≤ f T := by
    simp only [hfdef]
    have hTJ : 1 ≤ T ^ J := one_le_pow₀ hT1
    have : T ^ (J + 1) ≤ T ^ (q + 1) := pow_le_pow_right₀ hT1 (by omega)
    rw [pow_succ] at this
    have : T ^ J * T = (2 + 2 * δ) * T ^ J := by simp only [T]; ring
    nlinarith
  have hcont : ContinuousOn f (Set.Icc 1 T) := by
    simp only [hfdef]; fun_prop
  obtain ⟨t₀, ⟨ht1, -⟩, ht0⟩ :=
    intermediate_value_Icc hT1 hcont ⟨hf1.le, hfT⟩
  have ht0' : t₀ ^ (q + 1) - (1 + δ) * t₀ ^ J - δ = 0 := ht0
  have ht1' : 1 < t₀ := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · rw [← h] at ht0; linarith
  have htpos : 0 < t₀ := by linarith
  have hJq1 : J ≤ q + 1 := by omega
  -- every root has modulus at most `t₀`
  have hbound : ∀ z : ℂ, P J q δ z = 0 → ‖z‖ ≤ t₀ := by
    intro z hz
    have hQ := keyId J q δ hJq1 z
    rw [hz, mul_zero] at hQ
    have e : z ^ (q + 1) = (1 + (δ : ℂ)) * z ^ J - δ := by linear_combination -hQ
    have hn : ‖z‖ ^ (q + 1) ≤ (1 + δ) * ‖z‖ ^ J + δ := by
      rw [← norm_pow, e]
      calc ‖(1 + (δ : ℂ)) * z ^ J - δ‖ ≤ ‖(1 + (δ : ℂ)) * z ^ J‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
        _ = (1 + δ) * ‖z‖ ^ J + δ := by
          rw [norm_mul, norm_pow]
          have h1 : ‖(1 + (δ : ℂ))‖ = 1 + δ := by
            rw [show (1 + (δ : ℂ)) = ((1 + δ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by linarith)]
          rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    by_contra hc
    push Not at hc
    have := f_pos J q δ hδ hJq t₀ ‖z‖ htpos hc ht0'
    linarith
  refine ⟨-t₀, by linarith, ?_, ?_, ?_⟩
  · have hQ := keyId J q δ hJq1 ((-t₀ : ℝ) : ℂ)
    have hodd1 : Odd (q + 1) := hq.add_one
    have hz : ((-t₀ : ℝ) : ℂ) ^ (q + 1) - (1 + (δ : ℂ)) * ((-t₀ : ℝ) : ℂ) ^ J + δ = 0 := by
      push_cast
      rw [hodd1.neg_pow, hJ.neg_pow]
      have : ((t₀ ^ (q + 1) - (1 + δ) * t₀ ^ J - δ : ℝ) : ℂ) = 0 := by rw [ht0']; simp
      push_cast at this
      linear_combination -this
    rw [hz] at hQ
    have hne : ((-t₀ : ℝ) : ℂ) - 1 ≠ 0 := by
      rw [show ((-t₀ : ℝ) : ℂ) - 1 = ((-t₀ - 1 : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (by linarith : -t₀ - 1 ≠ 0)
    exact (mul_eq_zero.1 hQ).resolve_left hne
  · intro z hz
    rw [neg_neg]; exact hbound z hz
  · intro ρ hρ hP
    rw [neg_neg]
    have h1 := hbound _ hP
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h1
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hQ := keyId J q δ hJq1 (ρ : ℂ)
      rw [hP, mul_zero] at hQ
      have : ((ρ ^ (q + 1) - (1 + δ) * ρ ^ J + δ : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination -hQ
      have hr : ρ ^ (q + 1) - (1 + δ) * ρ ^ J + δ = 0 := by exact_mod_cast this
      rw [h] at hr
      linarith
