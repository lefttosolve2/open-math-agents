import OMAStatements.S_mo_157451
import Mathlib

open OMA.S_mo_157451
open MeasureTheory Set

/- TRUE, in the abstract formulation. Test the flow with the concave F(r) = r / (r + e). Then
H(u) q is at most 0, and G(u) u^2 = e u^2 / (u + e)^2 is at most e, so the time derivative of
Phi(t) = integral of F(u t) is at least - e sigma(X) / 2. Hence
mu(S) a / (a + e) is at most Phi(0), which is at most Phi(T) + e sigma(X) T / 2, which is at most
mu(X) C exp(-cT) / e + e sigma(X) T / 2.
Taking e = min(a, mu(S)) / (4 (sigma(X) T + 1)) and T large contradicts exponential decay. -/

lemma hv_F_deriv (ε : ℝ) (hε : 0 < ε) (r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (fun r : ℝ => r / (r + ε)) (ε / (r + ε) ^ 2) r ∧
      HasDerivAt (fun r : ℝ => ε / (r + ε) ^ 2) (-2 * ε / (r + ε) ^ 3) r := by
  have hne : r + ε ≠ 0 := by linarith
  constructor
  · have := (hasDerivAt_id' r).div ((hasDerivAt_id' r).add_const ε) hne
    exact this.congr_deriv (by ring)
  · have h2 : HasDerivAt (fun r : ℝ => (r + ε) ^ 2) (2 * (r + ε)) r := by
      have := ((hasDerivAt_id' r).add_const ε).pow 2
      exact this.congr_deriv (by norm_num)
    have := (hasDerivAt_const r ε).div h2 (pow_ne_zero 2 hne)
    exact this.congr_deriv (by
      rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hne)) (pow_ne_zero _ hne)]
      ring)

lemma hv_final (A M Sg a C c m0 T : ℝ) (hA : 0 < A) (hC : 0 < C) (hc : 0 < c) (hSg : 0 ≤ Sg)
    (hm0 : 0 < m0) (hm0a : m0 ≤ a) (hm0A : m0 ≤ A) (hM : A ≤ M)
    (hT : 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) + 1 = T)
    (P0 PT : ℝ) (h0 : A * (a / (a + m0 / (4 * (Sg * T + 1)))) ≤ P0)
    (hPT : PT ≤ C * Real.exp (-c * T) / (m0 / (4 * (Sg * T + 1))) * M)
    (hmon : P0 ≤ PT + m0 / (4 * (Sg * T + 1)) * Sg / 2 * T) : False := by
  have hMpos : 0 < M := lt_of_lt_of_le hA hM
  have hpos : 0 < 3 * A * m0 * c ^ 2 := by
    have := mul_pos (mul_pos hA hm0) (pow_pos hc 2); nlinarith
  have hnum : 0 ≤ 64 * C * M * (Sg + 1) := by
    have := mul_pos hC hMpos
    have h1 : 0 ≤ C * M * (Sg + 1) := mul_nonneg this.le (by linarith)
    nlinarith
  have hK0 : 0 ≤ 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) := div_nonneg hnum hpos.le
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hSgT : 0 ≤ Sg * T := mul_nonneg hSg hTpos.le
  have hD : 0 < 4 * (Sg * T + 1) := by linarith
  set ε := m0 / (4 * (Sg * T + 1)) with hε
  have hε0 : 0 < ε := div_pos hm0 hD
  have ha : 0 < a := lt_of_lt_of_le hm0 hm0a
  have hεa : ε ≤ a / 4 := by
    rw [hε, div_le_iff₀ hD]
    have := mul_nonneg ha.le hSgT
    nlinarith
  have hfrac : 4 / 5 ≤ a / (a + ε) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hL : 4 / 5 * A ≤ P0 := by
    have := mul_le_mul_of_nonneg_left hfrac hA.le
    linarith
  have hdrift : ε * Sg / 2 * T ≤ A / 8 := by
    have h1 : ε * (Sg * T) ≤ m0 / 4 := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ hD]
      have := mul_nonneg hm0.le hSgT
      nlinarith
    have e : ε * Sg / 2 * T = ε * (Sg * T) / 2 := by ring
    rw [e]; linarith
  have hK : 64 * C * M * (Sg + 1) < 3 * A * m0 * c ^ 2 * T := by
    have e1 : 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) * (3 * A * m0 * c ^ 2)
        = 64 * C * M * (Sg + 1) := div_mul_cancel₀ _ hpos.ne'
    have e2 : 3 * A * m0 * c ^ 2 * T = 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) * (3 * A * m0 * c ^ 2)
        + 3 * A * m0 * c ^ 2 := by rw [← hT]; ring
    rw [e2, e1]; linarith
  have hcT : 0 ≤ c * T := mul_nonneg hc.le hTpos.le
  have hexp : (c * T) ^ 2 / 2 ≤ Real.exp (c * T) := by
    have := Real.quadratic_le_exp_of_nonneg hcT
    nlinarith
  have hE : Real.exp (c * T) * Real.exp (-c * T) = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-c * T) := Real.exp_pos _
  have h32 : 0 ≤ 32 * C * M := by nlinarith
  have hkey : 32 * C * M * (Sg * T + 1) < 3 * A * m0 * Real.exp (c * T) := by
    have h1 : 32 * C * M * (Sg * T + 1) ≤ 32 * C * M * ((Sg + 1) * T) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h32
    have h2a := mul_lt_mul_of_pos_right hK hTpos
    have h2 : 32 * C * M * ((Sg + 1) * T) < 3 * A * m0 * c ^ 2 * T * T / 2 := by
      have e : 32 * C * M * ((Sg + 1) * T) = 64 * C * M * (Sg + 1) * T / 2 := by ring
      rw [e]; linarith
    have h3a := mul_le_mul_of_nonneg_left hexp (by have := mul_pos hA hm0; linarith : (0 : ℝ) ≤ 3 * A * m0)
    have h3 : 3 * A * m0 * c ^ 2 * T * T / 2 ≤ 3 * A * m0 * Real.exp (c * T) := by
      have e : 3 * A * m0 * c ^ 2 * T * T / 2 = 3 * A * m0 * ((c * T) ^ 2 / 2) := by ring
      rw [e]; exact h3a
    linarith
  have hkey2 : 32 * C * M * (Sg * T + 1) * Real.exp (-c * T) < 3 * A * m0 := by
    have h1 := mul_lt_mul_of_pos_right hkey hEpos
    have e2 : 3 * A * m0 * Real.exp (c * T) * Real.exp (-c * T) = 3 * A * m0 := by
      rw [mul_assoc (3 * A * m0), hE, mul_one]
    linarith
  have hPT' : C * Real.exp (-c * T) / ε * M = C * Real.exp (-c * T) * M * (4 * (Sg * T + 1)) / m0 := by
    rw [hε]; field_simp
  have hPT2 : PT < 3 * A / 8 := by
    rw [hPT'] at hPT
    have : C * Real.exp (-c * T) * M * (4 * (Sg * T + 1)) / m0 < 3 * A / 8 := by
      rw [div_lt_iff₀ hm0]
      have e : C * Real.exp (-c * T) * M * (4 * (Sg * T + 1)) =
          32 * C * M * (Sg * T + 1) * Real.exp (-c * T) / 8 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hm0A (by linarith : (0 : ℝ) ≤ 3 * A)
      nlinarith
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_157451.main := by
  intro X _ μ σ _ _ u q hH hnt hdec
  obtain ⟨a, ha, S, hSm, hSpos, hS⟩ := hnt
  obtain ⟨C, c, hC, hc, hb⟩ := hdec
  obtain ⟨hu, hq, hmeas, hflow⟩ := hH
  set A := μ.real S with hAdef
  set M := μ.real univ with hMdef
  set Sg := σ.real univ with hSgdef
  have hM : A ≤ M := measureReal_mono (subset_univ S)
  have hSg : 0 ≤ Sg := measureReal_nonneg
  set m0 := min a A with hm0def
  have hm0 : 0 < m0 := lt_min ha hSpos
  set T := 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) + 1 with hTdef
  have hK0 : 0 ≤ 64 * C * M * (Sg + 1) / (3 * A * m0 * c ^ 2) := by positivity
  have hT0 : 0 ≤ T := by linarith
  have hD : 0 < 4 * (Sg * T + 1) := by
    have := mul_nonneg hSg hT0; linarith
  set ε := m0 / (4 * (Sg * T + 1)) with hεdef
  have hε : 0 < ε := div_pos hm0 hD
  obtain ⟨hcont, hder⟩ := hflow (fun r => r / (r + ε)) (fun r => ε / (r + ε) ^ 2)
    (fun r => -2 * ε / (r + ε) ^ 3) (fun r hr => hv_F_deriv ε hε r hr)
  beta_reduce at hcont hder
  set L := ε * Sg / 2 with hLdef
  -- the derivative is at least -L
  have hlb : ∀ t > 0, -L ≤ -(1 / 2 : ℝ) * ((∫ x, -2 * ε / (u t x + ε) ^ 3 * q t x ∂μ) +
      ∫ x, ε / (u t x + ε) ^ 2 * (u t x) ^ 2 ∂σ) := by
    intro t ht
    have h1 : (∫ x, -2 * ε / (u t x + ε) ^ 3 * q t x ∂μ) ≤ 0 := by
      apply integral_nonpos
      intro x
      have hux := hu t ht.le x
      have hqx := hq t ht.le x
      simp only [Pi.zero_apply]
      have : -2 * ε / (u t x + ε) ^ 3 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg this hqx
    have h2 : (∫ x, ε / (u t x + ε) ^ 2 * (u t x) ^ 2 ∂σ) ≤ ε * Sg := by
      have hn := norm_integral_le_of_norm_le_const (μ := σ)
        (f := fun x => ε / (u t x + ε) ^ 2 * (u t x) ^ 2) (C := ε) (ae_of_all _ (fun x => by
          have hux := hu t ht.le x
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
            div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) hε.le))
      exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hn)
    rw [hLdef]
    nlinarith
  -- Psi = Phi + L t is monotone on [0, T]
  have hdd : ∀ t > 0, HasDerivAt (fun t => (∫ x, u t x / (u t x + ε) ∂μ) + L * t)
      (-(1 / 2 : ℝ) * ((∫ x, -2 * ε / (u t x + ε) ^ 3 * q t x ∂μ) +
        ∫ x, ε / (u t x + ε) ^ 2 * (u t x) ^ 2 ∂σ) + L * 1) t := fun t ht =>
    (hder t ht).add ((hasDerivAt_id' t).const_mul L)
  have hmono : MonotoneOn (fun t => (∫ x, u t x / (u t x + ε) ∂μ) + L * t) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact (hcont.mono Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      intro t ht
      exact (hdd t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdd t ht.1).deriv]
      have := hlb t ht.1
      linarith
  have hmon := hmono (left_mem_Icc.2 hT0) (right_mem_Icc.2 hT0) hT0
  simp only [mul_zero, add_zero] at hmon
  -- lower bound at time 0
  have hint0 : Integrable (fun x => u 0 x / (u 0 x + ε)) μ := by
    refine Integrable.of_bound (((hmeas 0 le_rfl).div ((hmeas 0 le_rfl).add_const ε)).aestronglyMeasurable) 1
      (ae_of_all _ (fun x => ?_))
    have hux := hu 0 le_rfl x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have h0 : A * (a / (a + ε)) ≤ ∫ x, u 0 x / (u 0 x + ε) ∂μ := by
    have hind := integral_mono ((integrable_const (a / (a + ε))).indicator hSm) hint0 (fun x => by
      have hux := hu 0 le_rfl x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx]
        have hax := hS x hx
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · simp only [indicator_of_notMem hx]
        positivity)
    rw [integral_indicator_const _ hSm, smul_eq_mul] at hind
    exact hind
  -- upper bound at time T
  have hTb : (∫ x, u T x / (u T x + ε) ∂μ) ≤ C * Real.exp (-c * T) / ε * M := by
    have hn := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => u T x / (u T x + ε)) (C := C * Real.exp (-c * T) / ε) (ae_of_all _ (fun x => by
        have hux := hu T hT0 x
        have hbx := hb T hT0 x
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc u T x / (u T x + ε) ≤ u T x / ε := div_le_div_of_nonneg_left hux hε (by linarith)
          _ ≤ C * Real.exp (-c * T) / ε := div_le_div_of_nonneg_right hbx hε.le))
    exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hn)
  exact hv_final A M Sg a C c m0 T hSpos hC hc hSg hm0 (min_le_left _ _) (min_le_right _ _) hM
    hTdef.symm _ _ h0 hTb hmon
