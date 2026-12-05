import OMAStatements.S_arxiv_2503_11847
import Mathlib

open OMA.S_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpine : Real.pi ≠ 0 := hpi.ne'
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hq : 0 < t / (2 * Real.pi) := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (t / (2 * Real.pi)) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.mpr hq
  have hρne : ρ ≠ 0 := hρpos.ne'
  have hρsq : ρ ^ 2 = t / (2 * Real.pi) := by rw [hρ]; exact Real.sq_sqrt hq.le
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = (1 / (2 * Real.pi)) / (2 * ρ) := ⟨_, rfl⟩
  have hrr : ρ * r' = 1 / (4 * Real.pi) := by
    rw [hr']; field_simp; ring
  have hRt : rearRadius t = ρ := by rw [hρ]; rfl
  have hrad : HasDerivAt rearRadius r' t := by
    have h1 : HasDerivAt (fun y : ℝ => y / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id' t).div_const (2 * Real.pi)
    have h2 := h1.sqrt hq.ne'
    rw [hr', hρ]
    exact h2
  have hX : rearX t = ρ * Real.cos t := by rw [← hRt]; rfl
  have hY : rearY t = ρ * Real.sin t := by rw [← hRt]; rfl
  have hdx : deriv rearX t = r' * Real.cos t - ρ * Real.sin t := by
    have h : HasDerivAt (fun t => rearRadius t * Real.cos t)
        (r' * Real.cos t + rearRadius t * (-Real.sin t)) t :=
      hrad.mul (Real.hasDerivAt_cos t)
    have h' : deriv rearX t = r' * Real.cos t + rearRadius t * (-Real.sin t) := h.deriv
    rw [h', hRt]; ring
  have hdy : deriv rearY t = r' * Real.sin t + ρ * Real.cos t := by
    have h : HasDerivAt (fun t => rearRadius t * Real.sin t)
        (r' * Real.sin t + rearRadius t * Real.cos t) t :=
      hrad.mul (Real.hasDerivAt_sin t)
    have h' : deriv rearY t = r' * Real.sin t + rearRadius t * Real.cos t := h.deriv
    rw [h', hRt]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos t := ⟨_, rfl⟩
  obtain ⟨sn, hsn⟩ : ∃ sn : ℝ, sn = Real.sin t := ⟨_, rfl⟩
  rw [← hc] at hX
  rw [← hsn] at hY
  rw [← hc, ← hsn] at hsc hdx hdy
  have hS : (r' * c - ρ * sn) ^ 2 + (r' * sn + ρ * c) ^ 2 = r' ^ 2 + ρ ^ 2 := by
    linear_combination (r' ^ 2 + ρ ^ 2) * hsc
  have hr'sq : r' ^ 2 = 1 / (8 * Real.pi * t) := by
    have h0 : r' ^ 2 = (1 / (2 * Real.pi)) ^ 2 / (4 * ρ ^ 2) := by rw [hr']; ring
    rw [h0, hρsq]; field_simp; ring
  have hSval : r' ^ 2 + ρ ^ 2 = (1 + 4 * t ^ 2) / (8 * Real.pi * t) := by
    rw [hr'sq, hρsq]; field_simp; ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (r' ^ 2 + ρ ^ 2) := ⟨_, rfl⟩
  have hSpos : 0 < r' ^ 2 + ρ ^ 2 := by positivity
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hSpos
  have hsne : s ≠ 0 := hspos.ne'
  have hssq : s ^ 2 = r' ^ 2 + ρ ^ 2 := by rw [hs]; exact Real.sq_sqrt hSpos.le
  have hkey : (1 / (2 * Real.pi)) / s
      = Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by
    have h1 : 0 < 1 + 4 * t ^ 2 := by positivity
    have h2 : 0 < 2 * t / Real.pi := by positivity
    have hA : 0 ≤ (1 / (2 * Real.pi)) / s := by positivity
    have hB : 0 ≤ Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by positivity
    have eA : ((1 / (2 * Real.pi)) / s) ^ 2
        = (1 / (2 * Real.pi)) ^ 2 / ((1 + 4 * t ^ 2) / (8 * Real.pi * t)) := by
      rw [div_pow, hssq, hSval]
    have eB : (Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2)) ^ 2
        = (2 * t / Real.pi) / (1 + 4 * t ^ 2) := by
      rw [div_pow, Real.sq_sqrt h2.le, Real.sq_sqrt h1.le]
    rw [← sq_eq_sq₀ hA hB, eA, eB]
    field_simp
    ring
  have hinner : (ρ * c + (r' * c - ρ * sn) / s) ^ 2 + (ρ * sn + (r' * sn + ρ * c) / s) ^ 2
      = 1 + t / (2 * Real.pi) + (1 / (2 * Real.pi)) / s := by
    have e1 : (ρ * c + (r' * c - ρ * sn) / s) ^ 2 + (ρ * sn + (r' * sn + ρ * c) / s) ^ 2
        = ρ ^ 2 * (sn ^ 2 + c ^ 2) + 2 * (ρ * r') * (sn ^ 2 + c ^ 2) / s
          + ((r' * c - ρ * sn) ^ 2 + (r' * sn + ρ * c) ^ 2) / s ^ 2 := by
      ring
    rw [e1, hsc, hS, ← hssq, hrr, hρsq]
    field_simp
    ring
  simp only [frontRadius]
  rw [hdx, hdy, hX, hY, hS, ← hs, hinner, hkey]
