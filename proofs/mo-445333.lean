import OMAStatements.S_mo_445333
import Mathlib

open OMA.S_mo_445333 Complex

theorem rot (k : ℂ → ℂ) (hadd : ∀ a b, k (a + b) = k a + k b)
    (hsmul : ∀ (r : ℝ) z, k ((r : ℂ) * z) = (r : ℂ) * k z)
    (horth : ∀ z, (star z * k z).re = 0) (hlen : ∀ z, normSq (k z) = normSq z) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ z, k z = (s : ℂ) * I * z := by
  have o1 := horth 1
  have oI := horth I
  have o2 := horth (1 + I)
  have l1 := hlen 1
  have lI := hlen I
  rw [hadd] at o2
  simp [Complex.star_def] at o1 oI o2
  simp only [normSq_apply, one_re, one_im, I_re, I_im] at l1 lI
  have e1 : (k I).re = -(k 1).im := by linarith
  refine ⟨(k 1).im, by nlinarith, fun z => ?_⟩
  have hz : z = (z.re : ℂ) * 1 + (z.im : ℂ) * I := by rw [mul_one]; exact (re_add_im z).symm
  rw [hz, hadd, hsmul, hsmul]
  apply Complex.ext <;> simp [e1, o1, oI] <;> ring

theorem star_mul_self_re (z : ℂ) : (star z * z).re = normSq z := by
  simp [Complex.star_def, normSq_apply, mul_re]

theorem OMA.solution : type_of% @OMA.S_mo_445333.main := by
  intro φ μ hμ j horth hlen hcw v
  set D : ℝ := 1 - normSq μ with hDdef
  have hD : D ≠ 0 := fun h => hμ (by linarith)
  have hDc : (D : ℂ) ≠ 0 := ofReal_ne_zero.2 hD
  have hDC : ((D : ℝ) : ℂ) = 1 - (normSq μ : ℂ) := by rw [hDdef]; push_cast; ring
  let Cinv : ℂ → ℂ := fun ζ => ((D⁻¹ : ℝ) : ℂ) * (ζ - μ * star ζ)
  have cof_smul : ∀ (r : ℝ) z, coframe μ ((r : ℂ) * z) = (r : ℂ) * coframe μ z := by
    intro r z; simp only [coframe, Complex.star_def, map_mul, conj_ofReal]; ring
  have hCCinv : ∀ ζ, coframe μ (Cinv ζ) = ζ := by
    intro ζ
    simp only [Cinv]
    rw [cof_smul]
    have e : coframe μ (ζ - μ * star ζ) = (D : ℂ) * ζ := by
      rw [hDC]
      simp only [coframe, Complex.star_def, map_sub, map_mul, conj_conj]
      rw [normSq_eq_conj_mul_self]
      ring
    rw [e]; push_cast; field_simp
  have hCinvC : ∀ w, Cinv (coframe μ w) = w := by
    intro w
    simp only [Cinv]
    have e : coframe μ w - μ * star (coframe μ w) = (D : ℂ) * w := by
      rw [hDC]
      simp only [coframe, Complex.star_def, map_add, map_mul, conj_conj]
      rw [normSq_eq_conj_mul_self]
      ring
    rw [e]; push_cast; field_simp
  have hjsmul : ∀ (r : ℝ) z, j ((r : ℂ) * z) = (r : ℂ) * j z := by
    intro r z
    have := j.map_smul r z
    simpa [Complex.real_smul] using this
  let k : ℂ → ℂ := fun ζ => coframe μ (j (Cinv ζ))
  have hadd : ∀ a b, k (a + b) = k a + k b := by
    intro a b
    have e : Cinv (a + b) = Cinv a + Cinv b := by
      simp only [Cinv, star_add]; ring
    simp only [k, e, map_add, coframe, star_add]
    ring
  have hsm : ∀ (r : ℝ) z, k ((r : ℂ) * z) = (r : ℂ) * k z := by
    intro r z
    have e : Cinv ((r : ℂ) * z) = (r : ℂ) * Cinv z := by
      simp only [Cinv, Complex.star_def, map_mul, conj_ofReal]; ring
    simp only [k, e, hjsmul, cof_smul]
  have hexp : 0 < Real.exp (2 * φ) := Real.exp_pos _
  have hko : ∀ z, (star z * k z).re = 0 := by
    intro z
    have := horth (Cinv z)
    unfold metricPair at this
    rw [hCCinv] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hexp.ne'
    · exact h
  have hkl : ∀ z, normSq (k z) = normSq z := by
    intro z
    have := hlen (Cinv z)
    unfold metricPair at this
    rw [hCCinv] at this
    have := mul_left_cancel₀ hexp.ne' this
    rwa [star_mul_self_re, star_mul_self_re] at this
  obtain ⟨s, hs, hk⟩ := rot k hadd hsm hko hkl
  have hjv : ∀ w, j w = Cinv ((s : ℂ) * I * coframe μ w) := by
    intro w
    rw [← hk, ← hCinvC (j w)]
    simp only [k, hCinvC]
  have key : ∀ w, I * coframe μ w - μ * star (I * coframe μ w) =
      I * ((1 + (normSq μ : ℂ)) * w + 2 * μ * star w) := by
    intro w
    simp only [coframe, Complex.star_def, map_mul, map_add, conj_I, conj_conj]
    rw [normSq_eq_conj_mul_self]
    ring
  have hjs : ∀ w, j w = (s : ℂ) * ((D⁻¹ : ℝ) : ℂ) * (I * ((1 + (normSq μ : ℂ)) * w + 2 * μ * star w)) := by
    intro w
    rw [hjv, ← key]
    simp only [Cinv, Complex.star_def, map_mul, conj_ofReal]
    ring
  have hpos : 0 < (1 + μ.re) ^ 2 + μ.im ^ 2 := by
    rcases (eq_or_ne μ.im 0) with h | h
    · have : 1 + μ.re ≠ 0 := by
        intro h'
        apply hμ
        rw [normSq_apply, h]
        have : μ.re = -1 := by linarith
        rw [this]; norm_num
      positivity
    · positivity
  have h1 := hcw 1 one_ne_zero
  rw [hjs] at h1
  have h1' : (star (1 : ℂ) * ((s : ℂ) * ((D⁻¹ : ℝ) : ℂ) * (I * ((1 + (normSq μ : ℂ)) * 1 + 2 * μ * star 1)))).im
      = s * D⁻¹ * ((1 + μ.re) ^ 2 + μ.im ^ 2) := by
    simp [normSq_apply]
    exact Or.inl (by ring)
  rw [h1'] at h1
  rw [hjs]
  rcases mul_self_eq_one_iff.1 (by nlinarith : s * s = 1) with rfl | rfl
  · rcases lt_or_gt_of_ne hD with hDn | hDp
    · rw [abs_of_neg (by simpa [hDdef] using hDn)]
      push_cast
      field_simp
    · exfalso
      have : 0 < 1 * D⁻¹ * ((1 + μ.re) ^ 2 + μ.im ^ 2) := by
        have := inv_pos.2 hDp; positivity
      linarith
  · rcases lt_or_gt_of_ne hD with hDn | hDp
    · exfalso
      have : 0 < (-1) * D⁻¹ * ((1 + μ.re) ^ 2 + μ.im ^ 2) := by
        have := inv_lt_zero.2 hDn; nlinarith
      linarith
    · rw [abs_of_pos (by simpa [hDdef] using hDp)]
      push_cast
      field_simp
