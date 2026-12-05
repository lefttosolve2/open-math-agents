import OMAStatements.S_mo_262805
import Mathlib

lemma OMA.key262805 (e d p q s : ℝ) (hed : e * d = 1) (he4 : e ^ 4 = 1 / 2 + s) (hs : s ^ 2 = p ^ 2)
    (hpq : p ^ 2 + q ^ 2 = 1) :
    e ^ 2 * q - d ^ 2 * q - (1 / 4) * d ^ 6 * (3 * p ^ 2 * q - q ^ 3) = 0 := by
  have h1 : e ^ 2 = e ^ 8 * d ^ 6 := by
    have : e ^ 8 * d ^ 6 = e ^ 2 * (e * d) ^ 6 := by ring
    rw [this, hed]; ring
  have h2 : d ^ 2 = e ^ 4 * d ^ 6 := by
    have : e ^ 4 * d ^ 6 = d ^ 2 * (e * d) ^ 4 := by ring
    rw [this, hed]; ring
  have h3 : e ^ 8 = (1 / 2 + s) ^ 2 := by rw [← he4]; ring
  rw [h1, h2, h3, he4]
  linear_combination d ^ 6 * q * hs + (1 / 4) * d ^ 6 * q * hpq

lemma OMA.imL262805 (e : ℝ) (he : 0 < e) (u : ℂ) (hu : Complex.normSq u = 1)
    (he4 : e ^ 4 = 1 / 2 + |u.re|) (z : ℂ) (hz : z ^ 2 = (e ^ 2 : ℝ) * u) :
    (z ^ 2 + (z⁻¹) ^ 2 + (1 / 4) * (z⁻¹) ^ 6).im = 0 := by
  have hi2 : (z⁻¹) ^ 2 = ((e⁻¹) ^ 2 : ℝ) * (starRingEnd ℂ) u := by
    rw [inv_pow, hz, mul_inv, Complex.inv_def u, hu]
    push_cast
    simp
  have hi6 : (z⁻¹) ^ 6 = ((e⁻¹) ^ 6 : ℝ) * ((starRingEnd ℂ) u) ^ 3 := by
    have : (z⁻¹) ^ 6 = ((z⁻¹) ^ 2) ^ 3 := by ring
    rw [this, hi2]; push_cast; ring
  rw [hz, hi2, hi6]
  obtain ⟨p, q⟩ := u
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have := hu
    simp [Complex.normSq_apply] at this
    nlinarith [this]
  have hk := OMA.key262805 e e⁻¹ p q |p| (mul_inv_cancel₀ he.ne') (by simpa using he4) (sq_abs p) hpq
  simp [pow_succ, Complex.mul_im, Complex.mul_re] at hk ⊢
  linarith [hk]

open OMA.S_mo_262805 in
lemma OMA.L262805 (z : ℂ) :
    L 6 2 (fun j => if j = 2 then 1 else if j = -2 then 1 else if j = -6 then 1 / 4 else 0) z
      = z ^ 2 + (z⁻¹) ^ 2 + (1 / 4) * (z⁻¹) ^ 6 := by
  have hI : Finset.Icc (-((6 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-6, -5, -4, -3, -2, -1, 0, 1, 2} := by
    decide
  unfold L
  rw [hI]
  simp [Finset.sum_insert]
  ring

open OMA.S_mo_262805 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262805.main) := by
  intro h
  let a : ℤ → ℝ := fun j => if j = 2 then 1 else if j = -2 then 1 else if j = -6 then 1 / 4 else 0
  let e : Circle → ℝ := fun t => Real.sqrt (Real.sqrt (1 / 2 + |((t : ℂ) ^ 2).re|))
  have he_pos : ∀ t, 0 < e t := fun t =>
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
  have he4 : ∀ t, e t ^ 4 = 1 / 2 + |((t : ℂ) ^ 2).re| := by
    intro t
    have h1 : e t ^ 2 = Real.sqrt (1 / 2 + |((t : ℂ) ^ 2).re|) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (1 / 2 + |((t : ℂ) ^ 2).re|) ^ 2 = 1 / 2 + |((t : ℂ) ^ 2).re| :=
      Real.sq_sqrt (by positivity)
    calc e t ^ 4 = (e t ^ 2) ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  let γ : Circle → ℂ := fun t => ((e t : ℝ) : ℂ) * (t : ℂ)
  have hcont : Continuous γ := by
    have : Continuous e := by fun_prop
    fun_prop
  have hnorm : ∀ t, ‖γ t‖ = e t := by
    intro t
    simp [γ, abs_of_pos (he_pos t), Circle.norm_coe]
  have hinj : Function.Injective γ := by
    intro t₁ t₂ h12
    have hn : e t₁ = e t₂ := by rw [← hnorm, ← hnorm, h12]
    have h12' : ((e t₁ : ℝ) : ℂ) * (t₁ : ℂ) = ((e t₂ : ℝ) : ℂ) * (t₂ : ℂ) := h12
    rw [hn] at h12'
    have hne : ((e t₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (he_pos t₂).ne'
    exact Circle.ext (mul_left_cancel₀ hne h12')
  have hreal : ∀ t, γ t ≠ 0 ∧ (L 6 2 a (γ t)).im = 0 := by
    intro t
    have hne : ((e t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (he_pos t).ne'
    refine ⟨mul_ne_zero hne (Circle.coe_ne_zero t), ?_⟩
    rw [OMA.L262805]
    refine OMA.imL262805 (e t) (he_pos t) ((t : ℂ) ^ 2) ?_ (he4 t) _ ?_
    · simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    · simp only [γ]; push_cast; ring
  have hval : val 6 2 a 1 0 = val 6 2 a 1 Real.pi := by
    unfold val
    rw [OMA.L262805, OMA.L262805]
    simp
    norm_num
  have h0 : (0 : ℝ) ∈ angles γ 1 := ⟨⟨le_refl _, Real.pi_pos.le⟩, Or.inl rfl⟩
  have hpi : Real.pi ∈ angles γ 1 := ⟨⟨Real.pi_pos.le, le_refl _⟩, Or.inr (Or.inl rfl)⟩
  have hρ : ∃ t₁ t₂ : Circle, ‖γ t₁‖ < 1 ∧ 1 < ‖γ t₂‖ := by
    refine ⟨Circle.exp (Real.pi / 4), 1, ?_, ?_⟩
    · rw [hnorm]
      have hre : (((Circle.exp (Real.pi / 4) : Circle) : ℂ) ^ 2).re = 0 := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul]
        have : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_mul_I]
        simp
      have h4 := he4 (Circle.exp (Real.pi / 4))
      rw [hre] at h4
      have hp := he_pos (Circle.exp (Real.pi / 4))
      by_contra hlt
      rw [not_lt] at hlt
      have : (1 : ℝ) ≤ e (Circle.exp (Real.pi / 4)) ^ 4 := one_le_pow₀ hlt
      rw [h4] at this
      norm_num at this
    · rw [hnorm]
      have h4 := he4 1
      have hp := he_pos 1
      by_contra hlt
      rw [not_lt] at hlt
      have : e 1 ^ 4 ≤ 1 := pow_le_one₀ hp.le hlt
      rw [h4] at this
      norm_num at this
  rcases h 6 2 a ⟨2, by decide, by decide, by simp [a]⟩ γ hcont hinj hreal 1 hρ with hm | hm
  · have := hm h0 hpi Real.pi_pos
    rw [hval] at this
    exact lt_irrefl _ this
  · have := hm h0 hpi Real.pi_pos
    rw [hval] at this
    exact lt_irrefl _ this
