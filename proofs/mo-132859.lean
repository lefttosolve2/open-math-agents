import OMAStatements.S_mo_132859

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_132859.main := by
  intro a b c ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hΔ : b ^ 2 < 4 * a * c
  · set s : ℝ := Real.sqrt (4 * a * c - b ^ 2)
    have hs : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
    set z₁ : ℂ := ⟨-b / (2 * a), s / (2 * a)⟩
    set z₂ : ℂ := ⟨-b / (2 * a), -s / (2 * a)⟩
    have hsum : (a : ℂ) * (z₁ + z₂) = -(b : ℂ) := by
      apply Complex.ext <;> simp [z₁, z₂]
      · field_simp; ring
      · exact Or.inr (by ring)
    have hprod : (a : ℂ) * (z₁ * z₂) = (c : ℂ) := by
      apply Complex.ext <;> simp [z₁, z₂]
      · field_simp; nlinarith [hs]
      · exact Or.inr (by ring)
    have hfac : ∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) =
        (a : ℂ) * (z - z₁) * (z - z₂) := fun z => by
      linear_combination hsum * z - hprod
    have hnorm₁ : ‖z₁‖ ^ 2 = c / a := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z₁]
      field_simp
      nlinarith [hs]
    have hnorm₂ : ‖z₂‖ ^ 2 = c / a := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z₂]
      field_simp
      nlinarith [hs]
    constructor
    · intro h
      have hz₁ : ‖z₁‖ < 1 := h z₁ (by rw [hfac]; simp)
      have hca : c / a < 1 := by
        rw [← hnorm₁]
        nlinarith [norm_nonneg z₁]
      have hlt : c < a := (div_lt_one ha).mp hca
      have hcpos : 0 < c := by nlinarith
      refine ⟨abs_lt.mpr ⟨by linarith, hlt⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · nlinarith [sq_nonneg (a - c)]
      · nlinarith [sq_nonneg (a - c)]
    · rintro ⟨hc, _⟩ z hz
      rw [hfac] at hz
      have hca : c / a < 1 := (div_lt_one ha).mpr (abs_lt.mp hc).2
      have hzz : z = z₁ ∨ z = z₂ := by
        rcases mul_eq_zero.mp hz with h1 | h2
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · exact absurd h1a ha0
          · exact Or.inl (sub_eq_zero.mp h1b)
        · exact Or.inr (sub_eq_zero.mp h2)
      rcases hzz with rfl | rfl
      · nlinarith [norm_nonneg z₁, hnorm₁, hca]
      · nlinarith [norm_nonneg z₂, hnorm₂, hca]
  · set s : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
    have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    set r₁ : ℝ := (-b + s) / (2 * a)
    set r₂ : ℝ := (-b - s) / (2 * a)
    have hrsum : a * (r₁ + r₂) = -b := by
      simp only [r₁, r₂]; field_simp; ring
    have hrprod : a * (r₁ * r₂) = c := by
      simp only [r₁, r₂]; field_simp; nlinarith [hs]
    have hfac : ∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) =
        (a : ℂ) * (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := fun z => by
      have h1 : (a : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)) = -(b : ℂ) := by exact_mod_cast hrsum
      have h2 : (a : ℂ) * ((r₁ : ℂ) * (r₂ : ℂ)) = (c : ℂ) := by exact_mod_cast hrprod
      linear_combination h1 * z - h2
    constructor
    · intro h
      have h1 : |r₁| < 1 := by
        have := h (r₁ : ℂ) (by rw [hfac]; simp)
        simpa [Complex.norm_real] using this
      have h2 : |r₂| < 1 := by
        have := h (r₂ : ℂ) (by rw [hfac]; simp)
        simpa [Complex.norm_real] using this
      obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
      obtain ⟨h2l, h2u⟩ := abs_lt.mp h2
      have hc : |c| < a := by
        rw [← hrprod, abs_mul, abs_mul, abs_of_pos ha]
        have hprod_lt : |r₁| * |r₂| < 1 := by nlinarith [abs_nonneg r₁, abs_nonneg r₂]
        nlinarith
      have hpos1 : 0 < a + b + c := by
        have : a + b + c = a * (1 - r₁) * (1 - r₂) := by linear_combination hrsum - hrprod
        rw [this]
        exact mul_pos (mul_pos ha (by linarith)) (by linarith)
      have hpos2 : 0 < a - b + c := by
        have : a - b + c = a * (1 + r₁) * (1 + r₂) := by linear_combination -hrsum - hrprod
        rw [this]
        exact mul_pos (mul_pos ha (by linarith)) (by linarith)
      exact ⟨hc, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hc, hb⟩ z hz
      obtain ⟨hcl, hcu⟩ := abs_lt.mp hc
      obtain ⟨hbl, hbu⟩ := abs_lt.mp hb
      have hs1 : s < 2 * a + b := by nlinarith [hs]
      have hs2 : s < 2 * a - b := by nlinarith [hs]
      have hr₁ : |r₁| < 1 := by
        rw [abs_lt]
        constructor
        · rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * a)]; linarith
        · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a)]; linarith
      have hr₂ : |r₂| < 1 := by
        rw [abs_lt]
        constructor
        · rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * a)]; linarith
        · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a)]; linarith
      rw [hfac] at hz
      have hzz : z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
        rcases mul_eq_zero.mp hz with h1 | h2
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · exact absurd h1a ha0
          · exact Or.inl (sub_eq_zero.mp h1b)
        · exact Or.inr (sub_eq_zero.mp h2)
      rcases hzz with rfl | rfl
      · simpa [Complex.norm_real] using hr₁
      · simpa [Complex.norm_real] using hr₂
