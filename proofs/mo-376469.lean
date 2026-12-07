import OMAStatements.S_mo_376469

/-!
# Non-openness of `SL₂(ℂ)`-orbits in `ℂ⁴` / `ℙ³` (MO 376469)

Proves `OMA.S_mo_376469.main`: since `SL₂(ℂ)` acts trivially on the last two coordinates
`(v.2.2.1, v.2.2.2)` and scalar multiplication acts diagonally, every vector `w` in `orbit v`
satisfies `a * w.2.2.1 + b * w.2.2.2 = 0` for a nonzero pair `(a, b)`, so `orbit v` lies in a
proper linear hyperplane and cannot be Euclidean open in `ℂ⁴`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376469.main := by
  intro v _
  obtain ⟨a, b, hab0, hab_sub⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      OMA.S_mo_376469.orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0} := by
    by_cases hv : v.2.2.1 = 0 ∧ v.2.2.2 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      rintro _ ⟨g, c, _, rfl⟩
      simp [OMA.S_mo_376469.act, hv.1, hv.2]
    · refine ⟨v.2.2.2, -v.2.2.1, ?_, ?_⟩
      · by_cases h2 : v.2.2.2 = 0
        · right; intro h1; apply hv; exact ⟨neg_eq_zero.mp h1, h2⟩
        · exact Or.inl h2
      · rintro _ ⟨g, c, _, rfl⟩
        change v.2.2.2 * (c * (OMA.S_mo_376469.act g v).2.2.1) +
          -v.2.2.1 * (c * (OMA.S_mo_376469.act g v).2.2.2) = 0
        simp only [OMA.S_mo_376469.act]
        ring
  refine ⟨⟨a, b, hab0, hab_sub⟩, ?_⟩
  intro hopen
  have hv_mem : v ∈ OMA.S_mo_376469.orbit v := by
    refine ⟨1, 1, one_ne_zero, ?_⟩
    simp [OMA.S_mo_376469.act]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v hv_mem
  let δ : ℝ := ε / (2 * (‖a‖ + ‖b‖ + 1))
  have hden : 0 < 2 * (‖a‖ + ‖b‖ + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  let w : ℂ × ℂ × ℂ × ℂ :=
    (v.1, v.2.1, v.2.2.1 + (δ : ℂ) * starRingEnd ℂ a, v.2.2.2 + (δ : ℂ) * starRingEnd ℂ b)
  have hw_ball : w ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    dsimp [w]
    have hda : dist (v.2.2.1 + (δ : ℂ) * starRingEnd ℂ a) v.2.2.1 < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ.le, Complex.norm_conj]
      have h1 : δ * ‖a‖ ≤ ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        have := norm_nonneg a
        have := norm_nonneg b
        nlinarith
      linarith
    have hdb : dist (v.2.2.2 + (δ : ℂ) * starRingEnd ℂ b) v.2.2.2 < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ.le, Complex.norm_conj]
      have h1 : δ * ‖b‖ ≤ ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        have := norm_nonneg a
        have := norm_nonneg b
        nlinarith
      linarith
    exact max_lt (by simpa using hε) (max_lt (by simpa using hε) (max_lt hda hdb))
  have hw_eq : a * w.2.2.1 + b * w.2.2.2 = 0 := hab_sub (hball hw_ball)
  have hv_eq : a * v.2.2.1 + b * v.2.2.2 = 0 := hab_sub hv_mem
  have hcomb : (δ : ℂ) * (a * starRingEnd ℂ a + b * starRingEnd ℂ b) = 0 := by
    dsimp [w] at hw_eq
    linear_combination hw_eq - hv_eq
  have hsq0 : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 0 :=
    (mul_eq_zero.mp hcomb).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
  have hre := congrArg Complex.re hsq0
  rw [Complex.add_re, Complex.zero_re, Complex.mul_conj, Complex.mul_conj,
    Complex.ofReal_re, Complex.ofReal_re] at hre
  have ha_sq : Complex.normSq a = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg b]) (Complex.normSq_nonneg a)
  have hb_sq : Complex.normSq b = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg a]) (Complex.normSq_nonneg b)
  rcases hab0 with ha | hb
  · exact ha (Complex.normSq_eq_zero.mp ha_sq)
  · exact hb (Complex.normSq_eq_zero.mp hb_sq)
