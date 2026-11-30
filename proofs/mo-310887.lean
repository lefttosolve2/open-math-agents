import OMAStatements.S_mo_310887

/-!
Proof for `mo-310887`: radial gap ratio for strongly convex smooth functions.

Since `0` is a global minimizer and `f` is `β`-smooth, `p 0 = 0`, so
  `α / 2 * ‖y‖^2 ≤ f y - f 0 ≤ β / 2 * ‖y‖^2`.
Taking the convex combination `(1 - r) * [bound at (r•y, 0)] + r * [bound at (r•y, y)]`
cancels the gradient term `p (r•y) y` identically and yields, with `L = f y₁ - f 0 = f y₂ - f 0 > 0`,
`M = f (r₁•y₁) - f 0 = f (r₂•y₂) - f 0`, `gᵢ = 1 - rᵢ ∈ [0, 1]`, and `κ = β / α ≥ 1`:
  `g₁ * (1 + (1 / κ) * (1 - g₁)) ≤ (L - M) / L ≤ g₂ * (1 + κ * (1 - g₂))`.
Since `(κ * g₂) * (1 + (1 / κ) * (1 - κ * g₂)) = g₂ * (1 + κ * (1 - g₂))` and
`x ↦ x * (1 + (1 / κ) * (1 - x))` is strictly increasing on `[0, 1]`, we conclude `g₁ ≤ κ * g₂`,
and symmetrically `g₂ ≤ κ * g₁`.
-/

namespace OMA_mo_310887

private lemma grad_zero_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : E → E →L[ℝ] ℝ) (β : ℝ) (hβ : 0 < β)
    (hmin : ∀ x, f 0 ≤ f x)
    (hupper : ∀ x y, f y ≤ f x + p x (y - x) + β / 2 * ‖y - x‖ ^ 2) :
    ∀ v : E, p 0 v = 0 := by
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := -(p 0 v) / (β * ‖v‖ ^ 2)
    have h1 := hmin (t • v)
    have h2 := hupper 0 (t • v)
    simp only [sub_zero, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    have h3 : 0 ≤ t * p 0 v + β / 2 * (t ^ 2 * ‖v‖ ^ 2) := by linarith
    have hden : β * ‖v‖ ^ 2 > 0 := by positivity
    have hcalc : t * p 0 v + β / 2 * (t ^ 2 * ‖v‖ ^ 2) = -(p 0 v) ^ 2 / (2 * (β * ‖v‖ ^ 2)) := by
      dsimp only [t]
      field_simp [ne_of_gt hden]
      ring
    rw [hcalc] at h3
    have hsq_le : (p 0 v) ^ 2 ≤ 0 := by
      have : 0 ≤ -(p 0 v) ^ 2 := by
        have := mul_nonneg h3 (show (0 : ℝ) ≤ 2 * (β * ‖v‖ ^ 2) by positivity)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

private lemma one_side {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : E → E →L[ℝ] ℝ) (α β : ℝ)
    (hα : 0 < α) (hαβ : α ≤ β)
    (hmin : ∀ x, f 0 ≤ f x)
    (hquad : ∀ x y,
      f x + p x (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
      f y ≤ f x + p x (y - x) + β / 2 * ‖y - x‖ ^ 2)
    (y₁ y₂ : E) (r₁ r₂ : ℝ)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1)
    (hfr : f (r₁ • y₁) = f (r₂ • y₂)) (hfy : f y₁ = f y₂) :
    1 - r₁ ≤ (β / α) * (1 - r₂) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hp0 : ∀ v : E, p 0 v = 0 :=
    grad_zero_eq_zero f p β hβ hmin (fun x y => (hquad x y).2)
  set L : ℝ := f y₁ - f 0
  set M : ℝ := f (r₁ • y₁) - f 0
  have hL_eq : f y₂ - f 0 = L := by simp [L, hfy]
  have hM_eq : f (r₂ • y₂) - f 0 = M := by simp [M, hfr]
  have hL_le1 : L ≤ β / 2 * ‖y₁‖ ^ 2 := by
    have h := (hquad 0 y₁).2
    simp only [sub_zero, hp0 y₁, add_zero] at h
    linarith
  have hL_ge1 : α / 2 * ‖y₁‖ ^ 2 ≤ L := by
    have h := (hquad 0 y₁).1
    simp only [sub_zero, hp0 y₁, add_zero] at h
    linarith
  have hL_ge2 : α / 2 * ‖y₂‖ ^ 2 ≤ L := by
    have h := (hquad 0 y₂).1
    simp only [sub_zero, hp0 y₂, add_zero] at h
    linarith
  have hL_pos : 0 < L := by
    have : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁
    have : 0 < α / 2 * ‖y₁‖ ^ 2 := by positivity
    linarith
  -- Lower bound on L - M from α-strong convexity along y₁
  have hlow : (1 - r₁) * (L + α / 2 * ‖y₁‖ ^ 2 * r₁) ≤ L - M := by
    have h0 := (hquad (r₁ • y₁) 0).1
    have h1 := (hquad (r₁ • y₁) y₁).1
    have hv0 : (0 : E) - r₁ • y₁ = (-r₁) • y₁ := by rw [zero_sub, neg_smul]
    have hv1 : y₁ - r₁ • y₁ = (1 - r₁) • y₁ := by rw [sub_smul, one_smul]
    rw [hv0, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h0
    rw [hv1, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hr1_0 : 0 ≤ r₁ := hr₁.1
    have hr1_1 : 0 ≤ 1 - r₁ := by linarith [hr₁.2]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 hr1_1) (mul_le_mul_of_nonneg_left h1 hr1_0)
    have hsq_eq : (-r₁) ^ 2 = r₁ ^ 2 := neg_sq r₁
    rw [hsq_eq] at hcomb
    linarith
  -- Upper bound on L - M from β-smoothness along y₂
  have hhigh : L - M ≤ (1 - r₂) * (L + β / 2 * ‖y₂‖ ^ 2 * r₂) := by
    have h0 := (hquad (r₂ • y₂) 0).2
    have h1 := (hquad (r₂ • y₂) y₂).2
    have hv0 : (0 : E) - r₂ • y₂ = (-r₂) • y₂ := by rw [zero_sub, neg_smul]
    have hv1 : y₂ - r₂ • y₂ = (1 - r₂) • y₂ := by rw [sub_smul, one_smul]
    rw [hv0, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h0
    rw [hv1, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hr2_0 : 0 ≤ r₂ := hr₂.1
    have hr2_1 : 0 ≤ 1 - r₂ := by linarith [hr₂.2]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 hr2_1) (mul_le_mul_of_nonneg_left h1 hr2_0)
    have hsq_eq : (-r₂) ^ 2 = r₂ ^ 2 := neg_sq r₂
    rw [hsq_eq, ← hfy, ← hfr] at hcomb
    linarith
  set κ : ℝ := β / α
  have hκ_ge : 1 ≤ κ := (one_le_div hα).mpr hαβ
  have hκ_pos : 0 < κ := by linarith
  set g₁ : ℝ := 1 - r₁
  set g₂ : ℝ := 1 - r₂
  have hg1_0 : 0 ≤ g₁ := by linarith [hr₁.2]
  have hg1_1 : g₁ ≤ 1 := by linarith [hr₁.1]
  have hg2_0 : 0 ≤ g₂ := by linarith [hr₂.2]
  have hLHS : g₁ * (1 + (1 / κ) * (1 - g₁)) * L ≤ L - M := by
    have h1 : (1 / κ) * L ≤ α / 2 * ‖y₁‖ ^ 2 := by
      have : (1 / κ) * (β / 2 * ‖y₁‖ ^ 2) = α / 2 * ‖y₁‖ ^ 2 := by
        dsimp only [κ]; field_simp [ne_of_gt hα, ne_of_gt hβ]
      have h2 := mul_le_mul_of_nonneg_left hL_le1 (show (0 : ℝ) ≤ 1 / κ by positivity)
      linarith
    have h2 : L + (1 / κ) * L * r₁ ≤ L + α / 2 * ‖y₁‖ ^ 2 * r₁ := by
      nlinarith [hr₁.1]
    have h3 : g₁ * (L + (1 / κ) * L * r₁) ≤ L - M :=
      le_trans (mul_le_mul_of_nonneg_left h2 hg1_0) hlow
    have h4 : g₁ * (1 + (1 / κ) * (1 - g₁)) * L = g₁ * (L + (1 / κ) * L * r₁) := by
      dsimp only [g₁]; ring
    linarith
  have hRHS : L - M ≤ g₂ * (1 + κ * (1 - g₂)) * L := by
    have h1 : β / 2 * ‖y₂‖ ^ 2 ≤ κ * L := by
      have : κ * (α / 2 * ‖y₂‖ ^ 2) = β / 2 * ‖y₂‖ ^ 2 := by
        dsimp only [κ]; field_simp [ne_of_gt hα]
      have h2 := mul_le_mul_of_nonneg_left hL_ge2 (le_of_lt hκ_pos)
      linarith
    have h2 : L + β / 2 * ‖y₂‖ ^ 2 * r₂ ≤ L + κ * L * r₂ := by
      nlinarith [hr₂.1]
    have h3 : L - M ≤ g₂ * (L + κ * L * r₂) :=
      le_trans hhigh (mul_le_mul_of_nonneg_left h2 hg2_0)
    have h4 : g₂ * (1 + κ * (1 - g₂)) * L = g₂ * (L + κ * L * r₂) := by
      dsimp only [g₂]; ring
    linarith
  have hcmp : g₁ * (1 + (1 / κ) * (1 - g₁)) ≤ g₂ * (1 + κ * (1 - g₂)) := by
    have : g₁ * (1 + (1 / κ) * (1 - g₁)) * L ≤ g₂ * (1 + κ * (1 - g₂)) * L :=
      le_trans hLHS hRHS
    exact le_of_mul_le_mul_right this hL_pos
  -- Algebraic miracle: Q(κ * g₂) = g₂ * (1 + κ * (1 - g₂)) and Q is strictly increasing on [0, 1]
  by_contra hlt
  push_neg at hlt
  have hid : g₂ * (1 + κ * (1 - g₂)) = (κ * g₂) * (1 + (1 / κ) * (1 - κ * g₂)) := by
    field_simp [ne_of_gt hκ_pos]
    ring
  rw [hid] at hcmp
  have hdiff : g₁ * (1 + (1 / κ) * (1 - g₁)) - (κ * g₂) * (1 + (1 / κ) * (1 - κ * g₂)) =
      (g₁ - κ * g₂) * (1 + (1 / κ) * (1 - g₁ - κ * g₂)) := by ring
  have hpos1 : 0 < g₁ - κ * g₂ := by linarith
  have hsum_lt : g₁ + κ * g₂ < 2 := by linarith
  have hpos2 : 0 < 1 + (1 / κ) * (1 - g₁ - κ * g₂) := by
    have h1 : 1 / κ ≤ 1 := (div_le_one hκ_pos).mpr hκ_ge
    have h2 : (1 / κ) * (-1) < (1 / κ) * (1 - g₁ - κ * g₂) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have hprod_pos : 0 < (g₁ - κ * g₂) * (1 + (1 / κ) * (1 - g₁ - κ * g₂)) :=
    mul_pos hpos1 hpos2
  linarith

end OMA_mo_310887

theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β hα hαβ hmin _ hquad y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hfr hfy
  dsimp only
  have hg1 : ‖y₁ - r₁ • y₁‖ / ‖y₁‖ = 1 - r₁ := by
    rw [show y₁ - r₁ • y₁ = (1 - r₁) • y₁ by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr₁.2]),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy₁)]
  have hg2 : ‖y₂ - r₂ • y₂‖ / ‖y₂‖ = 1 - r₂ := by
    rw [show y₂ - r₂ • y₂ = (1 - r₂) • y₂ by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr₂.2]),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy₂)]
  rw [hg1, hg2]
  exact ⟨OMA_mo_310887.one_side f p α β hα hαβ hmin hquad y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hfr hfy,
    OMA_mo_310887.one_side f p α β hα hαβ hmin hquad y₂ y₁ r₂ r₁ hy₂ hy₁ hr₂ hr₁ hfr.symm hfy.symm⟩
