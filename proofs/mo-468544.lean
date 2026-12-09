import OMAStatements.S_mo_468544

/- Crux
∀ (g θ E x : ℝ) (u : ℝ → ℝ),
  Real.sin (2 * x) = 1 → Real.cos (2 * x) = 0 →
  u x / 2 * kineticFactor x + potential g θ x = E →
  0 ≤ normalReaction g θ u x →
  g * Real.sin θ * x ≤ g * Real.cos θ * (a + c + 11 / 16) - E
-/

open OMA.S_mo_468544

private theorem crest_bound (g θ E x : ℝ) (u : ℝ → ℝ)
    (hsin : Real.sin (2 * x) = 1) (hcos : Real.cos (2 * x) = 0)
    (henergy : u x / 2 * kineticFactor x + potential g θ x = E)
    (hreaction : 0 ≤ normalReaction g θ u x) :
    g * Real.sin θ * x ≤ g * Real.cos θ * (a + c + 11 / 16) - E := by
  have ha : a ^ 2 = 1 / 2 := by
    unfold a
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hgap_ne : a - c ≠ 0 := by
    intro hzero
    have hac := sub_eq_zero.mp hzero
    norm_num [hac, c] at ha
  have hgap : gap x = a - c := by simp [gap, hsin]
  have hgrade : grade x = 0 := hcos
  have hvx : vx x = 0 := by simp [vx, hgrade]
  have hvy : vy x = 1 := by simp [vy, hsin, hgap, hgap_ne]
  have hcx' : cx' x = a / (a - c) := by
    rw [cx', hvy, hgap]
    field_simp [hgap_ne]
    ring
  have hcy' : cy' x = 0 := by simp [cy', hvx]
  have hcy'' : cy'' x = -(1 / 2 : ℝ) / (a - c) ^ 2 := by
    simp [cy'', hvy, hvx, hgap, c]
  have hkinetic : kineticFactor x = (11 / 16 : ℝ) / (a - c) ^ 2 := by
    rw [kineticFactor, hcx', hcy', hgap, div_pow, ha]
    ring
  have hpotential : potential g θ x = g * ((a + c) * Real.cos θ - x * Real.sin θ) := by
    simp [potential, cx, cy, hvx, hvy]
  have hnormal :
      normalReaction g θ u x = -(1 / 2 : ℝ) * u x / (a - c) ^ 2 + g * Real.cos θ := by
    rw [normalReaction, hcy'', hcy', hgrade]
    ring
  rw [hkinetic, hpotential] at henergy
  apply sub_nonneg.mp
  calc
    0 ≤ (11 / 16 : ℝ) * normalReaction g θ u x := mul_nonneg (by norm_num) hreaction
    _ = g * Real.cos θ * (a + c + 11 / 16) - E - g * Real.sin θ * x := by
      rw [← henergy, hnormal]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  intro g θ hg hθ
  rintro ⟨x₀, E, u, h⟩
  let bound := (g * Real.cos θ * (a + c + 11 / 16) - E) / (g * Real.sin θ)
  obtain ⟨n, hn⟩ := exists_nat_gt ((max x₀ bound - Real.pi / 4) / Real.pi)
  let x := Real.pi / 4 + (n : ℝ) * Real.pi
  have hlarge : max x₀ bound < x := by
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hn
    dsimp [x]
    linarith only [hmul]
  have hphase : 2 * x = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    dsimp [x]
    ring
  have hsin : Real.sin (2 * x) = 1 := by
    rw [hphase, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * x) = 0 := by
    rw [hphase, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  obtain ⟨_, _, henergy, hreaction⟩ := h x (lt_of_le_of_lt (le_max_left _ _) hlarge)
  have hupper := crest_bound g θ E x u hsin hcos henergy hreaction
  have hbound : bound < x := lt_of_le_of_lt (le_max_right _ _) hlarge
  have hlower := (div_lt_iff₀ (mul_pos hg hθ)).mp hbound
  exact (not_lt_of_ge hupper) (by simpa only [mul_comm x (g * Real.sin θ)] using hlower)
