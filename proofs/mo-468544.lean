import OMAStatements.S_mo_468544

open OMA.S_mo_468544

namespace OMA.P_mo_468544

lemma large_crest (L : ℝ) :
    ∃ x : ℝ, L < x ∧ Real.sin (2 * x) = 1 ∧ OMA.S_mo_468544.grade x = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L / Real.pi)
  let x : ℝ := Real.pi / 4 + (n : ℝ) * Real.pi
  have hx : 2 * x = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    dsimp [x]
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · have h := (div_lt_iff₀ Real.pi_pos).mp hn
    dsimp [x]
    linarith [Real.pi_pos]
  · rw [hx, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [OMA.S_mo_468544.grade, hx, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

end OMA.P_mo_468544

theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  intro g θ hpos hspos
  rintro ⟨x₀, E, u, hu⟩
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt := Real.sqrt_nonneg 2
  have hd : 0 < a - c := by
    unfold a c
    nlinarith
  have hc : 0 < c := by norm_num [c]
  let q : ℝ := c / (a - c)^2
  let K : ℝ := (1 + c / (a - c))^2 + (3/16 : ℝ) / (a - c)^2
  let U : ℝ := g * Real.cos θ / q
  let B : ℝ := U / 2 * K + g * (a + c) * Real.cos θ
  have hq : 0 < q := by dsimp [q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hgs : 0 < g * Real.sin θ := mul_pos hpos hspos
  obtain ⟨x, hx, hsin, hgrade⟩ :=
    OMA.P_mo_468544.large_crest (max x₀ ((B - E) / (g * Real.sin θ)))
  have hx₀ : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxB : B - E < x * (g * Real.sin θ) :=
    (div_lt_iff₀ hgs).mp (lt_of_le_of_lt (le_max_right _ _) hx)
  obtain ⟨_, _, he, hr⟩ := hu x hx₀
  have hgap : gap x = a - c := by simp [gap, hsin]
  have hvx : vx x = 0 := by simp [vx, hgrade]
  have hvy : vy x = 1 := by simp [vy, hsin, hgap, hd.ne']
  have hcx : cx x = x := by simp [cx, hvx]
  have hcy : cy x = a + c := by simp [cy, hvy]
  have hcxd : cx' x = 1 + c / (a - c) := by simp [cx', hvy, hgap]
  have hcyd : cy' x = 0 := by simp [cy', hvx]
  have hcydd : cy'' x = -q := by simp [cy'', hvx, hvy, hgap, q, neg_div]
  have hkx : kineticFactor x = K := by simp [kineticFactor, hcxd, hcyd, hgap, K]
  have hreact : 0 ≤ -q * u x + g * Real.cos θ := by
    simpa [normalReaction, hgrade, hcyd, hcydd] using hr
  have hU : u x ≤ U := by
    dsimp [U]
    apply (le_div_iff₀ hq).mpr
    linarith [hreact]
  have henergy : u x / 2 * K ≤ U / 2 * K :=
    mul_le_mul_of_nonneg_right (by linarith) hK
  rw [hkx] at he
  simp only [potential, hcx, hcy] at he
  have hb : E ≤ B - x * (g * Real.sin θ) := by
    dsimp [B]
    linarith only [he, henergy]
  linarith
