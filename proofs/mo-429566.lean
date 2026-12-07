import OMAStatements.S_mo_429566

set_option maxHeartbeats 4000000 in
open Set in
open OMA.S_mo_429566 in
theorem OMA.solution : type_of% @OMA.S_mo_429566.main := by
  intro m h g q₁ q₂ v₁ v₂ hm hh
  dsimp only
  set p₁ := freePredictor h g q₁ v₁ with hp₁def
  set p₂ := freePredictor h g q₂ v₂ with hp₂def
  intro hp₁ hp₂
  rw [angleChart] at hp₁ hp₂
  set δ := max 0 ((p₂ - p₁) / 2) with hδdef
  set a := p₁ + δ with hadef
  set b := p₂ - δ with hbdef
  set J := m * δ / h with hJdef

  have hδ_nonneg : 0 ≤ δ := by
    rw [hδdef]
    exact le_max_left _ _
  have hδ_ge : (p₂ - p₁) / 2 ≤ δ := by
    rw [hδdef]
    exact le_max_right _ _
  have hδ_cases : δ = 0 ∨ δ = (p₂ - p₁) / 2 := by
    rw [hδdef]
    rcases le_total 0 ((p₂ - p₁) / 2) with h | h
    · right
      exact max_eq_right h
    · left
      exact max_eq_left h

  have hba : b ≤ a := by
    rw [hadef, hbdef]
    nlinarith [hδ_ge]

  have hJ_nonneg : 0 ≤ J := by
    rw [hJdef]
    exact div_nonneg (mul_nonneg (le_of_lt hm) hδ_nonneg) (le_of_lt hh)

  have hJab : J * (a - b) = 0 := by
    rcases hδ_cases with hδ0 | hδc
    · rw [hJdef, hδ0]
      norm_num
    · have hab : a - b = 0 := by
        rw [hadef, hbdef, hδc]
        ring
      rw [hab, mul_zero]

  have hcontact : contactStep m h p₁ p₂ (a, b, J) := by
    dsimp [contactStep]
    refine ⟨?_, ?_, hba, hJ_nonneg, hJab⟩
    · rw [hadef, hJdef]
      field_simp [ne_of_gt hh]
      ring
    · rw [hbdef, hJdef]
      field_simp [ne_of_gt hh]
      ring

  have huniq : ∀ s, contactStep m h p₁ p₂ s → s = (a, b, J) := by
    rintro ⟨a', b', J'⟩ hstep
    dsimp [contactStep] at hstep
    rcases hstep with ⟨h1, h2, hba', hJ'nonneg, hJ'ab'⟩

    have hJ'eq : J' = m * (a' - p₁) / h := by
      rw [eq_div_iff (ne_of_gt hh)]
      rw [mul_comm J' h]
      exact h1.symm

    have hb' : b' - p₂ = -(a' - p₁) := by
      apply mul_left_cancel₀ (ne_of_gt hm)
      rw [h2, ← h1]
      ring
    have hb'' : b' = p₂ - (a' - p₁) := by
      linarith

    have hδ'nonneg : 0 ≤ a' - p₁ := by
      have hmul : 0 ≤ m * (a' - p₁) := by
        rw [h1]
        exact mul_nonneg (le_of_lt hh) hJ'nonneg
      by_contra hneg
      have hlt : a' - p₁ < 0 := lt_of_not_ge hneg
      have : m * (a' - p₁) < 0 := mul_neg_of_pos_of_neg hm hlt
      linarith

    have hδ'ge : (p₂ - p₁) / 2 ≤ a' - p₁ := by
      have hle : b' ≤ a' := hba'
      rw [hb''] at hle
      nlinarith

    have hδ'geδ : δ ≤ a' - p₁ := by
      rw [hδdef]
      exact max_le hδ'nonneg hδ'ge

    have hδ'eqδ : a' - p₁ = δ := by
      rcases mul_eq_zero.mp hJ'ab' with hJ'0 | hab'0
      · have hzero : m * (a' - p₁) / h = 0 := by
          rw [← hJ'eq, hJ'0]
        have hmul : m * (a' - p₁) = 0 := by
          rw [div_eq_zero_iff] at hzero
          exact hzero.resolve_right (ne_of_gt hh)
        have hδ'0 : a' - p₁ = 0 := by
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hm)
        have hδ_le_zero : δ ≤ 0 := by
          rw [hδ'0] at hδ'geδ
          exact hδ'geδ
        have hδ0 : δ = 0 := le_antisymm hδ_le_zero hδ_nonneg
        rw [hδ'0, hδ0]
      · have hδ'c : a' - p₁ = (p₂ - p₁) / 2 := by
          have hab : a' = b' := by linarith [hab'0]
          rw [hb''] at hab
          nlinarith
        have hδ_le_c : δ ≤ (p₂ - p₁) / 2 := by
          rw [hδ'c] at hδ'geδ
          exact hδ'geδ
        have hδc : δ = (p₂ - p₁) / 2 := by
          apply le_antisymm hδ_le_c
          rw [hδdef]
          exact le_max_right _ _
        rw [hδ'c, hδc]

    have ha' : a' = a := by
      rw [hadef]
      linarith [hδ'eqδ]
    have hb'eq : b' = b := by
      rw [hb'', hbdef, hδ'eqδ]
    have hJ'eqJ : J' = J := by
      rw [hJ'eq, hJdef, hδ'eqδ]
    rw [ha', hb'eq, hJ'eqJ]

  have ha_mem : a ∈ angleChart := by
    rcases hδ_cases with hδ0 | hδc
    · rw [hadef, hδ0]
      simpa [angleChart] using hp₁
    · have ha_eq : a = (p₁ + p₂) / 2 := by
        rw [hadef, hδc]
        ring
      rw [angleChart]
      constructor
      · rw [ha_eq]
        nlinarith [hp₁.1, hp₂.1]
      · rw [ha_eq]
        nlinarith [hp₁.2, hp₂.2]

  have hb_mem : b ∈ angleChart := by
    rcases hδ_cases with hδ0 | hδc
    · rw [hbdef, hδ0]
      simpa [angleChart] using hp₂
    · have hb_eq : b = (p₁ + p₂) / 2 := by
        rw [hbdef, hδc]
        ring
      rw [angleChart]
      constructor
      · rw [hb_eq]
        nlinarith [hp₁.1, hp₂.1]
      · rw [hb_eq]
        nlinarith [hp₁.2, hp₂.2]

  have ha_I : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ha_mem
  have hb_I : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := hb_mem

  have hsin_le : (bob b).1 ≤ (bob a).1 := by
    dsimp [bob]
    rcases lt_or_eq_of_le hba with hlt | heq
    · have hbI : b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨le_of_lt hb_I.1, le_of_lt hb_I.2⟩
      have haI : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨le_of_lt ha_I.1, le_of_lt ha_I.2⟩
      exact le_of_lt (Real.strictMonoOn_sin hbI haI hlt)
    · rw [heq]

  have hJsin : J * ((bob a).1 - (bob b).1) = 0 := by
    rcases mul_eq_zero.mp hJab with hJ0 | hab0
    · rw [hJ0, zero_mul]
    · have hab : a = b := by linarith [hab0]
      simp [bob, hab]

  have hEq7 : m * ((a - q₁) / h - approachVelocity h g q₁ v₁) = J := by
    rw [hJdef, hadef, hp₁def]
    dsimp [freePredictor, approachVelocity]
    field_simp [ne_of_gt hh]
    ring

  have hEq8 : m * ((b - q₂) / h - approachVelocity h g q₂ v₂) = -J := by
    rw [hJdef, hbdef, hp₂def]
    dsimp [freePredictor, approachVelocity]
    field_simp [ne_of_gt hh]
    ring

  have hderiv : ∀ q : ℝ, HasDerivAt (fun θ => -(m * g * Real.cos θ)) (m * g * Real.sin q) q := by
    intro q
    have h1 : HasDerivAt (fun θ : ℝ => m * g * Real.cos θ) (m * g * (-Real.sin q)) q :=
      (Real.hasDerivAt_cos q).const_mul (m * g)
    have h2 : HasDerivAt (fun θ : ℝ => -(m * g * Real.cos θ)) (-(m * g * (-Real.sin q))) q :=
      h1.neg
    convert h2 using 1
    ring

  have hcirc_a : (bob a).1 ^ 2 + (bob a).2 ^ 2 = 1 := by
    dsimp [bob]
    exact Real.sin_sq_add_cos_sq a

  have hcirc_b : (bob b).1 ^ 2 + (bob b).2 ^ 2 = 1 := by
    dsimp [bob]
    exact Real.sin_sq_add_cos_sq b

  have hvar : ∀ u w : ℝ, w ≤ u → kineticDistance m p₁ p₂ a b ≤ kineticDistance m p₁ p₂ u w := by
    intro u w hwu
    have hm2 : 0 ≤ m / 2 := by positivity
    have hmain : (a - p₁) ^ 2 + (b - p₂) ^ 2 ≤ (u - p₁) ^ 2 + (w - p₂) ^ 2 := by
      rcases hδ_cases with hδ0 | hδc
      · rw [hadef, hbdef, hδ0]
        nlinarith [sq_nonneg (u - p₁), sq_nonneg (w - p₂)]
      · have hp2p1 : p₂ - p₁ = 2 * δ := by linarith
        have hap : a - p₁ = δ := by rw [hadef]; ring
        have hbp : b - p₂ = -δ := by rw [hbdef]; ring
        rw [hap, hbp]
        have hXY : 2 * δ ≤ (u - p₁) + (p₂ - w) := by linarith
        have hXYpos : (0:ℝ) ≤ 2 * δ := by linarith
        have hsq : ((u - p₁) + (p₂ - w)) ^ 2 ≥ (2 * δ) ^ 2 := by
          have hmul := mul_self_le_mul_self hXYpos hXY
          nlinarith [hmul]
        have hkey : 2 * ((u - p₁) ^ 2 + (p₂ - w) ^ 2) ≥ ((u - p₁) + (p₂ - w)) ^ 2 := by
          nlinarith [sq_nonneg ((u - p₁) - (p₂ - w))]
        have hwp : (w - p₂) ^ 2 = (p₂ - w) ^ 2 := by ring
        rw [hwp]
        nlinarith [hsq, hkey]
    dsimp [kineticDistance]
    exact mul_le_mul_of_nonneg_left hmain hm2

  exact ⟨hcontact, huniq, ha_mem, hb_mem, hsin_le, hJsin, hEq7, hEq8, hderiv, hcirc_a, hcirc_b, hvar⟩
