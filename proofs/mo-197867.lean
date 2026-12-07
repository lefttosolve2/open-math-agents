import OMAStatements.S_mo_197867

open OMA.S_mo_197867

private lemma sqrt3_gt_one : (1:ℝ) < Real.sqrt 3 := by
  have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma sqrt3_pos : (0:ℝ) < Real.sqrt 3 := by
  have h : (0:ℝ) < 3 := by norm_num
  exact Real.sqrt_pos.2 h

private lemma triangular_injective : Function.Injective triangular := by
  intro p q h
  have h1 : 2*(p.1:ℝ) + (p.2:ℝ) = 2*(q.1:ℝ) + (q.2:ℝ) := by
    have := congrArg Prod.fst h
    simpa [triangular] using this
  have h2 : Real.sqrt 3 * (p.2:ℝ) = Real.sqrt 3 * (q.2:ℝ) := by
    have := congrArg Prod.snd h
    simpa [triangular] using this
  have hsqrt_ne : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt sqrt3_pos
  have h2' : (p.2:ℝ) = (q.2:ℝ) := mul_left_cancel₀ hsqrt_ne h2
  have h2'' : p.2 = q.2 := by exact_mod_cast h2'
  have h1' : (p.1:ℝ) = (q.1:ℝ) := by
    have : 2*(p.1:ℝ) = 2*(q.1:ℝ) := by linarith
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) this
  have h1'' : p.1 = q.1 := by exact_mod_cast h1'
  ext <;> assumption

private lemma center_injective : Function.Injective center := by
  intro p q h
  by_cases hp : p.2 < 0
  · by_cases hq : q.2 < 0
    · have h1_raw : (center p).1 = (center q).1 := congrArg Prod.fst h
      have h2_raw : (center p).2 = (center q).2 := congrArg Prod.snd h
      simp [center, hp, hq, triangular] at h1_raw h2_raw
      apply triangular_injective
      ext
      · simp [triangular]; linarith
      · simp [triangular]; linarith
    · have h2_raw : (center p).2 = (center q).2 := congrArg Prod.snd h
      simp [center, hp, hq, triangular] at h2_raw
      have hp_le : (p.2:ℝ) ≤ -1 := by
        have : p.2 ≤ -1 := by omega
        exact_mod_cast this
      have hq_ge : (0:ℝ) ≤ (q.2:ℝ) := by
        have : 0 ≤ q.2 := by omega
        exact_mod_cast this
      have hL : Real.sqrt 3 * (p.2:ℝ) - 2 < 0 := by
        have hbound : Real.sqrt 3 * (p.2:ℝ) ≤ Real.sqrt 3 * (-1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt sqrt3_pos)
          exact hp_le
        nlinarith [sqrt3_pos]
      have hR : 0 ≤ Real.sqrt 3 * (q.2:ℝ) := by
        apply mul_nonneg (le_of_lt sqrt3_pos) hq_ge
      linarith
  · by_cases hq : q.2 < 0
    · have h2_raw : (center p).2 = (center q).2 := congrArg Prod.snd h
      simp [center, hp, hq, triangular] at h2_raw
      have hq_le : (q.2:ℝ) ≤ -1 := by
        have : q.2 ≤ -1 := by omega
        exact_mod_cast this
      have hp_ge : (0:ℝ) ≤ (p.2:ℝ) := by
        have : 0 ≤ p.2 := by omega
        exact_mod_cast this
      have hL : 0 ≤ Real.sqrt 3 * (p.2:ℝ) := by
        apply mul_nonneg (le_of_lt sqrt3_pos) hp_ge
      have hR : Real.sqrt 3 * (q.2:ℝ) - 2 < 0 := by
        have hbound : Real.sqrt 3 * (q.2:ℝ) ≤ Real.sqrt 3 * (-1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt sqrt3_pos)
          exact hq_le
        nlinarith [sqrt3_pos]
      linarith
    · have h1_raw : (center p).1 = (center q).1 := congrArg Prod.fst h
      have h2_raw : (center p).2 = (center q).2 := congrArg Prod.snd h
      simp [center, hp, hq, triangular] at h1_raw h2_raw
      apply triangular_injective
      ext
      · simp [triangular]; linarith
      · simp [triangular]; linarith

private lemma tri_dist_ge_four (a b : ℤ) (h : (a, b) ≠ (0, 0)) :
    (4:ℝ) ≤ (2 * (a:ℝ) + (b:ℝ))^2 + 3 * (b:ℝ)^2 := by
  have h_int : (4:ℤ) ≤ (2*a + b)^2 + 3*b^2 := by
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by
        intro ha
        apply h
        simp [ha]
      have ha_cases : a ≤ -1 ∨ 1 ≤ a := by omega
      have : (4:ℤ) ≤ (2*a)^2 := by
        rcases ha_cases with ha_le | ha_ge
        · nlinarith
        · nlinarith
      nlinarith
    · by_cases hb1 : b = 1 ∨ b = -1
      · rcases hb1 with rfl | rfl
        · have hpos : (1:ℤ) ≤ (2*a + 1)^2 := by
            have hne : 2*a + 1 ≠ 0 := by omega
            have hcases : 2*a + 1 ≤ -1 ∨ 1 ≤ 2*a + 1 := by omega
            rcases hcases with hle | hge
            · nlinarith
            · nlinarith
          nlinarith
        · have hpos : (1:ℤ) ≤ (2*a - 1)^2 := by
            have hne : 2*a - 1 ≠ 0 := by omega
            have hcases : 2*a - 1 ≤ -1 ∨ 1 ≤ 2*a - 1 := by omega
            rcases hcases with hle | hge
            · nlinarith
            · nlinarith
          nlinarith
      · have hb_cases : b ≤ -2 ∨ 2 ≤ b := by
          have h0 : b ≠ 0 := hb
          have h1 : b ≠ 1 := by intro heq; apply hb1; left; exact heq
          have hm1 : b ≠ -1 := by intro heq; apply hb1; right; exact heq
          omega
        have hb2 : (4:ℤ) ≤ b^2 := by
          rcases hb_cases with hle | hge
          · nlinarith
          · nlinarith
        nlinarith
  have h_real : (4:ℝ) ≤ ((2*a + b)^2 + 3*b^2 : ℤ) := by exact_mod_cast h_int
  have h_eq : ((2*a + b)^2 + 3*b^2 : ℤ) = (2*(a:ℝ) + (b:ℝ))^2 + 3*(b:ℝ)^2 := by
    push_cast
    ring
  rw [h_eq] at h_real
  exact h_real

private lemma cross_dist_gt_four (a b : ℤ) (hb : b ≤ -1) :
    (4:ℝ) < (2 * (a:ℝ) + (b:ℝ) + 1/2)^2 + (Real.sqrt 3 * (b:ℝ) - 2)^2 := by
  have hsqrt_gt1 : (1:ℝ) < Real.sqrt 3 := sqrt3_gt_one
  have hb_real : (b:ℝ) ≤ -1 := by exact_mod_cast hb
  have hb_neg : (b:ℝ) < 0 := by linarith
  have hterm : 0 < 3*(b:ℝ)^2 - 4*Real.sqrt 3*(b:ℝ) := by
    have hc : (1:ℝ) ≤ - (b:ℝ) := by linarith
    have hc2 : (1:ℝ) ≤ (-(b:ℝ))^2 := by nlinarith [sq_nonneg (-(b:ℝ) - 1), hc]
    have h_eq : 3*(b:ℝ)^2 - 4*Real.sqrt 3*(b:ℝ) = 3*(-(b:ℝ))^2 + 4*Real.sqrt 3*(-(b:ℝ)) := by ring
    rw [h_eq]
    nlinarith [hc, hc2, hsqrt_gt1]
  have h_expand : (Real.sqrt 3 * (b:ℝ) - 2)^2 = 3*(b:ℝ)^2 - 4*Real.sqrt 3*(b:ℝ) + 4 := by
    have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq_nonneg : 0 ≤ (2 * (a:ℝ) + (b:ℝ) + 1/2)^2 := sq_nonneg _
  rw [h_expand]
  linarith

private lemma sqDist_triangle (x y z : Plane) : sqDist y z ≤ 2 * (sqDist x y + sqDist x z) := by
  simp [sqDist]
  nlinarith [sq_nonneg (y.1 + z.1 - 2*x.1), sq_nonneg (y.2 + z.2 - 2*x.2)]

theorem OMA.solution : type_of% @OMA.S_mo_197867.main := by
  refine ⟨center_injective, ?_, ?_, ?_⟩
  · intro p q hpq
    rw [Set.disjoint_left]
    intro x hx hq
    simp [diskInterior] at hx hq
    have hdist_ge : (4:ℝ) ≤ sqDist (center p) (center q) := by
      by_cases hp : p.2 < 0
      · by_cases hq' : q.2 < 0
        · have h_eq : sqDist (center p) (center q) = sqDist (triangular p) (triangular q) := by
            simp [center, hp, hq', sqDist, triangular]
          rw [h_eq]
          let a : ℤ := p.1 - q.1
          let b : ℤ := p.2 - q.2
          have h_ab : (a, b) ≠ (0, 0) := by
            intro heq
            have ha : a = 0 := congrArg Prod.fst heq
            have hb : b = 0 := congrArg Prod.snd heq
            simp only [a, b] at ha hb
            apply hpq
            ext <;> omega
          have h_sq : sqDist (triangular p) (triangular q) = (2*(a:ℝ) + (b:ℝ))^2 + 3*(b:ℝ)^2 := by
            have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
            simp [sqDist, triangular, a, b]
            nlinarith [hsq3]
          rw [h_sq]
          exact tri_dist_ge_four a b h_ab
        · let a : ℤ := p.1 - q.1
          let b : ℤ := p.2 - q.2
          have hb : b ≤ -1 := by
            have hp_le : p.2 ≤ -1 := by omega
            have hq_ge : 0 ≤ q.2 := by omega
            simp only [b]; omega
          have h_sq : sqDist (center p) (center q) = (2*(a:ℝ) + (b:ℝ) + 1/2)^2 + (Real.sqrt 3 * (b:ℝ) - 2)^2 := by
            have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
            simp [sqDist, center, hp, hq', triangular, a, b]
            nlinarith [hsq3]
          rw [h_sq]
          have h_gt := cross_dist_gt_four a b hb
          linarith
      · by_cases hq' : q.2 < 0
        · let a : ℤ := q.1 - p.1
          let b : ℤ := q.2 - p.2
          have hb : b ≤ -1 := by
            have hq_le : q.2 ≤ -1 := by omega
            have hp_ge : 0 ≤ p.2 := by omega
            simp only [b]; omega
          have h_sq : sqDist (center q) (center p) = (2*(a:ℝ) + (b:ℝ) + 1/2)^2 + (Real.sqrt 3 * (b:ℝ) - 2)^2 := by
            have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
            simp [sqDist, center, hp, hq', triangular, a, b]
            nlinarith [hsq3]
          have h_gt := cross_dist_gt_four a b hb
          have h_symm : sqDist (center p) (center q) = sqDist (center q) (center p) := by
            simp [sqDist]; ring
          rw [h_symm, h_sq]
          linarith
        · have h_eq : sqDist (center p) (center q) = sqDist (triangular p) (triangular q) := by
            simp [center, hp, hq', sqDist, triangular]
          rw [h_eq]
          let a : ℤ := p.1 - q.1
          let b : ℤ := p.2 - q.2
          have h_ab : (a, b) ≠ (0, 0) := by
            intro heq
            have ha : a = 0 := congrArg Prod.fst heq
            have hb : b = 0 := congrArg Prod.snd heq
            simp only [a, b] at ha hb
            apply hpq
            ext <;> omega
          have h_sq : sqDist (triangular p) (triangular q) = (2*(a:ℝ) + (b:ℝ))^2 + 3*(b:ℝ)^2 := by
            have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
            simp [sqDist, triangular, a, b]
            nlinarith [hsq3]
          rw [h_sq]
          exact tri_dist_ge_four a b h_ab
    have h_tri := sqDist_triangle x (center p) (center q)
    nlinarith
  · intro p q hp hq
    have hq' : ¬ q.2 < 0 := by omega
    let a : ℤ := p.1 - q.1
    let b : ℤ := p.2 - q.2
    have hb : b ≤ -1 := by
      have hp_le : p.2 ≤ -1 := by omega
      simp only [b]; omega
    have h_sq : sqDist (center p) (center q) = (2*(a:ℝ) + (b:ℝ) + 1/2)^2 + (Real.sqrt 3 * (b:ℝ) - 2)^2 := by
      have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
      simp [sqDist, center, hp, hq', triangular, a, b]
      nlinarith [hsq3]
    rw [h_sq]
    exact cross_dist_gt_four a b hb
  · intro p hp d hd
    have hd_cases : d = (1,0) ∨ d = (-1,0) ∨ d = (0,1) ∨ d = (-1,1) ∨ d = (0,-1) ∨ d = (1,-1) := by
      simpa [directions] using hd
    by_cases hp_neg : p.2 < 0
    · have hp_le : p.2 ≤ -2 := by omega
      have hq_neg : p.2 + d.2 < 0 := by
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      have h_sq : sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) =
          (2*(d.1:ℝ) + (d.2:ℝ))^2 + 3*(d.2:ℝ)^2 := by
        have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
        simp [sqDist, center, hp_neg, hq_neg, triangular]
        nlinarith [hsq3]
      rw [h_sq]
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have hp_ge : 1 ≤ p.2 := by omega
      have hq_nonneg : ¬ p.2 + d.2 < 0 := by
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      have h_sq : sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) =
          (2*(d.1:ℝ) + (d.2:ℝ))^2 + 3*(d.2:ℝ)^2 := by
        have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
        simp [sqDist, center, hp_neg, hq_nonneg, triangular]
        nlinarith [hsq3]
      rw [h_sq]
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
