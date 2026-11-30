import OMAStatements.S_mo_128399

-- Credit: @faddat

/-- AM-HM step: `s/(p+q) ≤ (s/p + s/q)/4` when `0 ≤ s ≤ p, q`. -/
theorem OMA.amhm (s p q : ℝ) (hs : 0 ≤ s) (hp : s ≤ p) (hq : s ≤ q) :
    s / (p + q) ≤ (s / p + s / q) / 4 := by
  rcases eq_or_lt_of_le hs with h | h
  · subst h; simp
  · have hp' : 0 < p := by linarith
    have hq' : 0 < q := by linarith
    rw [div_add_div _ _ hp'.ne' hq'.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg h.le (sq_nonneg (p - q)), mul_pos hp' hq']

theorem OMA.half (a b : ℝ) : a / (b / 2) = 2 * (a / b) := by
  rw [div_div_eq_mul_div]; ring

theorem OMA.grp (a b c d p : ℝ) (hp : p = a + b + c + d) :
    a / p + b / p + c / p + d / p ≤ 1 := by
  subst hp
  rw [← add_div, ← add_div, ← add_div]
  exact div_self_le_one _

/-- Weighted `K_5`: edge weights `y`, vertex degrees `p`. -/
theorem OMA.core (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 p0 p1 p2 p3 p4 : ℝ)
    (h0 : 0 ≤ y0) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4)
    (h5 : 0 ≤ y5) (h6 : 0 ≤ y6) (h7 : 0 ≤ y7) (h8 : 0 ≤ y8) (h9 : 0 ≤ y9)
    (e0 : p0 = y0 + y1 + y2 + y3) (e1 : p1 = y0 + y4 + y5 + y6)
    (e2 : p2 = y1 + y4 + y7 + y8) (e3 : p3 = y2 + y5 + y7 + y9)
    (e4 : p4 = y3 + y6 + y8 + y9) :
    y0 / (p0 + p1) + y1 / (p0 + p2) + y2 / (p0 + p3) + y3 / (p0 + p4) + y4 / (p1 + p2)
      + y5 / (p1 + p3) + y6 / (p1 + p4) + y7 / (p2 + p3) + y8 / (p2 + p4) + y9 / (p3 + p4)
      ≤ 5 / 4 := by
  have a0 := OMA.amhm y0 p0 p1 h0 (by linarith) (by linarith)
  have a1 := OMA.amhm y1 p0 p2 h1 (by linarith) (by linarith)
  have a2 := OMA.amhm y2 p0 p3 h2 (by linarith) (by linarith)
  have a3 := OMA.amhm y3 p0 p4 h3 (by linarith) (by linarith)
  have a4 := OMA.amhm y4 p1 p2 h4 (by linarith) (by linarith)
  have a5 := OMA.amhm y5 p1 p3 h5 (by linarith) (by linarith)
  have a6 := OMA.amhm y6 p1 p4 h6 (by linarith) (by linarith)
  have a7 := OMA.amhm y7 p2 p3 h7 (by linarith) (by linarith)
  have a8 := OMA.amhm y8 p2 p4 h8 (by linarith) (by linarith)
  have a9 := OMA.amhm y9 p3 p4 h9 (by linarith) (by linarith)
  have g0 := OMA.grp y0 y1 y2 y3 p0 e0
  have g1 := OMA.grp y0 y4 y5 y6 p1 e1
  have g2 := OMA.grp y1 y4 y7 y8 p2 e2
  have g3 := OMA.grp y2 y5 y7 y9 p3 e3
  have g4 := OMA.grp y3 y6 y8 y9 p4 e4
  linarith

theorem OMA.pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a / (1 + a - b) + b / (1 + b - a) ≤ a + b := by
  rcases eq_or_lt_of_le (show 0 ≤ 1 + a - b by linarith) with h1 | h1
  · have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    subst ha0; subst hb1; norm_num
  rcases eq_or_lt_of_le (show 0 ≤ 1 + b - a by linarith) with h2 | h2
  · have hb0 : b = 0 := by linarith
    have ha1 : a = 1 := by linarith
    subst hb0; subst ha1; norm_num
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (show 0 ≤ 1 - (a + b) by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_128399.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hs
    have hu : OMA.S_mo_128399.f1 (fun _ => 1 / 6) = 1 := by
      norm_num [OMA.S_mo_128399.f1]
    rw [hu]
    unfold OMA.S_mo_128399.f1
    have k0 := OMA.pair (x 0) (x 5) (hx 0) (hx 5) (by linarith [hx 1, hx 2, hx 3, hx 4])
    have k1 := OMA.pair (x 1) (x 4) (hx 1) (hx 4) (by linarith [hx 0, hx 2, hx 3, hx 5])
    have k2 := OMA.pair (x 2) (x 3) (hx 2) (hx 3) (by linarith [hx 0, hx 1, hx 4, hx 5])
    linarith
  · intro x hx hs
    have hu : OMA.S_mo_128399.f2 (fun _ => 1 / 10) = 5 / 2 := by
      norm_num [OMA.S_mo_128399.f2]
    rw [hu]
    unfold OMA.S_mo_128399.f2
    have n0 := hx 0; have n1 := hx 1; have n2 := hx 2; have n3 := hx 3; have n4 := hx 4
    have n5 := hx 5; have n6 := hx 6; have n7 := hx 7; have n8 := hx 8; have n9 := hx 9
    generalize x 0 = a0 at *
    generalize x 1 = a1 at *
    generalize x 2 = a2 at *
    generalize x 3 = a3 at *
    generalize x 4 = a4 at *
    generalize x 5 = a5 at *
    generalize x 6 = a6 at *
    generalize x 7 = a7 at *
    generalize x 8 = a8 at *
    generalize x 9 = a9 at *
    -- S_c = sum of the three neighbours of c
    obtain ⟨s0, hs0⟩ : ∃ s, s = a5 + a8 + a9 := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s, s = a4 + a7 + a9 := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ s, s = a3 + a6 + a9 := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ s, s = a2 + a7 + a8 := ⟨_, rfl⟩
    obtain ⟨s4, hs4⟩ : ∃ s, s = a1 + a6 + a8 := ⟨_, rfl⟩
    obtain ⟨s5, hs5⟩ : ∃ s, s = a0 + a6 + a7 := ⟨_, rfl⟩
    obtain ⟨s6, hs6⟩ : ∃ s, s = a2 + a4 + a5 := ⟨_, rfl⟩
    obtain ⟨s7, hs7⟩ : ∃ s, s = a1 + a3 + a5 := ⟨_, rfl⟩
    obtain ⟨s8, hs8⟩ : ∃ s, s = a0 + a3 + a4 := ⟨_, rfl⟩
    obtain ⟨s9, hs9⟩ : ∃ s, s = a0 + a1 + a2 := ⟨_, rfl⟩
    have key := OMA.core s0 s1 s3 s6 s2 s4 s7 s5 s8 s9
      (s0 + s1 + s3 + s6) (s0 + s2 + s4 + s7) (s1 + s2 + s5 + s8) (s3 + s4 + s5 + s9)
      (s6 + s7 + s8 + s9)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      rfl rfl rfl rfl rfl
    have t9 : (a0 + a1 + a2) / (1 + a0 + a1 + a2 - a9)
        = 2 * (s9 / ((s3 + s4 + s5 + s9) + (s6 + s7 + s8 + s9))) := by
      rw [show 1 + a0 + a1 + a2 - a9 = ((s3 + s4 + s5 + s9) + (s6 + s7 + s8 + s9)) / 2 by linarith,
        ← hs9, OMA.half]
    have t8 : (a0 + a3 + a4) / (1 + a0 + a3 + a4 - a8)
        = 2 * (s8 / ((s1 + s2 + s5 + s8) + (s6 + s7 + s8 + s9))) := by
      rw [show 1 + a0 + a3 + a4 - a8 = ((s1 + s2 + s5 + s8) + (s6 + s7 + s8 + s9)) / 2 by linarith,
        ← hs8, OMA.half]
    have t7 : (a1 + a3 + a5) / (1 + a1 + a3 + a5 - a7)
        = 2 * (s7 / ((s0 + s2 + s4 + s7) + (s6 + s7 + s8 + s9))) := by
      rw [show 1 + a1 + a3 + a5 - a7 = ((s0 + s2 + s4 + s7) + (s6 + s7 + s8 + s9)) / 2 by linarith,
        ← hs7, OMA.half]
    have t6 : (a2 + a4 + a5) / (1 + a2 + a4 + a5 - a6)
        = 2 * (s6 / ((s0 + s1 + s3 + s6) + (s6 + s7 + s8 + s9))) := by
      rw [show 1 + a2 + a4 + a5 - a6 = ((s0 + s1 + s3 + s6) + (s6 + s7 + s8 + s9)) / 2 by linarith,
        ← hs6, OMA.half]
    have t5 : (a0 + a6 + a7) / (1 + a0 + a6 + a7 - a5)
        = 2 * (s5 / ((s1 + s2 + s5 + s8) + (s3 + s4 + s5 + s9))) := by
      rw [show 1 + a0 + a6 + a7 - a5 = ((s1 + s2 + s5 + s8) + (s3 + s4 + s5 + s9)) / 2 by linarith,
        ← hs5, OMA.half]
    have t4 : (a1 + a6 + a8) / (1 + a1 + a6 + a8 - a4)
        = 2 * (s4 / ((s0 + s2 + s4 + s7) + (s3 + s4 + s5 + s9))) := by
      rw [show 1 + a1 + a6 + a8 - a4 = ((s0 + s2 + s4 + s7) + (s3 + s4 + s5 + s9)) / 2 by linarith,
        ← hs4, OMA.half]
    have t3 : (a2 + a7 + a8) / (1 + a2 + a7 + a8 - a3)
        = 2 * (s3 / ((s0 + s1 + s3 + s6) + (s3 + s4 + s5 + s9))) := by
      rw [show 1 + a2 + a7 + a8 - a3 = ((s0 + s1 + s3 + s6) + (s3 + s4 + s5 + s9)) / 2 by linarith,
        ← hs3, OMA.half]
    have t2 : (a3 + a6 + a9) / (1 + a3 + a6 + a9 - a2)
        = 2 * (s2 / ((s0 + s2 + s4 + s7) + (s1 + s2 + s5 + s8))) := by
      rw [show 1 + a3 + a6 + a9 - a2 = ((s0 + s2 + s4 + s7) + (s1 + s2 + s5 + s8)) / 2 by linarith,
        ← hs2, OMA.half]
    have t1 : (a4 + a7 + a9) / (1 + a4 + a7 + a9 - a1)
        = 2 * (s1 / ((s0 + s1 + s3 + s6) + (s1 + s2 + s5 + s8))) := by
      rw [show 1 + a4 + a7 + a9 - a1 = ((s0 + s1 + s3 + s6) + (s1 + s2 + s5 + s8)) / 2 by linarith,
        ← hs1, OMA.half]
    have t0 : (a5 + a8 + a9) / (1 + a5 + a8 + a9 - a0)
        = 2 * (s0 / ((s0 + s1 + s3 + s6) + (s0 + s2 + s4 + s7))) := by
      rw [show 1 + a5 + a8 + a9 - a0 = ((s0 + s1 + s3 + s6) + (s0 + s2 + s4 + s7)) / 2 by linarith,
        ← hs0, OMA.half]
    rw [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
    linarith
  · intro x hx hs
    have hu : OMA.S_mo_128399.f3 (fun _ => 1 / 10) = 5 / 4 := by
      norm_num [OMA.S_mo_128399.f3]
    rw [hu]
    unfold OMA.S_mo_128399.f3
    have n0 := hx 0; have n1 := hx 1; have n2 := hx 2; have n3 := hx 3; have n4 := hx 4
    have n5 := hx 5; have n6 := hx 6; have n7 := hx 7; have n8 := hx 8; have n9 := hx 9
    generalize x 0 = a0 at *
    generalize x 1 = a1 at *
    generalize x 2 = a2 at *
    generalize x 3 = a3 at *
    generalize x 4 = a4 at *
    generalize x 5 = a5 at *
    generalize x 6 = a6 at *
    generalize x 7 = a7 at *
    generalize x 8 = a8 at *
    generalize x 9 = a9 at *
    have key := OMA.core a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
      (a0 + a1 + a2 + a3) (a0 + a4 + a5 + a6) (a1 + a4 + a7 + a8) (a2 + a5 + a7 + a9)
      (a3 + a6 + a8 + a9) n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 rfl rfl rfl rfl rfl
    rw [show 1 + a0 - (a7 + a8 + a9) = (a0 + a1 + a2 + a3) + (a0 + a4 + a5 + a6) by linarith,
      show 1 + a1 - (a5 + a6 + a9) = (a0 + a1 + a2 + a3) + (a1 + a4 + a7 + a8) by linarith,
      show 1 + a2 - (a4 + a6 + a8) = (a0 + a1 + a2 + a3) + (a2 + a5 + a7 + a9) by linarith,
      show 1 + a3 - (a4 + a5 + a7) = (a0 + a1 + a2 + a3) + (a3 + a6 + a8 + a9) by linarith,
      show 1 + a4 - (a2 + a3 + a9) = (a0 + a4 + a5 + a6) + (a1 + a4 + a7 + a8) by linarith,
      show 1 + a5 - (a1 + a3 + a8) = (a0 + a4 + a5 + a6) + (a2 + a5 + a7 + a9) by linarith,
      show 1 + a6 - (a1 + a2 + a7) = (a0 + a4 + a5 + a6) + (a3 + a6 + a8 + a9) by linarith,
      show 1 + a7 - (a0 + a3 + a6) = (a1 + a4 + a7 + a8) + (a2 + a5 + a7 + a9) by linarith,
      show 1 + a8 - (a0 + a2 + a5) = (a1 + a4 + a7 + a8) + (a3 + a6 + a8 + a9) by linarith,
      show 1 + a9 - (a0 + a1 + a4) = (a2 + a5 + a7 + a9) + (a3 + a6 + a8 + a9) by linarith]
    exact key
