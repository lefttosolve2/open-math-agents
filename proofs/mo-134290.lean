import OMAStatements.S_mo_134290

private lemma deriv_cubic (A B C D x : ℝ) :
    deriv (fun y : ℝ => A * y ^ 3 + B * y ^ 2 + C * y + D) x =
      3 * A * x ^ 2 + 2 * B * x + C := by
  have h3 : HasDerivAt (fun y : ℝ => A * y ^ 3) (A * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul A
  have h2 : HasDerivAt (fun y : ℝ => B * y ^ 2) (B * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul B
  have h1 : HasDerivAt (fun y : ℝ => C * y) C x := by
    simpa using (hasDerivAt_pow 1 x).const_mul C
  have h0 : HasDerivAt (fun _ : ℝ => D) 0 x := by
    simpa using (hasDerivAt_pow 0 x).const_mul D
  have hsum : HasDerivAt
      (fun y : ℝ => A * y ^ 3 + B * y ^ 2 + C * y + D)
      (A * (3 * x ^ 2) + B * (2 * x) + C + 0) x :=
    (((h3.add h2).add h1).add h0)
  rw [hsum.deriv]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  let s : ℝ := Real.sqrt 89
  have hs_sq : s ^ 2 = 89 := by
    dsimp [s]; exact Real.sq_sqrt (by norm_num)
  have hs_gt9 : 9 < s := by
    by_contra h
    have hs_le : s ≤ 9 := le_of_not_gt h
    have hs_nn : 0 ≤ s := by dsimp [s]; exact Real.sqrt_nonneg 89
    have hprod : 0 ≤ (9 - s) * (9 + s) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hs_sq, hprod]
  have hs_lt : s < 19 / 2 := by
    by_contra h
    have hs_ge : 19 / 2 ≤ s := le_of_not_gt h
    have hs_nn : 0 ≤ s := by dsimp [s]; exact Real.sqrt_nonneg 89
    have hprod : 0 ≤ (s - 19 / 2) * (s + 19 / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hs_sq, hprod]
  have ha_s : a = (9 - s) / 4 := by simpa [s] using ha
  have ha_rel : 2 * a ^ 2 - 9 * a - 1 = 0 := by
    rw [ha_s]; nlinarith [hs_sq]
  let b : ℝ := -a
  let r : ℝ := 3 + 1 / (2 * b)
  have hbpos : 0 < b := by dsimp [b]; linarith
  have hblt : b < 1 / 8 := by
    dsimp [b]; rw [ha_s]; nlinarith [hs_lt]
  have h2b_ne : (2 * b) ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < 2 * b)
  have hr_gt3 : 3 < r := by
    dsimp [r]
    have h : 0 < 1 / (2 * b) := one_div_pos.mpr (by linarith)
    linarith
  have hbr : b * r = 3 * b + 1 / 2 := by
    dsimp [r]
    field_simp [h2b_ne]
  have hbr_lt : b * r < 1 := by
    rw [hbr]; linarith
  have hfactor : ∀ x : ℝ, p x - 1 = -b * (x - 1) * (x - 2) * (x - r) := by
    intro x
    have ha_b : a = -b := by dsimp [b]; ring
    rw [hp x, ha_b]
    dsimp [r]
    field_simp [h2b_ne]
    ring
  have h1 : p 1 = 1 := by rw [hp 1]; ring
  have h2 : p 2 = 1 := by rw [hp 2]; ring
  have h3 : p 3 = 2 := by rw [hp 3]; ring
  have hp_as_fun : p = fun y : ℝ =>
      a * y ^ 3 + (1 / 2 - 6 * a) * y ^ 2 + (11 * a - 3 / 2) * y + (2 - 6 * a) := by
    funext y
    rw [hp y]
    ring
  have hderiv : ∀ x : ℝ,
      deriv p x = 3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2) := by
    intro x
    rw [hp_as_fun]
    rw [deriv_cubic a (1 / 2 - 6 * a) (11 * a - 3 / 2) (2 - 6 * a) x]
    ring
  have hdp1 : deriv p 1 = 2 * a - 1 / 2 := by rw [hderiv 1]; ring
  have hdp2 : deriv p 2 = -a + 1 / 2 := by rw [hderiv 2]; ring
  have hdp3 : deriv p 3 = 2 * a + 3 / 2 := by rw [hderiv 3]; ring
  have hfeq : p 3 = p (3 - p 2) + p (3 - p 1) := by
    have e1 : (3 : ℝ) - p 2 = 2 := by rw [h2]; norm_num
    have e2 : (3 : ℝ) - p 1 = 2 := by rw [h1]; norm_num
    rw [h3, e1, e2, h2]
    norm_num
  have hder_eq :
      deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) +
        deriv p (3 - p 1) * (1 - deriv p 1) := by
    have e1 : (3 : ℝ) - p 2 = 2 := by rw [h2]; norm_num
    have e2 : (3 : ℝ) - p 1 = 2 := by rw [h1]; norm_num
    rw [hdp3, e1, e2, hdp2, hdp1]
    linear_combination (-1 / 2 : ℝ) * ha_rel
  refine ⟨h1, h2, hfeq, hder_eq, ?_⟩
  intro x hx3
  have hpx : p x = 1 - b * ((x - 1) * (x - 2) * (x - r)) := by
    linarith [hfactor x]
  rw [hpx]
  by_cases hxle1 : x ≤ 1
  · have h12 : 0 ≤ (x - 1) * (x - 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hxr : x - r ≤ 0 := by linarith [hr_gt3]
    have hprod : (x - 1) * (x - 2) * (x - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h12 hxr
    have hb : b * ((x - 1) * (x - 2) * (x - r)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hbpos) hprod
    linarith
  · have hx1' : 1 < x := lt_of_not_ge hxle1
    by_cases hxle2 : x ≤ 2
    · have hA : 0 ≤ x - 1 := by linarith
      have hB : 0 ≤ 2 - x := by linarith
      have hC : 0 ≤ r - x := by linarith [hr_gt3, hxle2]
      have hAB : (x - 1) * (2 - x) ≤ (1 : ℝ) / 4 := by
        nlinarith [sq_nonneg ((x - 1) - (2 - x))]
      have hABC : (x - 1) * (2 - x) * (r - x) ≤ (1 / 4) * (r - x) :=
        mul_le_mul_of_nonneg_right hAB hC
      have hquarter : (1 / 4) * (r - x) ≤ (1 / 4) * r := by linarith
      have hP_le : (x - 1) * (2 - x) * (r - x) ≤ (1 / 4) * r :=
        le_trans hABC hquarter
      have hprod : (x - 1) * (x - 2) * (x - r) = (x - 1) * (2 - x) * (r - x) := by
        ring
      rw [hprod]
      have hbP : b * ((x - 1) * (2 - x) * (r - x)) ≤ b * ((1 / 4) * r) :=
        mul_le_mul_of_nonneg_left hP_le (le_of_lt hbpos)
      have hquarter_lt : b * ((1 / 4) * r) < 1 := by
        nlinarith [hbr_lt]
      linarith
    · have hx2' : 2 < x := lt_of_not_ge hxle2
      have h12 : 0 ≤ (x - 1) * (x - 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hxr : x - r ≤ 0 := by linarith [hr_gt3, hx3]
      have hprod : (x - 1) * (x - 2) * (x - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h12 hxr
      have hb : b * ((x - 1) * (x - 2) * (x - r)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hbpos) hprod
      linarith
