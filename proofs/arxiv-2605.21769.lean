import OMAStatements.S_arxiv_2605_21769

open OMA.S_arxiv_2605_21769

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  intro n hn l hl1 hl0
  have h1l : 0 < 1 + l := by linarith
  have h1l_ne : (1 + l : ℝ) ≠ 0 := ne_of_gt h1l
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set A : ℝ := (n : ℝ) - 1 + l / (1 + l)
  set B : ℝ := (n : ℝ) + 1 - 3 * l / (1 + l)
  have hA_eq : A = ((n : ℝ) * (1 + l) - 1) / (1 + l) := by
    dsimp [A]; field_simp; ring
  have hB_pos : 0 < B := by
    have hfrac : l / (1 + l) < 0 := div_neg_of_neg_of_pos hl0 h1l
    have h3 : 3 * l / (1 + l) = 3 * (l / (1 + l)) := by ring
    dsimp [B]; linarith
  have hg1 : gamma0 n l 1 = -4 / (1 + l) := by
    unfold gamma0
    field_simp
    ring
  refine ⟨hg1, ?_, ?_⟩
  · intro hle p hp
    have hA_le : A ≤ 0 := by
      rw [hA_eq]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt h1l)
      have h1 : 1 + l ≤ 1 / (n : ℝ) := by linarith
      have h2 : (n : ℝ) * (1 + l) ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      rw [mul_one_div_cancel (ne_of_gt hn_pos)] at h2
      linarith
    have hAp2 : A * p ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA_le (sq_nonneg p)
    have hBp : 0 < B * p := mul_pos hB_pos (by linarith)
    change A * p ^ 2 - B * p - 2 < 0
    linarith
  · intro hgt
    have hA_pos : 0 < A := by
      rw [hA_eq]
      refine div_pos ?_ h1l
      have h1 : 1 / (n : ℝ) < 1 + l := by linarith
      have h2 : (n : ℝ) * (1 / (n : ℝ)) < (n : ℝ) * (1 + l) := mul_lt_mul_of_pos_left h1 hn_pos
      rw [mul_one_div_cancel (ne_of_gt hn_pos)] at h2
      linarith
    set D : ℝ := B ^ 2 + 8 * A
    have hD_pos : 0 < D := by positivity
    set s : ℝ := Real.sqrt D
    have hs_sq : s ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
    have hs_gt_B : B < s := by
      have h1 : B ^ 2 < D := by dsimp [D]; linarith
      rw [← Real.sqrt_sq (le_of_lt hB_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) h1
    set q : ℝ := (B + s) / (2 * A)
    set q' : ℝ := (B - s) / (2 * A)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq'_neg : q' < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hfact : ∀ x : ℝ, gamma0 n l x = A * (x - q) * (x - q') := by
      intro x
      change A * x ^ 2 - B * x - 2 = A * (x - (B + s) / (2 * A)) * (x - (B - s) / (2 * A))
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      field_simp
      nlinarith [hs_sq]
    have hgq : gamma0 n l q = 0 := by rw [hfact]; ring
    have huniq : ∀ r : ℝ, 0 < r → gamma0 n l r = 0 → r = q := by
      intro r hr hgr
      rw [hfact] at hgr
      have h1 : A * (r - q') ≠ 0 := ne_of_gt (mul_pos hA_pos (by linarith))
      have h2 : A * (r - q) * (r - q') = (A * (r - q')) * (r - q) := by ring
      rw [h2] at hgr
      rcases mul_eq_zero.1 hgr with hbad | hzero
      · exact absurd hbad h1
      · linarith
    have h1_lt_q : 1 < q := by
      have hneg : gamma0 n l 1 < 0 := by
        rw [hg1]; exact div_neg_of_neg_of_pos (by norm_num) h1l
      rw [hfact] at hneg
      have h1q' : 0 < 1 - q' := by linarith
      have hAq' : 0 < A * (1 - q') := mul_pos hA_pos h1q'
      have hrew : A * (1 - q) * (1 - q') = (A * (1 - q')) * (1 - q) := by ring
      rw [hrew] at hneg
      nlinarith
    refine ⟨q, ⟨hq_pos, hgq, huniq⟩, h1_lt_q, ?_⟩
    intro p hp1 hpq
    rw [hfact]
    have hpq' : 0 < p - q' := by linarith
    have hpq_neg : p - q < 0 := by linarith
    have hAp : A * (p - q) < 0 := mul_neg_of_pos_of_neg hA_pos hpq_neg
    exact mul_neg_of_neg_of_pos hAp hpq'

