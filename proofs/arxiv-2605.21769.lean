import OMAStatements.S_arxiv_2605_21769

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  intro n hn l hl1 hl0
  have hs : 0 < 1 + l := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = l / (1 + l) := ⟨_, rfl⟩
  have hLs : L * (1 + l) = l := by rw [hL]; field_simp
  have hLneg : L < 0 := by rw [hL]; exact div_neg_of_neg_of_pos hl0 hs
  have hg : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p =
      ((n : ℝ) - 1 + L) * p ^ 2 - ((n : ℝ) + 1 - 3 * L) * p - 2 := by
    intro p
    unfold OMA.S_arxiv_2605_21769.gamma0
    rw [← hL, mul_div_assoc, ← hL]
  have hcs : ((n : ℝ) - 1 + L) * (1 + l) = n * (1 + l) - 1 := by
    nlinarith [hLs]
  have hb : 0 < (n : ℝ) + 1 - 3 * L := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]
    rw [eq_div_iff hs.ne']
    nlinarith [hLs]
  · intro h p hp
    have h1 : (n : ℝ) * (1 + l) ≤ 1 := by
      have : (n : ℝ) * l ≤ -(n:ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left h hn0.le
        rw [mul_add, mul_neg, mul_one_div_cancel hn0.ne'] at this
        linarith
      nlinarith
    have hc : (n : ℝ) - 1 + L ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos hc hs]
    rw [hg]
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (sq_nonneg p), mul_pos hb (by linarith : (0:ℝ) < p)]
  · intro h
    have h1 : 1 < (n : ℝ) * (1 + l) := by
      have := mul_lt_mul_of_pos_left h hn0
      rw [mul_add, mul_neg, mul_one_div_cancel hn0.ne'] at this
      nlinarith
    obtain ⟨c, hc⟩ : ∃ c, c = (n : ℝ) - 1 + L := ⟨_, rfl⟩
    obtain ⟨b, hbd⟩ : ∃ b, b = (n : ℝ) + 1 - 3 * L := ⟨_, rfl⟩
    have hcpos : 0 < c := by
      by_contra h0
      rw [not_lt] at h0
      nlinarith [mul_nonneg (neg_nonneg.2 h0) hs.le]
    have hbpos : 0 < b := by rw [hbd]; exact hb
    have hg' : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p = c * p ^ 2 - b * p - 2 := by
      intro p; rw [hg, hc, hbd]
    have h1c : c - b - 2 < 0 := by
      have : OMA.S_arxiv_2605_21769.gamma0 n l 1 < 0 := by
        rw [hg]; nlinarith [hLs]
      rw [hg'] at this; linarith
    obtain ⟨d, hd⟩ : ∃ d, d = Real.sqrt (b ^ 2 + 8 * c) := ⟨_, rfl⟩
    have hd2 : d ^ 2 = b ^ 2 + 8 * c := by
      rw [hd]; exact Real.sq_sqrt (by positivity)
    have hd0 : 0 ≤ d := by rw [hd]; exact Real.sqrt_nonneg _
    have hdb : b < d := by nlinarith
    have key : ∀ p, 4 * c * (c * p ^ 2 - b * p - 2) = (2 * c * p - b) ^ 2 - d ^ 2 := by
      intro p; rw [hd2]; ring
    have hqpos : 0 < (b + d) / (2 * c) := by positivity
    have hq2 : 2 * c * ((b + d) / (2 * c)) = b + d := by field_simp
    refine ⟨(b + d) / (2 * c), ⟨hqpos, ?_, ?_⟩, ?_, ?_⟩
    · rw [hg']
      have := key ((b + d) / (2 * c))
      rw [hq2] at this
      have h4 : 4 * c * (c * ((b + d) / (2 * c)) ^ 2 - b * ((b + d) / (2 * c)) - 2) = 0 := by
        rw [this]; ring
      rcases mul_eq_zero.1 h4 with h | h
      · nlinarith
      · exact h
    · intro r hr hr0
      rw [hg'] at hr0
      have := key r
      rw [hr0] at this
      have h2 : (2 * c * r - b - d) * (2 * c * r - b + d) = 0 := by
        have e : (2 * c * r - b - d) * (2 * c * r - b + d) = (2 * c * r - b) ^ 2 - d ^ 2 := by ring
        rw [e, ← this]; ring
      rcases mul_eq_zero.1 h2 with h | h
      · rw [eq_div_iff (by positivity)]; linarith
      · nlinarith
    · have : 4 * c * (c * 1 ^ 2 - b * 1 - 2) < 0 := by nlinarith
      rw [key] at this
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · intro p hp hpq
      rw [hg']
      rw [lt_div_iff₀ (by positivity)] at hpq
      have := key p
      have hcp : 0 < c * p := mul_pos hcpos (by linarith)
      have hlt : (2 * c * p - b) ^ 2 - d ^ 2 < 0 := by
        have e : (2 * c * p - b) ^ 2 - d ^ 2 = (2 * c * p - b - d) * (2 * c * p - b + d) := by ring
        rw [e]
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      by_contra hge
      rw [not_lt] at hge
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 4 * c) hge
      linarith
