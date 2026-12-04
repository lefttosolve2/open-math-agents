import OMAReductions.R_oeis_a255160_R1

open OMA.S_oeis_a255160

private def triSearch (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * (mid + 1) ≤ 2 * d then triSearch d f mid hi else triSearch d f lo mid

private def isTriPos (d : ℕ) : Bool :=
  let t := triSearch d 7 0 128
  decide (0 < t) && decide (t * (t + 1) / 2 = d)

private lemma two_dvd_mul_succ (t : ℕ) : 2 ∣ t * (t + 1) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma tri_eq_mul_two (t : ℕ) : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_succ t)

private lemma triSearch_spec (d f lo hi t : ℕ)
    (ht : t * (t + 1) = 2 * d) (hlo : lo ≤ t) (hhi : t < hi) (hgap : hi - lo ≤ 2 ^ f) :
    triSearch d f lo hi = t := by
  induction f generalizing lo hi with
  | zero =>
    simp only [triSearch]
    have : 2 ^ 0 = 1 := rfl
    omega
  | succ f ih =>
    simp only [triSearch]
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    split_ifs with hle
    · have hmt : mid ≤ t := by nlinarith
      exact ih mid hi hmt hhi (by omega)
    · have htm : t < mid := by nlinarith
      exact ih lo mid hlo htm (by omega)

private def countY (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 =>
    countY m x y +
      if x ≤ y then
        if x * x + y * y < m then
          if isTriPos (m - x * x - y * y) = true then 1 else 0
        else 0
      else 0

private lemma countY_eq (m x b : ℕ) :
    countY m x b =
      ((Finset.range b).filter fun y =>
        x ≤ y ∧ x * x + y * y < m ∧ isTriPos (m - x * x - y * y) = true).card := by
  induction b with
  | zero => simp [countY]
  | succ b ih =>
    rw [countY, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : x ≤ b
    · by_cases h2 : x * x + b * b < m
      · by_cases h3 : isTriPos (m - x * x - b * b) = true
        · simp [h1, h2, h3, ih]
        · simp [h1, h2, h3, ih]
      · simp [h1, h2, ih]
    · simp [h1, ih]

private def countXY (m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => countXY m b x + countY m x b

private lemma countXY_eq (m b a : ℕ) :
    countXY m b a =
      ((Finset.range a ×ˢ Finset.range b).filter fun p =>
        p.1 ≤ p.2 ∧ p.1 * p.1 + p.2 * p.2 < m ∧
          isTriPos (m - p.1 * p.1 - p.2 * p.2) = true).card := by
  induction a with
  | zero => simp [countXY]
  | succ a ih =>
    rw [countXY, ih, countY_eq]
    have hsplit : Finset.range (a + 1) ×ˢ Finset.range b =
        (Finset.range a ×ˢ Finset.range b) ∪
          ((Finset.range b).image fun y => (a, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx, hy⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with rfl | hlt
        · exact Or.inr ⟨y, hy, rfl⟩
        · exact Or.inl ⟨hlt, hy⟩
      · rintro (⟨hx, hy⟩ | ⟨y', hy', h⟩)
        · exact ⟨by omega, hy⟩
        · injection h with hx hy
          subst hx; subst hy
          exact ⟨by omega, hy'⟩
    have hdisj : Disjoint (Finset.range a ×ˢ Finset.range b)
        ((Finset.range b).image fun y => (a, y)) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      obtain ⟨y', _, h⟩ := h2
      injection h with hx _
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective]
    intro y1 y2 h
    injection h

private lemma r_eq_countXY (m b : ℕ) (hm : m < 8000) (hb : m < b * b) :
    r m = countXY m b b := by
  unfold r
  rw [countXY_eq]
  refine Finset.card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨x, y, t⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨_, _, _⟩, hxy, htpos, heq⟩ := hp
    have htp : 0 < t * (t + 1) / 2 := by
      have : 2 ≤ t * (t + 1) := by nlinarith
      omega
    have hlt : x * x + y * y < m := by
      have : x ^ 2 = x * x := by ring
      have : y ^ 2 = y * y := by ring
      omega
    have hxb : x < b := by nlinarith
    have hyb : y < b := by nlinarith
    have hd : t * (t + 1) / 2 = m - x * x - y * y := by
      have : x ^ 2 = x * x := by ring
      have : y ^ 2 = y * y := by ring
      omega
    have hmul : t * (t + 1) = 2 * (m - x * x - y * y) := by
      have := tri_eq_mul_two t
      omega
    have ht128 : t < 128 := by nlinarith
    have htr : triSearch (m - x * x - y * y) 7 0 128 = t :=
      triSearch_spec (m - x * x - y * y) 7 0 128 t hmul (Nat.zero_le t) ht128 (by decide)
    refine ⟨⟨hxb, hyb⟩, hxy, hlt, ?_⟩
    unfold isTriPos
    rw [htr]
    simp [htpos, hd]
  · rintro ⟨x1, y1, t1⟩ hp1 ⟨x2, y2, t2⟩ hp2 hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    simp only [Finset.mem_filter] at hp1 hp2
    have h1 := hp1.2.2.2
    have h2 := hp2.2.2.2
    have hd : t1 * (t1 + 1) / 2 = t2 * (t2 + 1) / 2 := by omega
    have hmul : t1 * (t1 + 1) = t2 * (t2 + 1) := by
      have e1 := tri_eq_mul_two t1
      have e2 := tri_eq_mul_two t2
      omega
    have ht : t1 = t2 := by nlinarith
    subst ht
    rfl
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hx, hy⟩, hxy, hlt, htri⟩ := hp
    unfold isTriPos at htri
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htri
    set t := triSearch (m - x * x - y * y) 7 0 128
    have hxm : x ≤ m := by nlinarith
    have hym : y ≤ m := by nlinarith
    have htm : t ≤ m := by
      have h1 : t * (t + 1) = 2 * (m - x * x - y * y) := by
        have := tri_eq_mul_two t
        omega
      have h2 : t * (t + 1) ≤ 2 * m := by omega
      nlinarith
    refine ⟨(x, y, t), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega⟩, hxy, htri.1, ?_⟩
    have : x ^ 2 = x * x := by ring
    have : y ^ 2 = y * y := by ring
    omega

private def witnesses : Array (ℕ × ℕ) :=
  #[(1, 2), (3, 2), (10, 4), (11, 4), (19, 5), (35, 6), (55, 8), (46, 7), (71, 9), (136, 12),
    (86, 10), (131, 12), (200, 15), (170, 14), (221, 15), (275, 17), (271, 17), (235, 16), (236, 16), (401, 21),
    (341, 19), (326, 19), (491, 23), (478, 22), (586, 25), (431, 21), (731, 28), (716, 27), (536, 24), (635, 26),
    (775, 28), (851, 30), (821, 29), (695, 27), (1040, 33), (950, 31), (1241, 36), (1171, 35), (1160, 35), (1031, 33),
    (1306, 37), (1115, 34), (1801, 43), (1460, 39), (1706, 42), (1391, 38), (1531, 40), (1685, 42), (1790, 43), (1670, 41),
    (2081, 46), (1745, 42), (2161, 47), (2021, 45), (1976, 45), (2330, 49), (2350, 49), (2216, 48), (2645, 52), (2615, 52),
    (2480, 50), (3056, 56), (2966, 55), (2510, 51), (2935, 55), (3491, 60), (2840, 54), (3740, 62), (2636, 52), (4121, 65),
    (2900, 54), (3551, 60), (4328, 66), (3890, 63), (3791, 62), (3071, 56), (4856, 70), (4006, 64), (5531, 75), (4706, 69),
    (4265, 66), (4625, 69), (4001, 64), (5045, 72), (4331, 66), (5240, 73), (4226, 66), (5681, 76), (4526, 68), (4811, 70),
    (5315, 73), (5780, 77), (6806, 83), (5735, 76), (5021, 71), (6176, 79), (6815, 83), (5255, 73), (6866, 83), (6305, 80)]

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 =>
    let mb := witnesses.getD i (0, 0)
    decide (0 < mb.1) && decide (mb.1 < 8000) && decide (mb.1 < mb.2 * mb.2) &&
      decide (countXY mb.1 mb.2 mb.2 = i + 1) && checkRange (i + 1) k

private lemma checkRange_spec (s k : ℕ) (h : checkRange s k = true) :
    ∀ i, s ≤ i → i < s + k →
      let mb := witnesses.getD i (0, 0)
      0 < mb.1 ∧ mb.1 < 8000 ∧ mb.1 < mb.2 * mb.2 ∧ countXY mb.1 mb.2 mb.2 = i + 1 := by
  induction k generalizing s with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact ih (s + 1) h.2 i (by omega) (by omega)

private lemma ok_0 : checkRange 0 25 = true := by decide +kernel
private lemma ok_1 : checkRange 25 25 = true := by decide +kernel
private lemma ok_2 : checkRange 50 25 = true := by decide +kernel
private lemma ok_3 : checkRange 75 25 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a255160_R1.H1 := by
  intro n hn100 hn0
  have h : let mb := witnesses.getD (n - 1) (0, 0)
      0 < mb.1 ∧ mb.1 < 8000 ∧ mb.1 < mb.2 * mb.2 ∧ countXY mb.1 mb.2 mb.2 = n := by
    have hn : n - 1 + 1 = n := by omega
    by_cases h1 : n - 1 < 25
    · simpa [hn] using checkRange_spec 0 25 ok_0 (n - 1) (by omega) h1
    · by_cases h2 : n - 1 < 50
      · simpa [hn] using checkRange_spec 25 25 ok_1 (n - 1) (by omega) h2
      · by_cases h3 : n - 1 < 75
        · simpa [hn] using checkRange_spec 50 25 ok_2 (n - 1) (by omega) h3
        · simpa [hn] using checkRange_spec 75 25 ok_3 (n - 1) (by omega) (by omega)
  exact ⟨(witnesses.getD (n - 1) (0, 0)).1, h.1, (r_eq_countXY _ _ h.2.1 h.2.2.1).trans h.2.2.2⟩
