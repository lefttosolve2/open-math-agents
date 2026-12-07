import OMAReductions.R_oeis_a254677_R1

open OMA.S_oeis_a254677

private def triSearch (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * (mid + 1) ≤ 2 * d then triSearch d f mid hi else triSearch d f lo mid

private def isTri (d : ℕ) : Bool :=
  let t := triSearch d 8 0 256
  decide (t * (t + 1) / 2 = d)

private lemma two_dvd_mul_succ (t : ℕ) : 2 ∣ t * (t + 1) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma tri_eq_mul_two (t : ℕ) : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_succ t)

private lemma two_dvd_pent (z : ℕ) : 2 ∣ z * (3 * z - 1) := by
  rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 1), by ring⟩
  · have h : 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) := by omega
    rw [h]
    exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩

private lemma pent_eq_mul_two (z : ℕ) : 2 * (z * (3 * z - 1) / 2) = z * (3 * z - 1) :=
  Nat.mul_div_cancel' (two_dvd_pent z)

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

private def countZ (m y : ℕ) : ℕ → ℕ
  | 0 => 0
  | z + 1 =>
    countZ m y z +
      if 4 * y * y + z * (3 * z - 1) / 2 ≤ m then
        if isTri (m - 4 * y * y - z * (3 * z - 1) / 2) = true then 1 else 0
      else 0

private lemma countZ_eq (m y bz : ℕ) :
    countZ m y bz =
      ((Finset.range bz).filter fun z =>
        4 * y * y + z * (3 * z - 1) / 2 ≤ m ∧
          isTri (m - 4 * y * y - z * (3 * z - 1) / 2) = true).card := by
  induction bz with
  | zero => simp [countZ]
  | succ bz ih =>
    rw [countZ, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : 4 * y * y + bz * (3 * bz - 1) / 2 ≤ m
    · by_cases h2 : isTri (m - 4 * y * y - bz * (3 * bz - 1) / 2) = true
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]
    · simp [h1, ih]

private def countYZ (m bz : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => countYZ m bz y + countZ m y bz

private lemma countYZ_eq (m bz by_ : ℕ) :
    countYZ m bz by_ =
      ((Finset.range by_ ×ˢ Finset.range bz).filter fun p =>
        4 * p.1 * p.1 + p.2 * (3 * p.2 - 1) / 2 ≤ m ∧
          isTri (m - 4 * p.1 * p.1 - p.2 * (3 * p.2 - 1) / 2) = true).card := by
  induction by_ with
  | zero => simp [countYZ]
  | succ by_ ih =>
    rw [countYZ, ih, countZ_eq]
    have hsplit : Finset.range (by_ + 1) ×ˢ Finset.range bz =
        (Finset.range by_ ×ˢ Finset.range bz) ∪
          ((Finset.range bz).image fun z => (by_, z)) := by
      ext ⟨y, z⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hy, hz⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt
        · exact Or.inr ⟨z, hz, rfl⟩
        · exact Or.inl ⟨hlt, hz⟩
      · rintro (⟨hy, hz⟩ | ⟨z', hz', h⟩)
        · exact ⟨by omega, hz⟩
        · injection h with hy hz
          subst hy; subst hz
          exact ⟨by omega, hz'⟩
    have hdisj : Disjoint (Finset.range by_ ×ˢ Finset.range bz)
        ((Finset.range bz).image fun z => (by_, z)) := by
      rw [Finset.disjoint_left]
      rintro ⟨y, z⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      obtain ⟨z', _, h⟩ := h2
      injection h with hy _
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective]
    intro z1 z2 h
    injection h

private lemma r_eq_countYZ (m by_ bz : ℕ) (hm0 : 0 < m) (hm : m < 15000)
    (hby : m < 4 * by_ * by_) (hbz0 : 0 < bz) (hbz : 2 * m < bz * (3 * bz - 1)) :
    r m = countYZ m bz by_ := by
  unfold r
  rw [countYZ_eq]
  refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨_, _, _⟩, heq⟩ := hp
    have h4y : (2 * y) ^ 2 = 4 * y * y := by ring
    have hle : 4 * y * y + z * (3 * z - 1) / 2 ≤ m := by omega
    have h4y_le : 4 * y * y ≤ m := by omega
    have hyb : y < by_ := by nlinarith
    have hzb : z < bz := by
      have hp1 := pent_eq_mul_two z
      have hp2 : z * (3 * z - 1) ≤ 2 * m := by omega
      by_contra hge
      push_neg at hge
      have h3 : 3 * bz - 1 ≤ 3 * z - 1 := by omega
      have h4 : bz * (3 * bz - 1) ≤ z * (3 * z - 1) := Nat.mul_le_mul hge h3
      omega
    have hd : x * (x + 1) / 2 = m - 4 * y * y - z * (3 * z - 1) / 2 := by omega
    have hmul : x * (x + 1) = 2 * (m - 4 * y * y - z * (3 * z - 1) / 2) := by
      have := tri_eq_mul_two x
      omega
    have hx256 : x < 256 := by
      have h2 : x * (x + 1) ≤ 2 * m := by omega
      nlinarith
    have htr : triSearch (m - 4 * y * y - z * (3 * z - 1) / 2) 8 0 256 = x :=
      triSearch_spec (m - 4 * y * y - z * (3 * z - 1) / 2) 8 0 256 x hmul
        (Nat.zero_le x) hx256 (by decide)
    refine ⟨⟨hyb, hzb⟩, hle, ?_⟩
    unfold isTri
    rw [htr]
    simp [hd]
  · rintro ⟨x1, y1, z1⟩ hp1 ⟨x2, y2, z2⟩ hp2 hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    simp only [Finset.mem_filter] at hp1 hp2
    have h1 := hp1.2
    have h2 := hp2.2
    have hd : x1 * (x1 + 1) / 2 = x2 * (x2 + 1) / 2 := by omega
    have hmul : x1 * (x1 + 1) = x2 * (x2 + 1) := by
      have e1 := tri_eq_mul_two x1
      have e2 := tri_eq_mul_two x2
      omega
    have hx : x1 = x2 := by nlinarith
    subst hx
    rfl
  · rintro ⟨y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨_, _⟩, hle, htri⟩ := hp
    unfold isTri at htri
    simp only [decide_eq_true_eq] at htri
    set x := triSearch (m - 4 * y * y - z * (3 * z - 1) / 2) 8 0 256
    have h4y_le : 4 * y * y ≤ m := by omega
    have hym : y ≤ m := by nlinarith
    have hzm : z ≤ m := by
      have hp1 := pent_eq_mul_two z
      have hp2 : z * (3 * z - 1) ≤ 2 * m := by omega
      by_cases hz2 : z ≤ 1
      · omega
      · have h3 : 3 * z - 1 ≥ 5 := by omega
        have h4 : 5 * z ≤ z * (3 * z - 1) := by nlinarith
        omega
    have hxm : x ≤ m := by
      have h1 : x * (x + 1) = 2 * (m - 4 * y * y - z * (3 * z - 1) / 2) := by
        have := tri_eq_mul_two x
        omega
      have h2 : x * (x + 1) ≤ 2 * m := by omega
      nlinarith
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    have h4y : (2 * y) ^ 2 = 4 * y * y := by ring
    omega

private def witnesses : Array (ℕ × ℕ × ℕ) :=
  #[(2, 1, 2), (1, 1, 2), (5, 2, 3), (19, 3, 4), (15, 2, 4), (22, 3, 5), (37, 4, 6), (92, 5, 9), (71, 5, 8), (156, 7, 11),
    (136, 6, 10), (222, 8, 13), (206, 8, 12), (211, 8, 13), (257, 9, 14), (292, 9, 15), (506, 12, 19), (402, 11, 17), (577, 13, 20), (521, 12, 19),
    (632, 13, 21), (789, 15, 24), (682, 14, 22), (796, 15, 24), (742, 14, 23), (1006, 16, 27), (1046, 17, 27), (1192, 18, 29), (1346, 19, 31), (1482, 20, 32),
    (1312, 19, 30), (1507, 20, 32), (2021, 23, 37), (1522, 20, 33), (2172, 24, 39), (1977, 23, 37), (1962, 23, 37), (2007, 23, 37), (2161, 24, 39), (2479, 25, 41),
    (2502, 26, 42), (3047, 28, 46), (2761, 27, 44), (2326, 25, 40), (3097, 28, 46), (2876, 27, 44), (3316, 29, 48), (3216, 29, 47), (3421, 30, 48), (3386, 30, 48),
    (3902, 32, 52), (3652, 31, 50), (4406, 34, 55), (4356, 34, 55), (4587, 34, 56), (4492, 34, 55), (4342, 33, 54), (4917, 36, 58), (4811, 35, 57), (5472, 37, 61),
    (5406, 37, 61), (5966, 39, 64), (5812, 39, 63), (5329, 37, 60), (5346, 37, 60), (6212, 40, 65), (6947, 42, 69), (6681, 41, 67), (5757, 38, 63), (7946, 45, 73),
    (6792, 42, 68), (7177, 43, 70), (6641, 41, 67), (7297, 43, 70), (8661, 47, 77), (8871, 48, 78), (8321, 46, 75), (8332, 46, 75), (8937, 48, 78), (7607, 44, 72),
    (8507, 47, 76), (10146, 51, 83), (9336, 49, 80), (9662, 50, 81), (11756, 55, 89), (9816, 50, 82), (10271, 51, 83), (11027, 53, 86), (9376, 49, 80), (10687, 52, 85),
    (13162, 58, 94), (13002, 58, 94), (11237, 54, 87), (10652, 52, 85), (10887, 53, 86), (14117, 60, 98), (12512, 56, 92), (14691, 61, 100), (13057, 58, 94), (11737, 55, 89)]

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 =>
    let t := witnesses.getD i (0, 0, 0)
    decide (0 < t.1) && decide (t.1 < 15000) && decide (t.1 < 4 * t.2.1 * t.2.1) &&
      decide (0 < t.2.2) && decide (2 * t.1 < t.2.2 * (3 * t.2.2 - 1)) &&
      decide (countYZ t.1 t.2.2 t.2.1 = i + 1) && checkRange (i + 1) k

private lemma checkRange_spec (s k : ℕ) (h : checkRange s k = true) :
    ∀ i, s ≤ i → i < s + k →
      let t := witnesses.getD i (0, 0, 0)
      0 < t.1 ∧ t.1 < 15000 ∧ t.1 < 4 * t.2.1 * t.2.1 ∧
        0 < t.2.2 ∧ 2 * t.1 < t.2.2 * (3 * t.2.2 - 1) ∧
        countYZ t.1 t.2.2 t.2.1 = i + 1 := by
  induction k generalizing s with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact ih (s + 1) h.2 i (by omega) (by omega)

private lemma ok_0 : checkRange 0 10 = true := by decide +kernel
private lemma ok_1 : checkRange 10 10 = true := by decide +kernel
private lemma ok_2 : checkRange 20 10 = true := by decide +kernel
private lemma ok_3 : checkRange 30 10 = true := by decide +kernel
private lemma ok_4 : checkRange 40 10 = true := by decide +kernel
private lemma ok_5 : checkRange 50 10 = true := by decide +kernel
private lemma ok_6 : checkRange 60 10 = true := by decide +kernel
private lemma ok_7 : checkRange 70 10 = true := by decide +kernel
private lemma ok_8 : checkRange 80 10 = true := by decide +kernel
private lemma ok_9 : checkRange 90 10 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a254677_R1.H1 := by
  intro n hn100 hn0
  have h : let t := witnesses.getD (n - 1) (0, 0, 0)
      0 < t.1 ∧ t.1 < 15000 ∧ t.1 < 4 * t.2.1 * t.2.1 ∧
        0 < t.2.2 ∧ 2 * t.1 < t.2.2 * (3 * t.2.2 - 1) ∧
        countYZ t.1 t.2.2 t.2.1 = n := by
    have hn : n - 1 + 1 = n := by omega
    by_cases h0 : n - 1 < 10
    · simpa [hn] using checkRange_spec 0 10 ok_0 (n - 1) (by omega) h0
    · by_cases h1 : n - 1 < 20
      · simpa [hn] using checkRange_spec 10 10 ok_1 (n - 1) (by omega) h1
      · by_cases h2 : n - 1 < 30
        · simpa [hn] using checkRange_spec 20 10 ok_2 (n - 1) (by omega) h2
        · by_cases h3 : n - 1 < 40
          · simpa [hn] using checkRange_spec 30 10 ok_3 (n - 1) (by omega) h3
          · by_cases h4 : n - 1 < 50
            · simpa [hn] using checkRange_spec 40 10 ok_4 (n - 1) (by omega) h4
            · by_cases h5 : n - 1 < 60
              · simpa [hn] using checkRange_spec 50 10 ok_5 (n - 1) (by omega) h5
              · by_cases h6 : n - 1 < 70
                · simpa [hn] using checkRange_spec 60 10 ok_6 (n - 1) (by omega) h6
                · by_cases h7 : n - 1 < 80
                  · simpa [hn] using checkRange_spec 70 10 ok_7 (n - 1) (by omega) h7
                  · by_cases h8 : n - 1 < 90
                    · simpa [hn] using checkRange_spec 80 10 ok_8 (n - 1) (by omega) h8
                    · simpa [hn] using checkRange_spec 90 10 ok_9 (n - 1) (by omega) (by omega)
  refine ⟨(witnesses.getD (n - 1) (0, 0, 0)).1, h.1, ?_⟩
  rw [r_eq_countYZ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1]
  exact h.2.2.2.2.2
