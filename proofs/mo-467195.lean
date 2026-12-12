import OMAStatements.S_mo_467195

lemma mo_467195_ceil_sub_eq_sub_one_of_rep_le {t c : ℝ} (_hc0 : 0 < c) (hc1 : c < 1)
    (hrep : t - (⌈t⌉ : ℝ) + 1 ≤ c) : ⌈t - c⌉ = ⌈t⌉ - 1 := by
  let m : ℤ := ⌈t⌉
  have hmceil : ⌈t⌉ = m := rfl
  have hm := (Int.ceil_eq_iff (a := t) (z := m)).mp hmceil
  apply (Int.ceil_eq_iff (a := t - c) (z := m - 1)).mpr
  constructor
  · rw [Int.cast_sub, Int.cast_one]
    have hrpos : 0 < t - (m : ℝ) + 1 := by linarith [hm.1]
    linarith
  · rw [Int.cast_sub, Int.cast_one]
    have hrep' : t - (m : ℝ) + 1 ≤ c := by
      simpa [m] using hrep
    linarith

lemma mo_467195_ceil_sub_eq_of_rep_gt {t c : ℝ} (hc0 : 0 < c)
    (hrep : c < t - (⌈t⌉ : ℝ) + 1) : ⌈t - c⌉ = ⌈t⌉ := by
  let m : ℤ := ⌈t⌉
  have hmceil : ⌈t⌉ = m := rfl
  have hm := (Int.ceil_eq_iff (a := t) (z := m)).mp hmceil
  apply (Int.ceil_eq_iff (a := t - c) (z := m)).mpr
  constructor
  · have hrep' : c < t - (m : ℝ) + 1 := by
      simpa [m] using hrep
    linarith
  · linarith [hm.2, hc0]

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hlo hhi n
  induction n with
  | zero =>
      have hxceil : ⌈x⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        constructor
        · norm_num
          exact hx0
        · simpa using hx1
      rw [hu0]
      simp only [Nat.cast_zero, zero_mul, sub_zero, hxceil, Int.cast_one]
      ring
  | succ n ih =>
      have hs : x - ↑(n + 1) * c = (x - ↑n * c) - c := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      by_cases hle : u n ≤ c
      · have hrep : x - ↑n * c - (⌈x - ↑n * c⌉ : ℝ) + 1 ≤ c := by
          rw [ih] at hle
          exact hle
        have hceil := mo_467195_ceil_sub_eq_sub_one_of_rep_le (t := x - ↑n * c) hc0 hc1 hrep
        rw [hlo n hle, ih, hs, hceil, Int.cast_sub, Int.cast_one]
        ring
      · have hgt : c < u n := lt_of_not_ge hle
        have hrep : c < x - ↑n * c - (⌈x - ↑n * c⌉ : ℝ) + 1 := by
          rw [ih] at hgt
          exact hgt
        have hceil := mo_467195_ceil_sub_eq_of_rep_gt (t := x - ↑n * c) hc0 hrep
        rw [hhi n hgt, ih, hs, hceil]
        ring
