import OMAStatements.S_mo_467195

open OMA.S_mo_467195


namespace OMA.S_mo_467195

private lemma rotation_step_le (y c : ℝ) (hc1 : c < 1)
    (h : y - (⌈y⌉ : ℝ) + 1 ≤ c) :
    y - c - (⌈y - c⌉ : ℝ) + 1 =
      (y - (⌈y⌉ : ℝ) + 1) + (1 - c) := by
  let k : ℤ := ⌈y⌉
  have hrpos : 0 < y - (k : ℝ) + 1 := by
    have h := Int.ceil_lt_add_one y
    dsimp [k]
    linarith
  have hrle : y - (k : ℝ) + 1 ≤ c := by simpa [k] using h
  have hceil : ⌈y - c⌉ = k - 1 := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast
    · dsimp [k] at hrpos ⊢
      linarith
    · dsimp [k] at hrle ⊢
      linarith
  rw [hceil]
  push_cast
  ring

private lemma rotation_step_gt (y c : ℝ) (hc0 : 0 < c)
    (h : c < y - (⌈y⌉ : ℝ) + 1) :
    y - c - (⌈y - c⌉ : ℝ) + 1 = (y - (⌈y⌉ : ℝ) + 1) - c := by
  let k : ℤ := ⌈y⌉
  have hrpos : 0 < y - (k : ℝ) + 1 := by
    have h := Int.ceil_lt_add_one y
    dsimp [k]
    linarith
  have hrle1 : y - (k : ℝ) + 1 ≤ 1 := by
    have h := Int.le_ceil y
    dsimp [k]
    linarith
  have hrc : c < y - (k : ℝ) + 1 := by simpa [k] using h
  have hceil : ⌈y - c⌉ = k := by
    rw [Int.ceil_eq_iff]
    constructor
    · dsimp [k] at hrc ⊢
      linarith
    · dsimp [k] at hrle1 ⊢
      linarith
  rw [hceil]
  ring

end OMA.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hstep1 hstep2 n
  induction n with
  | zero =>
      have hceilx : ⌈x⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> norm_num
        · linarith
        · exact hx1
      simp [hu0, hceilx]
  | succ n ih =>
      by_cases hle : u n ≤ c
      · have hstep := hstep1 n hle
        rw [hstep, ih]
        have hrot := rotation_step_le (x - n * c) c hc1 (by simpa [ih] using hle)
        convert hrot.symm using 2
        have harg : x - ((n + 1 : ℕ) : ℝ) * c = x - (n : ℝ) * c - c := by
          push_cast
          ring
        rw [harg]
      · have hgt : c < u n := lt_of_not_ge hle
        have hstep := hstep2 n hgt
        rw [hstep, ih]
        have hrot := rotation_step_gt (x - n * c) c hc0 (by simpa [ih] using hgt)
        convert hrot.symm using 2
        have harg : x - ((n + 1 : ℕ) : ℝ) * c = x - (n : ℝ) * c - c := by
          push_cast
          ring
        rw [harg]
